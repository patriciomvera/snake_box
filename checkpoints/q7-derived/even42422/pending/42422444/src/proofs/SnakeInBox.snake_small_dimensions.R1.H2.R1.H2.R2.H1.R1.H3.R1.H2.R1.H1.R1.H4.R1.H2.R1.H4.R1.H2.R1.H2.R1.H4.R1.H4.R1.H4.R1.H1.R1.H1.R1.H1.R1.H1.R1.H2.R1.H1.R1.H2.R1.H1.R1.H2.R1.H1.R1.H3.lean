import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s29113 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060122648) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 9150485866255372320796) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1103486371437723656) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 8191237155624174780436) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 9060565044) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 1026915280154820652) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973286937) (lf 6051162634893771505672) (lf 5973286937) (lf 5973286937)) (node (lf 17249067257) (lf 7453250302382673575962) (lf 17249067257) (lf 17249067257))) (node (node (lf 14161240211) (lf 123154631229524) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 13422461000) (lf 16644571321) (lf 16644571321)) (node (lf 15369789635) (lf 7969786148149640167432) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 828759099599880230) (lf 3162411) (lf 3162411))) (node (node (lf 121506572230797) (lf 16643981336) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 8412634141893413404744) (lf 1613893) (lf 1613893)) (node (lf 128108541542600) (lf 7969759128750899150860) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490145) (lf 1071975470918910040) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335435) (lf 7113736203) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 9372062967922403770396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 134702523645972) (lf 130305886871749) (lf 130305886871749)) (node (lf 974951) (lf 7969714098252183502870) (lf 974951) (lf 974951))) (node (node (lf 112711552966797) (lf 1138772) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 16643981364) (lf 3154468903) (lf 3154468903)) (node (lf 14966939803) (lf 7969660047360073564168) (lf 14966939803) (lf 14966939803)) (node (lf 3178761) (lf 7305676353091263610912) (lf 3178761) (lf 3178761))) (node (node (lf 85771907383428) (lf 1035953267949748324) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244527) (lf 16643981396) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074085041039229092) (lf 7453376393276635529224) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359035) (lf 8191246172719034187814) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 1144024264971190296) (lf 4228112411) (lf 4228112411)) (node (lf 918844288368394372) (lf 1144024264971468872) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893005) (lf 7969669061156398088212) (lf 893005) (lf 893005)) (node (lf 3506539) (lf 8560289168072744091736) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9463472261) (lf 85769020735499) (lf 9463472261) (lf 9463472261)) (node (lf 7046832167) (lf 125355869110316) (lf 7046832167) (lf 7046832167)) (node (lf 15101173905) (lf 1103500666968145956) (lf 15101173905) (lf 15101173905)) (node (lf 9445854497302812360888) (lf 7969759134248457289750) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1433735) (lf 918836583665713163) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 112157300195380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 17114603743) (lf 6125039683181291503624) (lf 17114603743) (lf 17114603743)) (node (lf 3326223) (lf 8560181050895361425440) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233365) (lf 1008892084880637976) (lf 48930482233365) (lf 48930482233365)) (node (lf 9371810785588751483038) (lf 139654620758136) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608413863) (lf 6272559594774731063308) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 972878686393663536) (lf 3227973) (lf 3227973))) (node (node (lf 53330676293663) (lf 1144039658134208536) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933166964805) (lf 1035953265466703956) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773452463) (lf 6125057704176870785044) (lf 140203773452463) (lf 140203773452463)) (lf 3408249))) (node (node (node (lf 1237127) (lf 1105972) (lf 1237127) (lf 1237127)) (node (lf 837764100167843978) (lf 900814490588217388) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6376071239) (lf 1103512762401538096) (lf 6376071239) (lf 6376071239)) (node (lf 69826975096895) (lf 7305793441184017317910) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1187977) (lf 1026926274868150283) (lf 1187977) (lf 1187977)) (node (lf 105564995944592) (lf 1144050653250650164) (lf 105564995944592) (lf 105564995944592)) (node (lf 17248821471) (lf 6494001586253917896712) (lf 17248821471) (lf 17248821471)) (node (lf 3293467) (lf 882806693040783396) (lf 3293467) (lf 3293467))) (node (node (lf 12550627475) (lf 426008) (lf 12550627475) (lf 12550627475)) (node (lf 141300197630113) (lf 8412616123096857378880) (lf 141300197630113) (lf 141300197630113)) (node (lf 860263) (lf 828747003226963980) (lf 860263) (lf 860263)) (node (lf 3490125) (lf 972881985465417790) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454609) (lf 105563585773596) (lf 123708011454609) (lf 123708011454609)) (node (lf 15638012103) (lf 1035953265735155812) (lf 15638012103) (lf 15638012103)) (node (lf 974931) (lf 6494019607249497178132) (lf 974931) (lf 974931)) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 102263641554968) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 1035913683047972892) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 1103500665089097736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991349) (lf 8560181044298291658772) (lf 991349) (lf 991349))) (node (node (lf 1269899) (lf 136347495333899) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 1116987273641803820) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287332377) (lf 828739306377019400) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018049) (lf 828752502127362080) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801122323) (lf 7114227723) (lf 46732801122323) (lf 46732801122323)) (node (lf 32439015923739) (lf 13422641224) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731139018789) (lf 882806691161735176) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326251) (lf 855785095410728998) (lf 3326251) (lf 3326251))) (node (node (lf 121506572181645) (lf 900825483422728216) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042054213) (lf 109958277005384) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930564976683) (lf 8560081960708442816524) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 8191237178713918963774) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 85765396856843) (lf 1597603) (lf 1597603)) (node (lf 3154436131) (lf 918828887084269612) (lf 3154436131) (lf 3154436131)) (node (lf 13758931085) (lf 1103472078725873686) (lf 13758931085) (lf 13758931085)) (node (lf 2039929) (lf 6493992586751244533782) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980976582794) (lf 15436144742) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 102261695397940) (lf 7449468967) (lf 7449468967)) (node (lf 120960373571738) (lf 6051207670890045292552) (lf 120960373571738) (lf 120960373571738)) (node (lf 3326217) (lf 7969786161343779700768) (lf 3326217) (lf 3326217))) (node (node (lf 86871553228934) (lf 126453166194790) (lf 86871553228934) (lf 86871553228934)) (node (lf 96114251527134608856825886) (lf 15033253984) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892455) (lf 8781541966586139164680) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 8781623047872106397734) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 1117004865827602456) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878649892996) (lf 8412724216084984234060) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315497005) (lf 5903651739295679725588) (lf 7315497005) (lf 7315497005)) (lf 3375473))) (node (node (node (lf 10000375941) (lf 94567060111404) (lf 10000375941) (lf 10000375941)) (node (lf 7046733833) (lf 139649520484396) (lf 7046733833) (lf 7046733833)) (node (lf 13691846800) (lf 134702523793446) (lf 13691846800) (lf 13691846800)) (node (lf 1040507) (lf 8191147084731138834454) (lf 1040507) (lf 1040507))) (node (node (lf 1140957193) (lf 1026922976333217803) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 126450682986548) (lf 4362477613) (lf 4362477613)) (node (lf 139653010940062) (lf 7305631303900850290696) (lf 139653010940062) (lf 139653010940062)) (node (lf 3326229) (lf 7305658340891777351716) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 1116978477548142616) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 9150503897146556252218) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394310) (lf 7231790286609372577804) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 7305793455477668479024) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293657) (lf 774704901304713244) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964745) (lf 126450951569492) (lf 48933166964745) (lf 48933166964745)) (node (lf 139654017630382) (lf 7010501419716539875348) (lf 139654017630382) (lf 139654017630382)) (lf 3506553))) (node (node (node (lf 4899086345) (lf 102263909990452) (lf 4899086345) (lf 4899086345)) (node (lf 26941055131661) (lf 918828889097732140) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375923735) (lf 118759604838488) (lf 6375923735) (lf 6375923735)) (node (lf 14093884496544902398014) (lf 8191246163922941165590) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1204243) (lf 1144019867529101376) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 125356808634426) (lf 3557187603) (lf 3557187603)) (node (lf 123709890961569) (lf 7453232278088559411208) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490077) (lf 1044936279626416164) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 126450682724376) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027619828400288) (lf 105560230494272) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7047258185) (lf 7969687071156861091852) (lf 7047258185) (lf 7047258185)) (node (lf 3424597) (lf 891820490707484740) (lf 3424597) (lf 3424597))) (node (node (lf 8265006124671624773776) (lf 126454307012636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128106595147913) (lf 1144039658134257764) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007667) (lf 7969786154746709934100) (lf 1007667) (lf 1007667)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 9060384792) (lf 1204357) (lf 1204357)) (node (lf 3557138469) (lf 8412724189696705167388) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 1103463281961631756) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 8781623037976501747732) (lf 2040053) (lf 2040053))) (node (node (lf 42334217805837) (lf 12482723851) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 12885426228) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103972048137830297449857048) (lf 5903624711100845686792) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3227907) (lf 7969732118148251156512) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 139646433132555) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 125358016593996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076771388835266596) (lf 999900281473581064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 972878685722574886) (lf 3457325) (lf 3457325))) (node (node (lf 990878240020267148) (lf 1116998268757737496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 1008916274808094792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176133265261412394) (lf 5903633724897170210836) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539301) (lf 7969885260326791331908) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 837755301926486044) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 94565113954348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 765696607303057434) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988130267224) (lf 8560027923010472411158) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 81605370723245044590002182) (lf 868363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 105560230330420) (lf 12819243183) (lf 12819243183)) (node (lf 15101305037) (lf 7231799291609604079624) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 972878685319921696) (lf 3260685) (lf 3260685))) (node (node (lf 86871553228934) (lf 139646433312779) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117051) (lf 15301689444) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029808136231) (lf 8781623031379431981064) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 7969786166841337839658) (lf 3408193) (lf 3408193))) (node (node (lf 14966595743) (lf 7114227736) (lf 14966595743) (lf 14966595743)) (node (lf 6912794691) (lf 1026932872340865100) (lf 6912794691) (lf 6912794691)) (node (lf 130307430383788) (lf 6125039689778361270292) (lf 130307430383788) (lf 130307430383788)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 918828887084204043) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 8265006130714777223212) (lf 58827831877675) (lf 58827831877675)) (node (lf 696403) (lf 134702523875376) (lf 696403) (lf 696403)) (node (lf 2105589) (lf 891813891356016662) (lf 2105589) (lf 2105589))) (node (node (lf 3288473609) (lf 1116994971498381370) (lf 3288473609) (lf 3288473609)) (node (lf 532529) (lf 123152416636980) (lf 532529) (lf 532529)) (node (lf 1585320401457315872) (lf 6272631650169745866760) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293463) (lf 7969759141945038684196) (lf 3293463) (lf 3293463))) (node (node (lf 87421711769747) (lf 864785690750451736) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926222913568) (lf 8486529196882861523002) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266164902) (lf 8191020978444014092300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457353) (lf 8191246178216592326704) (lf 3457353) (lf 3457353))) (node (node (lf 87046201075363972919787536) (lf 9150359765465805717532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259970569) (lf 1144050653250650196) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657385143260479536) (lf 8560027921910960783380) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3375485))) (node (node (node (lf 79174032212100) (lf 9060384820) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532859376786292772) (lf 1035922479140995116) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510288981) (lf 1103512763341062206) (lf 6510288981) (lf 6510288981)) (node (lf 141304358756543) (lf 8781623039076013375510) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10134659219) (lf 1026930675263766600) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703204) (lf 109964048269376) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 17248821409) (lf 8781397851398063046664) (lf 17248821409) (lf 17248821409)) (node (lf 3244321) (lf 8560172045895129923620) (lf 3244321) (lf 3244321))) (node (node (lf 10477894764999764770828) (lf 12885426200) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033746499) (lf 1008911876761583680) (lf 5033746499) (lf 5033746499)) (node (lf 8121032777) (lf 7305631306099873546252) (lf 8121032777) (lf 8121032777)) (node (lf 3359063) (lf 909835988728627270) (lf 3359063) (lf 3359063))) (node (node (lf 2617548835) (lf 9150422815860589019164) (lf 2617548835) (lf 2617548835)) (node (lf 128107668906181) (lf 1103458883646619656) (lf 128107668906181) (lf 128107668906181)) (node (lf 111830139851395718072385586) (lf 891813891221798932) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 85770966892555)))) (node (node (node (node (lf 1204359) (lf 123151744958475) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 9371972895929856196636) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980293) (lf 1103464382010146836) (lf 13758980293) (lf 13758980293)) (node (lf 8121147495) (lf 6493974572352735019030) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 13422878792) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 15033172020) (lf 3288719403) (lf 3288719403)) (node (lf 16644776136) (lf 828743704423596040) (lf 16644776136) (lf 16644776136)) (node (lf 3350935) (lf 7231871362397781671968) (lf 3350935) (lf 3350935))) (node (node (lf 85771907383428) (lf 1117015860944044043) (lf 85771907383428) (lf 85771907383428)) (node (lf 104466155454618) (lf 15033172052) (lf 104466155454618) (lf 104466155454618)) (node (lf 130307766132933) (lf 7305793433487435923464) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424565) (lf 7305793449980110340134) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 1008916274136809496) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 9150611991234194735176) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742821) (lf 6493929535256949604372) (lf 7315742821) (lf 7315742821)) (node (lf 3359083) (lf 8191327255104513048646) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483134469) (lf 85767544340491) (lf 2483134469) (lf 2483134469)) (node (lf 3288653861) (lf 105564659515436) (lf 3288653861) (lf 3288653861)) (node (lf 7449731143) (lf 1103473179177041956) (lf 7449731143) (lf 7449731143)) (node (lf 141303956185305) (lf 7305658333195195957270) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1433745) (lf 16644137080) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 109956800512052) (lf 16040452267) (lf 16040452267)) (node (lf 6510338127) (lf 8559964864919107715080) (lf 6510338127) (lf 6510338127)) (node (lf 3211535) (lf 7305766425083811184672) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768329) (lf 10469212184) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551866527) (lf 136354877866086) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777095) (lf 5682263784414951669772) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522881) (lf 7969903260431649685546) (lf 3522881) (lf 3522881))) (node (node (lf 12819095703) (lf 1035951066443415576) (lf 12819095703) (lf 12819095703)) (node (lf 1035937878814244998) (lf 1026943867054456916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735143) (lf 7305631310497920057364) (lf 8523735143) (lf 8523735143)) (lf 3391859))) (node (node (node (lf 188423) (lf 1026915279751708683) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 9150449846254446313516) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544308436063486623812) (lf 1103500667773452336) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007261) (lf 1071957876451164182) (lf 2007261) (lf 2007261))) (node (node (lf 11879456909) (lf 105562176651328) (lf 11879456909) (lf 11879456909)) (node (lf 105564995961004) (lf 1144039658134208564) (lf 105564995961004) (lf 105564995961004)) (node (lf 193520556769312) (lf 7969732104954111623176) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162395) (lf 7969786163542802956324) (lf 3162395) (lf 3162395))) (node (node (lf 10537361555) (lf 1026915279751708696) (lf 10537361555) (lf 10537361555)) (node (lf 141300197744801) (lf 1144016568390074426) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500755045) (lf 6272568601973985820684) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342667) (lf 8781623053369664536624) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454623) (lf 1035913683047710748) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512069) (lf 1035951066711900256) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 7305658332095684329492) (lf 974965) (lf 974965)) (lf 3473789))) (node (node (node (lf 109960827576454) (lf 123154631229492) (lf 109960827576454) (lf 109960827576454)) (node (lf 11068532859376786243596) (lf 1008900881645305900) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510288969) (lf 1103500669249847366) (lf 6510288969) (lf 6510288969)) (node (lf 1153061708850118846) (lf 7969714100451206758426) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10403111059) (lf 1026932871938015243) (lf 10403111059) (lf 10403111059)) (node (lf 1573049) (lf 12885770304) (lf 1573049) (lf 1573049)) (node (lf 7181475939) (lf 7969759126551875895304) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 8781623046772594769956) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 15033171992) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 1116998268758081600) (lf 14161600707) (lf 14161600707)) (node (lf 128108608659657) (lf 6494001588452941152268) (lf 128108608659657) (lf 128108608659657)) (node (lf 3318163) (lf 1071965575314260038) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 8486367050803601473564) (lf 6644097059) (lf 6644097059)) (node (lf 14564270217) (lf 1103472077786349576) (lf 14564270217) (lf 14564270217)) (node (lf 2007219) (lf 1044936278552674324) (lf 2007219) (lf 2007219)) (lf 85763786211339))))) (node (node (node (node (node (lf 286725) (lf 9328558104) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 9150503880653881835548) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 1103489669972656136) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859763) (lf 8560172037099036901396) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 7113965579) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 9150611975841031946284) (lf 130303739125901) (lf 130303739125901)) (node (lf 8120901657) (lf 6124949611188743929864) (lf 8120901657) (lf 8120901657)) (node (lf 17249067233) (lf 1044936278955327514) (lf 17249067233) (lf 17249067233))) (node (node (lf 7748434236364146507923) (lf 125353386082388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 123158724870216) (lf 16644571321) (lf 16644571321)) (node (lf 15369789603) (lf 8560081958509419560968) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 7305703377987562766374) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 17046683672) (lf 88521223348365) (lf 88521223348365)) (node (lf 42336097181763) (lf 9150503904843137646664) (lf 42336097181763) (lf 42336097181763)) (node (lf 1117020816129425608) (lf 828759097855049740) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3514795) (lf 1044957171689521246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 136348502523928) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 11543150636) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 101165002874900) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114800375) (lf 8560009908611962896406) (lf 17114800375) (lf 17114800375))) (node (node (lf 6346382602072256233604) (lf 15033491552) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 17046683700) (lf 4228243499) (lf 4228243499)) (node (lf 122060556353738) (lf 8191020976244990836744) (lf 122060556353738) (lf 122060556353738)) (node (lf 3211529) (lf 828759099197227040) (lf 3211529) (lf 3211529))) (node (node (lf 10470203524) (lf 125351439925259) (lf 10470203524) (lf 10470203524)) (node (lf 69823350956091) (lf 17046683732) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003056068993060733092) (lf 7969885227341442498568) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391803) (lf 8560181054193896308774) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 112155823800344) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 1008918473160163404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892973) (lf 8191029990041315360788) (lf 892973) (lf 892973)) (node (lf 3539307) (lf 8781695136252470034526) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000343173) (lf 1116978477548142599) (lf 10000343173) (lf 10000343173)) (node (lf 7046750217) (lf 126455380754476) (lf 7046750217) (lf 7046750217)) (node (lf 15101141137) (lf 1103509463061299236) (lf 15101141137) (lf 15101141137)) (node (lf 9445854497302812229816) (lf 828759098526138390) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1433759) (lf 102263641767994) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1117004865827602484) (lf 1450033) (lf 1450033)) (node (lf 15101321375) (lf 6493974564656153624584) (lf 15101321375) (lf 15101321375)) (node (lf 3178773) (lf 8191327234213792120864) (lf 3178773) (lf 3178773))) (node (node (lf 48929945329673) (lf 1026906483658555416) (lf 48929945329673) (lf 48929945329673)) (node (lf 1144019871287591070) (lf 9150449853951027707962) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342661) (lf 999900284157935664) (lf 3342661) (lf 3342661))) (node (node (lf 35736342732825) (lf 126450951569432) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259987013) (lf 125351439925332) (lf 57729259987013) (lf 57729259987013)) (node (lf 17047609574) (lf 6272631656766815633428) (lf 17047609574) (lf 17047609574)) (lf 3424633))) (node (node (node (lf 1368199) (lf 425995) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 9371846803936382615596) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376071191) (lf 134703329247300) (lf 6376071191) (lf 6376071191)) (node (lf 69826438225983) (lf 7969876227838769135638) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879587985) (lf 105560230330379) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 109963645616186) (lf 1466419) (lf 1466419)) (node (lf 15101321377) (lf 828753600028393480) (lf 15101321377) (lf 15101321377)) (node (lf 3391773) (lf 891813892295540772) (lf 3391773) (lf 3391773))) (node (node (lf 6862900449933387776138) (lf 109955995041816) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620231119024) (lf 9371846814931498893376) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121032807) (lf 7010456379322219577356) (lf 8121032807) (lf 8121032807)) (node (lf 3539277) (lf 999903583229689918) (lf 3539277) (lf 3539277))) (node (node (lf 864779649745649808) (lf 109961632350236) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490512009) (lf 9150621013826612281444) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 7969759133148945661972) (lf 974899) (lf 974899)) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263909990424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 85769021194268) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094792527882) (lf 1103503963624030216) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 958565) (lf 7969903248337021779988) (lf 958565) (lf 958565))) (node (node (lf 1400971) (lf 139647037456436) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 1144008871808679980) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972287513) (lf 7969624018563054534664) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248821441) (lf 7231862355198526914592) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004497941) (lf 136348502523988) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957909034) (lf 136352864600136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280644) (lf 891813890416492552) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 882806693175001126) (lf 3375405) (lf 3375405))) (node (node (lf 720662262378037388) (lf 105558753935384) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042086981) (lf 1117002666804412488) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 891813890684928012) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 7969885257028256448574) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 85771235524636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 94563637559340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832738445) (lf 134702523662358) (lf 14832738445) (lf 14832738445)) (node (lf 13872496543863466164312) (lf 828752501456273430) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7527046286980775231620) (lf 15435874315) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 1116994970222805044) (lf 7449600047) (lf 7449600047)) (node (lf 1843421) (lf 6124994647185017716744) (lf 1843421) (lf 1843421)) (node (lf 3178765) (lf 8560081971703559094304) (lf 3178765) (lf 3178765))) (node (node (lf 86871553228934) (lf 1117019160754192486) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732696719620923834398) (lf 136354475212896) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 61029942616135) (lf 7969903241739952013320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162431) (lf 8560289140584953397286) (lf 3162431) (lf 3162431))) (node (node (lf 10805829787) (lf 123151745450008) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 8486511192379956658252) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 6272586620770541846548) (lf 15906676941) (lf 15906676941)) (lf 3408241))) (node (node (node (lf 11074117765) (lf 94561490010123) (lf 11074117765) (lf 11074117765)) (node (lf 7046832137) (lf 8412553061706957799468) (lf 7046832137) (lf 7046832137)) (node (lf 15034056848) (lf 101166210834470) (lf 15034056848) (lf 15034056848)) (node (lf 1007723) (lf 8560081966206000955414) (lf 1007723) (lf 1007723))) (node (node (lf 2214731789) (lf 102261695397899) (lf 2214731789) (lf 2214731789)) (node (lf 401453) (lf 136347495596084) (lf 401453) (lf 401453)) (node (lf 1843297) (lf 7969714090555602108424) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 7969741127546529169444) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 1144000075715018776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 102261695610938) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394278) (lf 7305577262904345001996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293511) (lf 7969876242132420296752) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293649) (lf 774704903452196892) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729259986953) (lf 1144040757645852756) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654017630382) (lf 7305649324896429572116) (lf 139654017630382) (lf 139654017630382)) (lf 3539321))) (node (node (node (lf 4899151881) (lf 105557411659787) (lf 4899151881) (lf 4899151881)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856315781190) (lf 134705745166440) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 14093884496544365527102) (lf 7969903249436533407766) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1543675923) (lf 1144019866924613643) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (node (lf 15101304993) (lf 7969741112153366380552) (lf 15101304993) (lf 15101304993)) (node (lf 3522845) (lf 1071957877390688292) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 136347495333912) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1116998268757901376) (lf 1597507) (lf 1597507)) (node (lf 860261) (lf 6051252709085342334988) (lf 860261) (lf 860261)) (node (lf 3473749) (lf 972885284000301124) (lf 3473749) (lf 3473749))) (node (node (lf 1008911880453079184) (lf 10469851164) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14564270277) (lf 1117019159479009382) (lf 14564270277) (lf 14564270277)) (node (lf 811091) (lf 8560081965106489327636) (lf 811091) (lf 811091)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 5637341195) (lf 1335429) (lf 1335429)) (node (lf 6778363941) (lf 8486511165991677591580) (lf 6778363941) (lf 6778363941)) (node (lf 42336231399437) (lf 666609718919331852) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 8560289130689348747284) (lf 2007269) (lf 2007269))) (node (node (lf 80999653353768227677749252) (lf 12483387450) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 13422362676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136904298930377) (lf 6051198663690790535176) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260675) (lf 8560027928508030550048) (lf 3260675) (lf 3260675))) (node (node (lf 46732801122309) (lf 123154362876000) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911276715) (lf 126457528238156) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076773038304034852) (lf 1044936277747367944) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522861) (lf 999900283486847014) (lf 3522861) (lf 3522861))) (node (node (lf 990879889489035404) (lf 1144019866924613656) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681115941660810297348) (lf 9150593976835685220424) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 109412288167125515646877738) (lf 6051207677487115059220) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408231) (lf 8560181070686570725444) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483101701) (lf 864776894657298443) (lf 2483101701) (lf 2483101701)) (node (lf 126455045701766) (lf 1116987273641361452) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989323) (lf 1103472079396962336) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456473) (lf 6494001593950499291158) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187979) (lf 1138794) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 1116998268757737524) (lf 16040468655) (lf 16040468655)) (node (lf 15101304989) (lf 7305586267904576503816) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 999900283084193824) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 1144050653854679160) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200686117039) (lf 136354743648356) (lf 140200686117039) (lf 140200686117039)) (node (lf 108203214782563847118798918) (lf 8560289124092278980616) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440961) (lf 891813892698193962) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 136347495596056) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 9150611993433217990732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 6272613642368306118676) (lf 1957999) (lf 1957999)) (lf 3506545))) (node (node (node (lf 13221798021) (lf 94567060373548) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 8412580083304722071596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728707) (lf 101166881923120) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 972878684648833046) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 1144016568389681163) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 1117015860944044084) (lf 106114751783085) (lf 106114751783085)) (node (lf 1585320401457315872) (lf 6493992579054663139336) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408153) (lf 828759099465662500) (lf 3408153) (lf 3408153))) (node (node (lf 102815008792731) (lf 918828887084204056) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 9150611983537613340730) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870067985174806694) (lf 8559955859918876213260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162443) (lf 8560181059691454447664) (lf 3162443) (lf 3162443))) (node (node (lf 87046201075363972785569808) (lf 10469408796) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57730333745161) (lf 8486529217773582450784) (lf 57730333745161) (lf 57730333745161)) (node (lf 202317522370608) (lf 6494001592850987663380) (lf 202317522370608) (lf 202317522370608)) (lf 3391869))) (node (node (node (lf 900799099506311300) (lf 5637570571) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421184014633310388236) (lf 94565114216492) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5973385289) (lf 1103490773510832196) (lf 5973385289) (lf 5973385289)) (node (lf 140204310257855) (lf 6272613645666841002010) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403094675) (lf 1035937874518523976) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 12885590080) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9445746397716005191840) (lf 6494019600652427411464) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277089) (lf 7969885242734605287460) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635348) (lf 13422362648) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356277955) (lf 9371954901322555981888) (lf 13356277955) (lf 13356277955)) (node (lf 991337) (lf 7969714092754625363980) (lf 991337) (lf 991337)) (node (lf 3424599) (lf 972886383511928902) (lf 3424599) (lf 3424599))) (node (node (lf 2885984291) (lf 7379562406379015110684) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 1103463281693196296) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023669) (lf 909828289731313684) (lf 2023669) (lf 2023669)) (lf 102263641554955)))) (node (node (node (node (lf 1335431) (lf 123154631229464) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 1035913683316555804) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832738507) (lf 693635714730115092) (lf 14832738507) (lf 14832738507)) (node (lf 991351) (lf 828750302432985110) (lf 991351) (lf 991351))) (node (node (lf 112710479126669) (lf 13690830859) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 15301640244) (lf 3288719399) (lf 3288719399)) (node (lf 136354476007624) (lf 7010429355525432049672) (lf 136354476007624) (lf 136354476007624)) (node (lf 3482023) (lf 7305658338692754096160) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 1117015862219309152) (lf 85771907383428) (lf 85771907383428)) (node (lf 104466155389082) (lf 15301640276) (lf 104466155389082) (lf 104466155389082)) (node (lf 128108474179749) (lf 7969876220142187741192) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 7969876236634862157862) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 1026930672914726936) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 1035937872572366920) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742797) (lf 828744804740546580) (lf 7315742797) (lf 7315742797)) (node (lf 3391851) (lf 8560262136579375169606) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630618117) (lf 85771235786780) (lf 4630618117) (lf 4630618117)) (node (lf 2617548809) (lf 109962706092076) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 1103478676735262756) (lf 7449862223) (lf 7449862223)) (node (lf 141303956185273) (lf 7969741119849947774998) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302667) (lf 17046757502) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 1008916274136809524) (lf 12819226791) (lf 12819226791)) (node (lf 8523620447) (lf 6125012661583527231496) (lf 8523620447) (lf 8523620447)) (node (lf 3244303) (lf 7305793446681575456800) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233367) (lf 864776894657298456) (lf 48930482233367) (lf 48930482233367)) (node (lf 864796144299262110) (lf 139653412798566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407277777063) (lf 5903624713299868942348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 855785096081817648) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 1117015860944044056) (lf 14966579351) (lf 14966579351)) (node (lf 126457260597382) (lf 123152416637012) (lf 126457260597382) (lf 126457260597382)) (node (lf 69826438324327) (lf 7453205263087864905748) (lf 69826438324327) (lf 69826438324327)) (lf 3539315))) (node (node (node (lf 319495) (lf 94565113888779) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 9371810775139363586092) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308436063486623764) (lf 972874284790382640) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1941725) (lf 7305766419586253045782) (lf 1941725) (lf 1941725))) (node (node (lf 1187981) (lf 105562445086784) (lf 1187981) (lf 1187981)) (node (lf 97318457409680) (lf 1144040757645852724) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101321437) (lf 8560027915313891016712) (lf 15101321437) (lf 15101321437)) (node (lf 3195163) (lf 8560081973902582349860) (lf 3195163) (lf 3195163))) (node (node (lf 12550643867) (lf 94565113888792) (lf 12550643867) (lf 12550643867)) (node (lf 106115288670369) (lf 9372062984415078187066) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274597) (lf 6493929530858903093260) (lf 7047274597) (lf 7047274597)) (node (lf 3375437) (lf 8781695110963702595632) (lf 3375437) (lf 3375437))) (node (node (lf 106113677893777) (lf 1116978477548339228) (lf 106113677893777) (lf 106113677893777)) (node (lf 119310502125765) (lf 9371981940512506298464) (lf 119310502125765) (lf 119310502125765)) (node (lf 958563) (lf 7969741118750436147220) (lf 958563) (lf 958563)) (lf 3506557))) (node (node (node (lf 109960827576452) (lf 125353386082356) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292645) (lf 9150593961442522431532) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120967257) (lf 1103509465343000646) (lf 8120967257) (lf 8120967257)) (node (lf 1153061708849987774) (lf 7969732114849716273178) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12013723795) (lf 112157300195339) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 136352327729216) (lf 16644571321) (lf 16644571321)) (node (lf 7181492323) (lf 8781415865796572561416) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 8560289139485441769508) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 15301640216) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 1144019866924957760) (lf 15235342531) (lf 15235342531)) (node (lf 136904835915977) (lf 828753600296828940) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408225) (lf 1044946176573243466) (lf 3408225) (lf 3408225))) (node (node (lf 11208532131) (lf 864776897476165660) (lf 11208532131) (lf 11208532131)) (node (lf 15638012041) (lf 1103473177297993736) (lf 15638012041) (lf 15638012041)) (node (lf 2023651) (lf 1071957876316946452) (lf 2023651) (lf 2023651)) (lf 85771235328024))))) (node (node (node (node (node (lf 155655) (lf 1105944) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 1008892084881096732) (lf 12013854883) (lf 12013854883)) (node (lf 58829174300739) (lf 1103490769484300296) (lf 58829174300739) (lf 58829174300739)) (node (lf 1728691) (lf 7969885233938512265236) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 9329000500) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 9371972904725949218860) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332425) (lf 6272523563778688778248) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067201) (lf 6125057710773940551712) (lf 17249067201) (lf 17249067201))) (node (node (lf 1220629) (lf 125351037141003) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 125357748158536) (lf 1531963) (lf 1531963)) (node (lf 1035953273856082082) (lf 8781442887394336833544) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244331) (lf 7969786164642314584102) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682645) (lf 1008908577555300376) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734412161093) (lf 1008916274136907848) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355080093896) (lf 7231916387398939181068) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539297) (lf 1071978769453793374) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335443) (lf 139647037456408) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 837764092583641132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832738501) (lf 1103489670777962516) (lf 14832738501) (lf 14832738501)) (node (lf 16712130791) (lf 6125057705276382412822) (lf 16712130791) (lf 16712130791))) (node (node (lf 7526974222789667537028) (lf 15033171979) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 900822184887795764) (lf 7449468971) (lf 7449468971)) (node (lf 122060556353690) (lf 8559955857719852957704) (lf 122060556353690) (lf 122060556353690)) (node (lf 3227913) (lf 7231916398394055458848) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (node (lf 69823350956079) (lf 125359358771296) (lf 69823350956079) (lf 69823350956079)) (node (lf 9003074083391570215076) (lf 8191246156226359771144) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 7969903258232626429990) (lf 3473723) (lf 3473723))) (node (node (lf 4228112407) (lf 1008918473160097816) (lf 4228112407) (lf 4228112407)) (node (lf 1026930679425286276) (lf 112157300260940) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693645) (lf 8559964871516177481748) (lf 7315693645) (lf 7315693645)) (lf 3244399))) (node (node (node (lf 11074084997) (lf 1116978477548142603) (lf 11074084997) (lf 11074084997)) (node (lf 3288637449) (lf 11543593004) (lf 3288637449) (lf 3288637449)) (node (lf 15034056904) (lf 1103478676869480486) (lf 15034056904) (lf 15034056904)) (node (lf 9187586568371679461560) (lf 7305703369191469744150) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 783713206245867654) (lf 102263910203450) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 4362477615) (lf 123151745450036) (lf 4362477615) (lf 4362477615)) (node (lf 140202833862815) (lf 828750301493461000) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195157) (lf 6494001601647080685604) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233353) (lf 1035913683047514136) (lf 48930482233353) (lf 48930482233353)) (node (lf 1144019321196232862) (lf 8412616119798322495546) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805726941383) (lf 828743704692031500) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162439) (lf 1044936280431722544) (lf 3162439) (lf 3162439))) (node (node (lf 53328528777241) (lf 1144040757645852696) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 1117018059967332436) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040902830) (lf 6493992585651732906004) (lf 16040902830) (lf 16040902830)) (lf 3449251))) (node (node (node (lf 1630343) (lf 1138740) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 5973270551) (lf 134703463465030) (lf 5973270551) (lf 5973270551)) (node (lf 14093884496544902529118) (lf 8191237156723686408214) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1319057) (lf 1116998269764829248) (lf 1319057) (lf 1319057)) (node (lf 3959857203) (lf 12482936890) (lf 3959857203) (lf 3959857203)) (node (lf 141302345490593) (lf 7010510420318724866056) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440925) (lf 972878685588357156) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 123151745187864) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 918839884214009920) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274569) (lf 7305604284502109274124) (lf 7047274569) (lf 7047274569)) (node (lf 3375445) (lf 1044939579503476798) (lf 3375445) (lf 3375445))) (node (node (lf 1008894837821505680) (lf 10469670940) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107668906183) (lf 9371981942711529554020) (lf 128107668906183) (lf 128107668906183)) (node (lf 1007715) (lf 828759098391920660) (lf 1007715) (lf 1007715)) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 105562444922904) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1116978477548601372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 1103509461182251016) (lf 13758980291) (lf 13758980291)) (node (lf 958549) (lf 8191327227616722354196) (lf 958549) (lf 958549))) (node (node (lf 1663115) (lf 139646432870411) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 9372062976718496792620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426865689) (lf 8559919828922833928200) (lf 66526426865689) (lf 66526426865689)) (node (lf 1157564758855778496) (lf 7305649331493499338784) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 46731190542357) (lf 136348770959444) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957909018) (lf 139651399532616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280612) (lf 909828288926007304) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391789) (lf 891813892429758502) (lf 3391789) (lf 3391789))) (node (node (lf 990879889489084564) (lf 1026926274868150296) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412128261) (lf 1144024264971288648) (lf 46734412128261) (lf 46734412128261)) (node (lf 109412288176133265261609034) (lf 1044936278015803404) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457381) (lf 8191246185913173721150) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 1008900880973856812) (lf 127005338427555) (lf 127005338427555)) (node (lf 15906480269) (lf 1103489670912180246) (lf 15906480269) (lf 15906480269)) (node (lf 1693419988264583272) (lf 7231862349700968775702) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385041) (lf 15436177510) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 900825483422728244) (lf 11879702699) (lf 11879702699)) (node (lf 1810637) (lf 6493929528659879837704) (lf 1810637) (lf 1810637)) (node (lf 3195149) (lf 882806692772347936) (lf 3195149) (lf 3195149))) (node (node (lf 10134634630) (lf 136347495776267) (lf 10134634630) (lf 10134634630)) (node (lf 106115691405487) (lf 139653010145376) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029942616103) (lf 8191327221019652587528) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309887) (lf 8781650069469870669862) (lf 3309887) (lf 3309887))) (node (node (lf 10805829783) (lf 125351037141016) (lf 10805829783) (lf 10805829783)) (node (lf 5302198343) (lf 1008918473831350348) (lf 5302198343) (lf 5302198343)) (node (lf 15906676909) (lf 828747003763834900) (lf 15906676909) (lf 15906676909)) (lf 3441009))) (node (node (node (lf 13221601413) (lf 11543085067) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667527831560) (lf 9150422824656682041388) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15034024080) (lf 1103490771497566246) (lf 15034024080) (lf 15034024080)) (node (lf 1007675) (lf 855785094336987158) (lf 1007675) (lf 1007675))) (node (node (lf 3288473613) (lf 102263910383674) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 139646433132596) (lf 4362477613) (lf 4362477613)) (node (lf 53332690018337) (lf 8560009900915381501960) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227927) (lf 8560036937906308562980) (lf 3227927) (lf 3227927))) (node (node (lf 10404098780955983101962) (lf 94561490010136) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 175926223028256) (lf 1116994970223018042) (lf 175926223028256) (lf 175926223028256)) (node (lf 8781695141208057757862) (lf 7453151215494289850380) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342663) (lf 8191237171017337569328) (lf 3342663) (lf 3342663))) (node (node (lf 87045020344130017658339344) (lf 8412490002516081475612) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745221) (lf 136347495776340) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944113) (lf 7969732111551181389844) (lf 7449944113) (lf 7449944113)) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 105562444922932) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 1008900880974118956) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856315781142) (lf 127555697860712) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 141304358953183) (lf 8191327228716233981974) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1812111379) (lf 109956800512007) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 12483117114) (lf 12550824083) (lf 12550824083)) (node (lf 17248821465) (lf 8191102041038283653128) (lf 17248821465) (lf 17248821465)) (node (lf 3178785) (lf 7969849213937586257956) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 139646432870424) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 8412724209487914467392) (lf 4765294659) (lf 4765294659)) (node (lf 8121032805) (lf 6272613637970259607564) (lf 8121032805) (lf 8121032805)) (node (lf 3490133) (lf 999906881764573252) (lf 3490133) (lf 3490133))) (node (node (lf 1008911880453062800) (lf 136349911810076) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15638012101) (lf 9372063008604333998182) (lf 15638012101) (lf 15638012101)) (node (lf 811059) (lf 855785094202769428) (lf 811059) (lf 811059)) (lf 9059893259)))) (node (node (node (node (lf 1597573) (lf 9328820248) (lf 1597573) (lf 1597573)) (node (lf 6778429477) (lf 9150593952646429409308) (lf 6778429477) (lf 6778429477)) (node (lf 1495254455082893380) (lf 693631316683603980) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2023543) (lf 6051252714582900473878) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 12886007872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 13690830900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15034163400) (lf 6124985639985762959368) (lf 15034163400) (lf 15034163400)) (node (lf 3293443) (lf 6494001599448057430048) (lf 3293443) (lf 3293443))) (node (node (lf 83417800140907063963435012) (lf 123152416636939) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911211163) (lf 13691076684) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474425541) (lf 1071957875511640072) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375413) (lf 1044936279760633894) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 918844280247222296) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 8486529204579442917448) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941613) (lf 6124994653782087483412) (lf 1941613) (lf 1941613)) (node (lf 3424615) (lf 8191327254005001420868) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630585349) (lf 918820090991050763) (lf 4630585349) (lf 4630585349)) (node (lf 126455515504774) (lf 1144008871808237612) (lf 126455515504774) (lf 126455515504774)) (node (lf 7449731147) (lf 1103478676466827296) (lf 7449731147) (lf 7449731147)) (node (lf 136905775456441) (lf 828753600967917590) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187975) (lf 16644104312) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 1144019866924613684) (lf 11745452199) (lf 11745452199)) (node (lf 14832738461) (lf 7969669054559328321544) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 1044936279357980704) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 1144050653250650123) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117023) (lf 139653278580836) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563847118798886) (lf 8781695088973470040072) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473729) (lf 1044936280029069354) (lf 3473729) (lf 3473729))) (node (node (lf 12819095707) (lf 139646433132568) (lf 12819095707) (lf 12819095707)) (node (lf 109964519030918) (lf 1117004865827848268) (lf 109964519030918) (lf 109964519030918)) (node (lf 7449960551) (lf 828750302298767380) (lf 7449960551) (lf 7449960551)) (lf 3539313))) (node (node (node (lf 1105927) (lf 1008900880973791243) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 8486367059599694495788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728659) (lf 1103489672657010736) (lf 1728659) (lf 1728659)) (node (lf 2105565) (lf 999900282413105174) (lf 2105565) (lf 2105565))) (node (node (lf 9731940489) (lf 900825487650652224) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 1144037459110920244) (lf 106114751766673) (lf 106114751766673)) (node (lf 193520556818464) (lf 828752500516749320) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424537) (lf 7231916400593078714404) (lf 3424537) (lf 3424537))) (node (node (lf 10671595675) (lf 94563637493784) (lf 10671595675) (lf 10671595675)) (node (lf 106115691389089) (lf 9371972912422530613306) (lf 106115691389089) (lf 106115691389089)) (node (lf 1908841) (lf 8781316788803793485836) (lf 1908841) (lf 1908841)) (node (lf 3195211) (lf 7969903263730184568880) (lf 3195211) (lf 3195211))) (node (node (lf 106113677910173) (lf 900805692213329948) (lf 106113677910173) (lf 106113677910173)) (node (lf 12101532535098123534404) (lf 1026943867457142880) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 202317522337840) (lf 828753600833699860) (lf 202317522337840) (lf 202317522337840)) (lf 3416479))) (node (node (node (lf 900799099506311300) (lf 9328820276) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786292748) (lf 1116987273641623596) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8120901717) (lf 1103500669115629636) (lf 8120901717) (lf 8120901717)) (node (lf 140203773386943) (lf 828750302701420570) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 109960223342664) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 125357211287616) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1859683) (lf 828755799051681800) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 8560181053094384680996) (lf 3211559) (lf 3211559))) (node (node (lf 1279039888305635340) (lf 13690830872) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 9371972915721065496640) (lf 13624713411) (lf 13624713411)) (node (lf 860233) (lf 8781370831999322030092) (lf 860233) (lf 860233)) (node (lf 3490135) (lf 999907981276201030) (lf 3490135) (lf 3490135))) (node (node (lf 2886000675) (lf 864776895999770652) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 1103464381204840456) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007267) (lf 972878684514615316) (lf 2007267) (lf 2007267)) (lf 85763786211335)))) (node (node (node (node (lf 1597575) (lf 125353386082328) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 1116978477548781596) (lf 94569074278532) (lf 94569074278532)) (node (lf 15906480331) (lf 720657312494387220) (lf 15906480331) (lf 15906480331)) (node (lf 8523800679) (lf 7231844335302459260950) (lf 8523800679) (lf 8523800679))) (node (node (lf 112710479093893) (lf 1106004) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 15435874356) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007624) (lf 7231790284410349322248) (lf 136354476007624) (lf 136354476007624)) (node (lf 3514795) (lf 7969741125347505913888) (lf 3514795) (lf 3514795))) (node (node (lf 10470203538) (lf 1144037459715145824) (lf 10470203538) (lf 10470203538)) (node (lf 102816283967642) (lf 15435874388) (lf 102816283967642) (lf 102816283967642)) (node (lf 130307497435301) (lf 8191237149027105013768) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506485) (lf 8191237165519779430438) (lf 3506485) (lf 3506485))) (node (node (lf 6375612447) (lf 109958276907032) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 9150620998433449492552) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742765) (lf 7305586274501646270484) (lf 7315742765) (lf 7315742765)) (node (lf 3441003) (lf 8560289158177139441734) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 1008892084880637963) (lf 4630683653) (lf 4630683653)) (node (lf 7046750245) (lf 11543412780) (lf 7046750245) (lf 7046750245)) (node (lf 15101173961) (lf 134702523777060) (lf 15101173961) (lf 15101173961)) (node (lf 136904835801273) (lf 8560036930209727168534) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1433739) (lf 864793387331960843) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 1026930672914726964) (lf 16040452263) (lf 16040452263)) (node (lf 6510338079) (lf 6493947543058389352456) (lf 6510338079) (lf 6510338079)) (node (lf 3260687) (lf 8560172043696106668064) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346057) (lf 900805692213133336) (lf 48929945346057) (lf 48929945346057)) (node (lf 1144019871287689390) (lf 16643981418) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 135805324288199) (lf 6051198665889813790732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 882806693846089776) (lf 3178821) (lf 3178821))) (node (node (lf 14966841503) (lf 1035953265466703896) (lf 14966841503) (lf 14966841503)) (node (lf 126457193447558) (lf 1117015860944044116) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438291535) (lf 7969714097152671875092) (lf 69826438291535) (lf 69826438291535)) (lf 3252619))) (node (node (node (lf 581639) (lf 1116987274916986924) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 7527172396562072010796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308434414017740820) (lf 1103503966308384816) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753864851676) (lf 7969849206241004863510) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10805715081) (lf 1008911878707740736) (lf 10805715081) (lf 10805715081)) (node (lf 864788446912544912) (lf 136347495776308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101321433) (lf 8781388844198808289288) (lf 15101321433) (lf 15101321433)) (node (lf 3244315) (lf 8781442902787499622436) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 1116987273641295896) (lf 102815008776339) (lf 102815008776339)) (node (lf 141300197695665) (lf 7527172407557188288576) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032807) (lf 7231799293808627335180) (lf 8121032807) (lf 8121032807)) (node (lf 3440973) (lf 882809992917844030) (lf 3440973) (lf 3440973))) (node (node (lf 123705863938193) (lf 1144000075715215388) (lf 123705863938193) (lf 123705863938193)) (node (lf 128106595147973) (lf 1117015860944126048) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007735) (lf 8191102047635353419796) (lf 1007735) (lf 1007735)) (lf 3539325))) (node (node (node (lf 1138699) (lf 125351036878859) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 9371954890327439704108) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510288921) (lf 1103509466550960216) (lf 6510288921) (lf 6510288921)) (node (lf 1153061708313116862) (lf 828753601236353050) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14161207443) (lf 1144026463994478603) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 139650862661696) (lf 16644571321) (lf 16644571321)) (node (lf 6913024067) (lf 828759097586614280) (lf 6913024067) (lf 6913024067)) (node (lf 3408169) (lf 8781695104366632828964) (lf 3408169) (lf 3408169))) (node (node (lf 121506840682651) (lf 15435874328) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161633475) (lf 9372062987713613070400) (lf 14161633475) (lf 14161633475)) (node (lf 136904835899593) (lf 8560036924712169029644) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440993) (lf 999917876880851032) (lf 3440993) (lf 3440993))) (node (node (lf 11476967587) (lf 9150449837458353291292) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906121) (lf 1103478674856214536) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023635) (lf 7305793440084505690132) (lf 2023635) (lf 2023635)) (lf 94567060045848))))) (node (node (node (node (node (lf 286739) (lf 1138712) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 1026906483659014172) (lf 15235080355) (lf 15235080355)) (node (lf 12175202411205714526218) (lf 1103492968507588616) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108019663920054450) (lf 8191246162823429537812) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1155211) (lf 136348502523956) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 9371981911925203976236) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769429) (lf 6493884492663606050824) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 6493992592248802672672) (lf 17249018081) (lf 17249018081))) (node (node (lf 29139004465171) (lf 126452897726548) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576050203) (lf 126457259802696) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 855785093397463048) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 8560081975002093977638) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682637) (lf 1116994970222805016) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530505183301) (lf 1026930672914825288) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080077512) (lf 7969786150348663422988) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375461) (lf 1071984267011932264) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 85770967089180) (lf 1597587) (lf 1597587)) (node (lf 125355869642884) (lf 900814488306352172) (lf 125355869642884) (lf 125355869642884)) (node (lf 15906480325) (lf 1103490770289606676) (lf 15906480325) (lf 15906480325)) (node (lf 17114783975) (lf 6272631657866327261206) (lf 17114783975) (lf 17114783975))) (node (node (lf 7527046280383705464964) (lf 15301927012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1008908577555300404) (lf 4228243495) (lf 4228243495)) (node (lf 122060556288154) (lf 5903633718300100444168) (lf 122060556288154) (lf 122060556288154)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681))) (node (node (lf 10256524826167014998022) (lf 1144039658134208523) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11732417495893935505438) (lf 126458870415456) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9003074085041038983332) (lf 8560181037701221892104) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506491) (lf 8191327237512327004198) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 1026932871938015256) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878448541828) (lf 1117004865827668044) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693613) (lf 8781325800401094754324) (lf 7315693613) (lf 7315693613)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 1144000075715018763) (lf 13221568645) (lf 13221568645)) (node (lf 7046832165) (lf 136350985551916) (lf 7046832165) (lf 7046832165)) (node (lf 123158994157712) (lf 101166210785318) (lf 123158994157712) (lf 123158994157712)) (node (lf 9445854496202495295672) (lf 7969786155846221561878) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1187857) (lf 1008908580441292858) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 125351037141044) (lf 4362477615) (lf 4362477615)) (node (lf 17114587295) (lf 7231844327605877866504) (lf 17114587295) (lf 17114587295)) (node (lf 3227925) (lf 828753601907441700) (lf 3227925) (lf 3227925))) (node (node (lf 10330573015638421438472) (lf 85769020735512) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1581121) (lf 8412634134196832010298) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 7010429357724455305228) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 1071957878195994672) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293661) (lf 136347495776280) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745223) (lf 1144039658134208596) (lf 57730333745223) (lf 57730333745223)) (node (lf 17047609518) (lf 828752501322055700) (lf 17047609518) (lf 17047609518)) (lf 3473785))) (node (node (node (lf 1122313) (lf 102263641554996) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 8412634126500250615852) (lf 26941055131685) (lf 26941055131685)) (node (lf 5570617367) (lf 134704671424600) (lf 5570617367) (lf 5570617367)) (node (lf 14093884496544902529086) (lf 8560172038198548529174) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1450129) (lf 1116998268757737483) (lf 1450129) (lf 1450129)) (node (lf 3557187619) (lf 123157785346106) (lf 3557187619) (lf 3557187619)) (node (lf 15101305049) (lf 7305658325498614562824) (lf 15101305049) (lf 15101305049)) (node (lf 3473693) (lf 999900283352629284) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236565) (lf 125351036878872) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231053472) (lf 9150503900445091135552) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8121032805) (lf 7453178237092054122508) (lf 8121032805) (lf 8121032805)) (node (lf 3391829) (lf 1071961177267748926) (lf 3391829) (lf 3391829))) (node (node (lf 1008911880453079196) (lf 125354795368476) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119310502125705) (lf 1117018059967381604) (lf 119310502125705) (lf 119310502125705)) (node (lf 1007699) (lf 7305703368091958116372) (lf 1007699) (lf 1007699)) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 109960223064088) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1144000075715477532) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 1103512759717183496) (lf 112163810721930) (lf 112163810721930)) (node (lf 958517) (lf 8560262109091584475156) (lf 958517) (lf 958517))) (node (node (lf 1155085) (lf 12483354682) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 12482723892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769369) (lf 5534689829625983565832) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 7453223284083444187168) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 139647037456468) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957843482) (lf 13690896460) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678058756990325784612) (lf 972878683709308936) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440941) (lf 909828290939273254) (lf 3440941) (lf 3440941))) (node (node (lf 990879889489084556) (lf 1035933474257109016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926090784102505085681668) (lf 8412724213885960978504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133265261609002) (lf 7969885229540465754124) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506533) (lf 8191327250706466537534) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 10469212171) (lf 872488965) (lf 872488965)) (node (lf 95668720124038) (lf 1035922479140732972) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707854107422429315212) (lf 1103490770423824406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693419988264583256) (lf 7969732112650693017622) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 647199) (lf 1106026) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 1035933474257109044) (lf 11879702695) (lf 11879702695)) (node (lf 1810589) (lf 828744803935240200) (lf 1810589) (lf 1810589)) (node (lf 3244301) (lf 891813892027105312) (lf 3244301) (lf 3244301))) (node (node (lf 10604437638) (lf 136348770959466) (lf 10604437638) (lf 10604437638)) (node (lf 106115691405471) (lf 126459138850916) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731273252903) (lf 8560262102494514708488) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 8781695105466144456742) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 126450682986520) (lf 12819112095) (lf 12819112095)) (node (lf 6912811079) (lf 9150593979034708475980) (lf 6912811079) (lf 6912811079)) (node (lf 15906480301) (lf 7969687075554907602964) (lf 15906480301) (lf 15906480301)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 900814492534374444) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 7379562415175108132908) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 101166881873968) (lf 1728595) (lf 1728595)) (node (lf 208915397509228) (lf 882806692101259286) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 2214731785) (lf 1116994970222804999) (lf 2214731785) (lf 2214731785)) (node (lf 4362477585) (lf 1026943867054456884) (lf 4362477585) (lf 4362477585)) (node (lf 193520556818520) (lf 6125057697579801018376) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277079) (lf 8781397866791225835556) (lf 3277079) (lf 3277079))) (node (node (lf 10404224882845061103626) (lf 11543085080) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1441187619047604256) (lf 9150593969139103825978) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076843046387410583718) (lf 7969660049559096819724) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408201) (lf 7969885249331675054128) (lf 3408201) (lf 3408201))) (node (node (lf 87046200935750735069642768) (lf 774704904928591900) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166948361) (lf 139646433312852) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317522370664) (lf 8191093040436098662420) (lf 202317522370664) (lf 202317522370664)) (lf 3219847))) (node (node (node (lf 110510650499205) (lf 112155286732811) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068262641749675245580) (lf 1026915279752036396) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1777753) (lf 134706147819630) (lf 1777753) (lf 1777753)) (node (lf 141304358887647) (lf 8560262110191096102934) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1812127763) (lf 1008916276754251848) (lf 1812127763) (lf 1812127763)) (node (lf 102266595197074) (lf 136351925076026) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101272225) (lf 8560036922513145774088) (lf 15101272225) (lf 15101272225)) (node (lf 3211553) (lf 7969876235535350530084) (lf 3211553) (lf 3211553))) (node (node (lf 10477894764999764770828) (lf 12482723864) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 8486511185782886891584) (lf 5033730115) (lf 5033730115)) (node (lf 7047258185) (lf 828750301761896460) (lf 7047258185) (lf 7047258185)) (node (lf 3539285) (lf 1071964475802632260) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 139648446742556) (lf 1335331) (lf 1335331)) (node (lf 13490495625) (lf 1144050653250650218) (lf 13490495625) (lf 13490495625)) (node (lf 679987) (lf 882806691967041556) (lf 679987) (lf 679987)) (lf 85771235328007)))) (node (node (node (node (lf 1138823) (lf 123154362794008) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 1026906484061798428) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495254455082893324) (lf 134702523580428) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8523817079) (lf 6125039690877872898070) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017446539126980612) (lf 12885426187) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 688180) (lf 1433647) (lf 1433647)) (node (lf 16644833497) (lf 6493920521460625080328) (lf 16644833497) (lf 16644833497)) (node (lf 3318163) (lf 828753601639006240) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 1117015861950873696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104466155454634) (lf 136353133035596) (lf 104466155454634) (lf 104466155454634)) (node (lf 128108474425509) (lf 7969849198544423469064) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391797) (lf 1071957877524906022) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 109956800512024) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 1026930673317609544) (lf 125907840311491) (lf 125907840311491)) (node (lf 893035) (lf 6272568606372032331796) (lf 893035) (lf 893035)) (node (lf 3457383) (lf 8560262135479863541828) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409392645) (lf 85770967351324) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 102266124582956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 134702523744288) (lf 6375989319) (lf 6375989319)) (node (lf 136905775325369) (lf 7231871356900223533078) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302673) (lf 16643981323) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 918844280247222324) (lf 12819226795) (lf 12819226795)) (node (lf 1826911) (lf 8191029983444245594120) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1071957877122252832) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346069) (lf 774704900767711256) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551866543) (lf 15435907174) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108608643239) (lf 5534689831825006821388) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506497) (lf 7969885246033140170794) (lf 3506497) (lf 3506497))) (node (node (lf 14966579355) (lf 1026943867054456856) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 1144026463994724428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735147) (lf 7231844334202947633172) (lf 8523735147) (lf 8523735147)) (lf 3359091))) (node (node (node (lf 73735) (lf 1026915282100977708) (lf 73735) (lf 73735)) (node (lf 90068884532267570048622602) (lf 864785693569187884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972254741) (lf 1103490772168654896) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 1044936278686892054) (lf 2007277) (lf 2007277))) (node (node (lf 10805715085) (lf 918839882200645643) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 1117018059967332404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1585320401457315872) (lf 7305649318299359805448) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522841) (lf 7305703376888051138596) (lf 3522841) (lf 3522841))) (node (node (lf 102814874558611) (lf 1008900880973791256) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691323553) (lf 1116994970223198266) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274597) (lf 6051207673089068548108) (lf 7047274597) (lf 7047274597)) (node (lf 3244363) (lf 8191327243009885143088) (lf 3244363) (lf 3244363))) (node (node (lf 123705863954589) (lf 1026906483658752028) (lf 123705863954589) (lf 123705863954589)) (node (lf 12101532535098123534344) (lf 9150612004428334268512) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 202317388120112) (lf 7010510426915794632724) (lf 202317388120112) (lf 202317388120112)) (lf 3441021))) (node (node (node (lf 109960357789828) (lf 123154362794036) (lf 109960357789828) (lf 109960357789828)) (node (lf 11068532857727317475340) (lf 8412724198492798189612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5973385241) (lf 1103509465208782916) (lf 5973385241) (lf 5973385241)) (node (lf 1153061708850118878) (lf 7305631313796454940698) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14161191059) (lf 109958276907019) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 126456722931776) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6913040483) (lf 7305676339897124077576) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 8191327236412815376420) (lf 3227943) (lf 3227943))) (node (node (lf 1279038238836817932) (lf 688152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 9371981922920320254016) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 7969732107153134878732) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277145) (lf 1044943977549987910) (lf 3277145) (lf 3277145))) (node (node (lf 3422871587) (lf 8412580074508629049372) (lf 3422871587) (lf 3422871587)) (node (lf 15638143177) (lf 1103469878763061256) (lf 15638143177) (lf 15638143177)) (node (lf 2007251) (lf 999900282278887444) (lf 2007251) (lf 2007251)) (lf 85770966892568)))) (node (node (node (node (lf 1204363) (lf 126452897726488) (lf 1204363) (lf 1204363)) (node (lf 125355869642914) (lf 1144000075715657756) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980237) (lf 1103472078591655956) (lf 13758980237) (lf 13758980237)) (node (lf 1040503) (lf 7305631311597431685142) (lf 1040503) (lf 1040503))) (node (node (lf 112711552835717) (lf 688139) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 868404) (lf 7449485359) (lf 7449485359)) (node (lf 14967005339) (lf 7305577260705321746440) (lf 14967005339) (lf 14967005339)) (node (lf 3383707) (lf 8560036935707285307424) (lf 3383707) (lf 3383707))) (node (node (lf 10000416900) (lf 1144037459110920203) (lf 10000416900) (lf 10000416900)) (node (lf 1564735) (lf 868436) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 8560172030501967134728) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 7969885243834116915238) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 1117002666804314136) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878649893058) (lf 9371981927318366765128) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 893029) (lf 7453160227091591118868) (lf 893029) (lf 893029)) (node (lf 3457387) (lf 8781650087062056714310) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 1035913685531148316) (lf 4630814725) (lf 4630814725)) (node (lf 3288653833) (lf 123156845821996) (lf 3288653833) (lf 3288653833)) (node (lf 13758963857) (lf 1103490771363348516) (lf 13758963857) (lf 13758963857)) (node (lf 9445854497302812360920) (lf 6494019608349008805910) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302663) (lf 864793392365174842) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 1144024264971190324) (lf 16040583343) (lf 16040583343)) (node (lf 8523604047) (lf 6051252706886319079432) (lf 8523604047) (lf 8523604047)) (node (lf 3293455) (lf 7969885240535582031904) (lf 3293455) (lf 3293455))) (node (node (lf 18143619751945) (lf 918820090991050776) (lf 18143619751945) (lf 18143619751945)) (node (lf 1144019871287689374) (lf 17046683754) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 135805324288167) (lf 6124985642184786214924) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 891813893100847152) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 125351439925272) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 1144037459110920276) (lf 1646665) (lf 1646665)) (node (lf 110621361574202983892762670) (lf 8560009907512451268628) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3375481))) (node (node (node (lf 1122439) (lf 1144008871808172043) (lf 1122439) (lf 1122439)) (node (lf 837765199746654346) (lf 8265042159511796252716) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12544308436063486509076) (lf 1103509463866605616) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2089087) (lf 8191210135125922136086) (lf 2089087) (lf 2089087))) (node (node (lf 11879456905) (lf 1008911876090232843) (lf 11879456905) (lf 11879456905)) (node (lf 105564995960976) (lf 139646433312820) (lf 105564995960976) (lf 105564995960976)) (node (lf 123710025179297) (lf 6272640657369000624136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277083) (lf 855785095276511268) (lf 3277083) (lf 3277083))) (node (node (lf 12550660251) (lf 1144008871808172056) (lf 12550660251) (lf 12550660251)) (node (lf 141300197695649) (lf 8265042170506912530496) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274569) (lf 6272586616372495335436) (lf 7047274569) (lf 7047274569)) (node (lf 3457357) (lf 891817192172601406) (lf 3457357) (lf 3457357))) (node (node (lf 123708011454621) (lf 102265050841116) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564270279) (lf 1144037459111002208) (lf 14564270279) (lf 14564270279)) (node (lf 974947) (lf 8560036929110215540756) (lf 974947) (lf 974947)) (lf 3359103))) (node (node (node (lf 106507) (lf 126452897726516) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 8486529189186280128556) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120901705) (lf 5460866824533992112136) (lf 8120901705) (lf 8120901705)) (node (lf 1148553160883421374) (lf 6494019610548032061466) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013756563) (lf 123154362794068) (lf 12013756563) (lf 12013756563)) (node (lf 2031801) (lf 112163608428616) (lf 2031801) (lf 2031801)) (node (lf 15504023779) (lf 7305703361494888349704) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 828755801064947750) (lf 3457321) (lf 3457321))) (node (node (lf 86322065875085) (lf 868376) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 8265060189303468556360) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093924) (lf 7453250294686092181516) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473761) (lf 1044953873154637912) (lf 3473761) (lf 3473761))) (node (node (lf 12013838499) (lf 900805693018800156) (lf 12013838499) (lf 12013838499)) (node (lf 8560262138234951729288) (lf 134702523547656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2023603) (lf 7969876226739257507860) (lf 2023603) (lf 2023603)) (lf 94560952975371))))))
set_option maxRecDepth 524288 in
private def p29113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c42884c42d09e1441e0d6812ea15f0184857433f80c206b419f51058d163ed2851c1a100b6428a881c51b074544060248118a1ff060c0248122a1fb06c426f81e4877b01941de50fb89be43e60d884c88ef30394224472d8ef21cb23acc72f0eb143de02290068db31f3436c50f580fe03341368039012508be0318025045d43ce0758133024d43c614980d905bd43be01383a6a1db02240db90d8a1d708547dd503f80c640fa874c1fb21cf0af4827504983f6088a7dec08b1f791af602f804500e902c635e80b093df010402f904893c301147f649df93de277c19189e0a0bf417c04b433f8256004419f407b808e01ea872c2b305bd438e1a481cca1c31d1435050df8e761ce41a850dd80c60f842a083baa1b7104422450d981ce0312205c3710815435e07390d2a1ab1d1c3aac7cf0ea9434e04582ad0189434607181e4a19f0364866c063055e031211ac0630469432e00d80c4a19300bc04b50c7857e171a862c4ef08991b0636080b0a18702dc06182da8817162c20550c1818602fc11746b78d6e02c23dcc7d50f7217c285fc3df089942f61b983a0a177015c01a83d100d942e606182dea16f099416b47078ef21c1a85ac0f10263018409850b380c203c485747418f7a1d02858c1fd052104b6030812ca15f06b4095474d8e5e1d32856c0f1023d42ae0c18fe8a0bf417c05850a983fa087235cc6b90161429e02b80c9012601b4852c6a50d5d428e077812684a70c1c129507d80c641f284cc0c3213142860418252a0f7182483d509f85920d4284ec3230695426e3f187238faa1c8a84cc0b705bd425e31e8302a12b038c16f43b580ca0dcc1da5093809e047a848c7070ef21aca847c0e3211b0abc16f5065810e03641429064a1171f0c3994947928e042c0878a0a928f26c40888946a1130abc11750878c5a421632787c10faa1f4a841c71b0dff1ec437f5081816e02fc038507f80c203c4096469d8d3a1db283ec2af207d41ee30b862ca0f30f8422447c38f8a1f0a35fc6bf01611dd63ba87830fd11d9e3ea8766a0ef183c17282f2a0eb077c1b346698c3e12ec334506d85ca0bc2821c0d720851b1636287cf0d45417606a905c8df3183c172906c8b7b016c35e86f9016216f411547018f9a1c02839c1f50a6208aa37bc7bd0ded41c60dc812ea0df1bc4352c7bd0d4904be030812ea0db0bc4814830c8e431f84390506b81ca13bc0f546ad8f9e1ab2834c69f0cd1419e7d68786a0cb012c05147038f9e1c0a831c1df06d141860cb81690162025482fc6b70f9a1aaa82ec0870082028a82dc0410086064234cc74d01621a6436046bb8d7602c282cc0b107661aec3a4c7bd0e91415e0228fe680e3010c0385055811a0312829d05301611b363de86cca0a71af48008126945f16ec5175043810e060c82150458162411435050518576413e031822e8dbf1e9c36f46db8f9e1b6a3a2c7cd0e89413637681cea097034c0e680b1208a1bb2824c0d500e104a607881288d9f1b3c3d386f88df71f3c36242278116089a34bc6970df5411e3f1879b8faa1e6a12fc6fb01621a5c35f4227856e097a10fc21f0026089a822c7cd0d6d410e02480a2a083018c15d903f83f608ba03bc05f00ed1ebe2e8869b8d361eba7d7cfaf0c550ede03283b6a07b0054014821c9f97011c7e547df8cce1a7e3ef869f0fa31f44327433f81ba01c219ec33f01860cf2814d0290e41406e10282070c0d1f2625a901a8d3b1a743e4503b838a134a38bc7d50e2d40e6306845108b540de31083af08d540b632784d5205a1f4a81ac73706991df6269860d08a21df43b4845aa06707241a65031899e40be3b3902d8faa1dea815c6490cd140a63f087149ff70bcc38cc64f1ff61c62317c6090c5d409e256865c8ed31f143b450258c4619e2811c0e506d11dc63f08770a0430c6418d82eb04b9407e3e287188a0b00940138504a03b12d404d81dd031d406e0ed809b031d40662fa8fbea02f0ad412e50158c9219942e787df0fc21ea2809c4cf0f861f143be50118d021902807c60d08e6114422c500d8022009c1d041ff83fe07f418e500b86320c7404581fd056e0972804c3310631401e02f80df00e1191e3438646a00b046401282228e571f3439550038d0a1972800c7a70d9d04c60dd81309fff167c30585131ffb193c3c58ffb8f8a1f5a100c1ff0402181a7fcc06507693fde032863f0c4a0ef224ec63d093901ce02f80e507f201ca6d1ce0d1b4611947034ff58d12191a7f9c6250c893fc601381209fdf03740d681e49fdb03747f5c05f00e13fa6078811a83db02d405f81e883cf07b405b81e69fcf017c1fd80749fcb124c3234fe38b5e19727f0c6110c8d3f7e30886230c853f76271844c9fb7161c2c086250c0d3f6602f80df00e90fd602f83f500e93f5e0718fd586b60b7a7e9c2b30b9113c627884eb0cb93f4627084db0cb93f3e03283d9076f0dcc1db4fcd80be0f8c1db4fcb80be03841f780729f930f8c1da4fc787c611327e2c64f06961f4c3ea87309f8716bc7e0c5f71f7f12d432e4fbd8572097a7ddc6090c5a14343e087898faa1e227dcc64f0e221ec43ec4fb78bee3ed62d78fb3896219727d8c44301893ebe3df8fad8fc21f7a7d5c6090c36120c3174fa98b460b342eb423784060ad411b4fa78b4210527d2c2cd0b4609c2315c6090c55) (ReplayFast.packedGroup 6 0xc5a170c0d9014d0b6617080b905b147fe80f8732a3fb12d40508192a3f715cc2b58ad6a3f3450c1b451f78ac217428d1c31f234547d627b850ca3e71144238845aa3e31e043f451ef8d121972091c0f302c504760918011023947b62db8666a3d70adc1a151e98c1a1eea8f3c0db089547961bb83b88753183c3dd439f873e00541d451e38f761a6c2eb51e181b6029a8efc63f0bf614828eec76d0fad476e3b387890a1617ac22c51d988a21d9c22c51cf8b2e473a8ebc323061d47562d091aca3a7056c0c851d18f761e642c951cf8b6e16428e6c1df06c9472e25791c6a3931d0c3ad51c782b612928e2c76908b5470e30b862e86830adc1a051c18b42105a0eec1dd03ae03128dfc2cd04e946f60888176a37711d48d451b98f321eea8dbc31f069946d632785dd0c5d46ce3e882e50e420c428d8c2e5062146be0fe825ca35b02148d5c07f082d467e0428083233d46a6842862ea34f19cc18c51a5810201fc0e38174a34706fc1b251a18f8618ba8cfc4f90b2546763af86e6a337021421a86b6a333021c06b80c4a32f004410e519586e60f6c7fc5139839a44e40495193809a02928c8c04f0445463e0d8918d81ca03128c5c16d012546263098222a30f0334209803b012d4616066841300761f6a8c1c4b30325438601a83c5076643840364f499e963d3c1e78f489e970f141e48f4aa3030104052517f856617128bec0f9215d45ee0d980f902c545e62d7842ea2ef0ac416d517581be0fd602383f4a2e70694093517181e606ac0bc8162a2df058c08084a29cd7012408f4e0b87f201e22a2c0e705b5150e2a185450c0d367e6cf8135028639aa6cfcd9f027a382a16ec2b105b942e685c81e2a2db0dec1bc8606a2d713bc222516985620d4c8b15167830e459c1b0c3610cb9459e27882e10142112a88fc289223d45960209065050a029c25a818ca2c7039c16f516187ba0ee28afc4e303d5457602790f30f3d456e0369159a14a02528abc04f1fd144060789100a2ab0acc16b515385660b6a8a8c3e300e9453e06181e2a29b039c224514b86ae0ac484a5149854a1aea24ec4ef0939451e15882dea28b0cbc0625143856206f486c5141837a444289fc1b900c2444289ec12b004e3fe289dc1cf012a44e635686eea26f1b1c3575135804a047a840c6a50d8e4204036513385ca0c2a898c3f300ed44be05c80b706753f9e0708fe68fc300a411146cf8d9e08aa37cc0d70fc110ae145865c8313036c0c4842b0149045637c8114a09b1adc826512d857e1722895c4dd089944a622b8116a24f07fc10e5121a2420cea892c01b0439448e0228feaa2430afc33b511f885a029a80cc3990b56406428f511d8a360e92879c0250241432606d8429014d429e3838254a10311cc08b50738c9e1ce41a64fdf8d023f7a834c69f0cc9418606e905f80863faa802c7d71fef1e042674ff1a10204aa20ac4150ec21f5a7f2c3e507751f86226910908911f7600a8ff08fb701fc82f47d98c9241a22dec2a90b791f56065906084a7020c129440b810a102a3e9c05d20e51f3e03f90a68f9b18447fb47c5809e40123dec19921e51ec603290d88f4f01fc86446f98c9a1be23cfc04f04391e563088fe480db015c03645918c9616422c9c64b0b25163e325858e8b1b192c2c6450f8c16143a288c60b0a21052e040814a812f01fc04b4255810609520a6c0810299053e040814e876701741d9409380fe024a204c085081108ae02d822a824f01640934407810a101a04ac07f01290bd630782f485e7183c17942f78c1e0bda22fc60d08bd1176306845c88b7183422d42f18c1e0bc2316c6090c59199632486648617193418543118c9a0c42187c64d061d0c36326830c8c63182431844598c1a1162333c6490ccd19ae324866a84af020c12b45138c16144a285c60b0a151436305850c80e30184038478b8f8a1e523b9c7c50ee51b563e286d48f071f143c547538faa1f4a386c7d50e191b8e3ea86e28d231ef434846c78f7a1b1a35bc7cd0d6d1cee3e687528e731cec39c47298e761ca238fc73b0e3d1c4e39d87128dd71cec37546d78e761b5a3c0c7830f011db63c1876c8ec31e0c3b046e98f061ba23ccc7b10f3d1e5e3d887968ebf1ec43af47518f621d423c6c7b10f191a563f086948e871f843cc472f8e5e1d0a3bbc7a70eed1bce3d386f28d1f1f3c347473f8f9e1cfa327c7dd0c9d1f5e3ed864e8fa71f4c32747bb8fb2193a3dbc7d70c9d17c63dd85f08d2b1edc2f8400b8d2a002a349c69300151a46348800a8d1f1a3c005511b860e06841518326a233013c08c508980c64222836c60f20d919a63248668a02f022c80b50118c224042323c6110c8d3fce3088ff29feb18447fa4fc980ca3f227e3c0e11f8d3f760728fdc8157021c05540a7810e029a290c6130a41103e046840e8467018c119423180c608c2131c08b04c50976045825c84c3022c130463f8c2218fa03cc05f00f1029604380a48147021c05140a9810e02a2095c0610255147e309851e8a4f184c29345238c26148a292c6130a4901d602f80748c83184432046458c221912321c6110c85058e0448162877301941dc43bb80ca0eea88bc3771ff144560228fd8a0af038482b423780c608da889c6830cb9444615f80c4a21f05140e7412980c204a2886c4290891442e38d87118f62)) (q (ReplayFast.packedGroup 6 0x15f41119027047e08ec76c52ef89a2018c006801b196e4ba4793824304763e8477b822325db15f496052eba2c63d5a974c80525cf11f44514cb780ca018402f8d2d196e119469252e389a24b8c972c06100ca3df47ba84651ca94b8e05f92e30d021322971c0bf0c864b8631184c8a5bf343c09d8caea5b73e7c96d8c9900c2017c96ec133195d4b6e0308f9f00be33127cfcf9f027204fc6cd4f9f9b6a04d470d4f9d8032003408f44d189a24b02796c1391d653cae6888e55026a37da268c0bf09a213241fb8f2b25b622a2795c0c100ca018c29485c91e433e747958f210a563cb27ced2dd1f3a14b47cf52dd8a5e14c47d14f859eea14c47c252db81820194031862525b3171c2a852d3918640aa6d8c5b90cc9230e7fb87e88fd70d2c39c87ea90f708e46814877801a006c2d585af0449219e0e4889490934b241d244d1a5824b4c31e846f07d6134241bccc10482330a413c0c1016a0b7a3fec24304963a52268c6810c2202fc05a8019001a047c17c90270ffa1344198836703ca02d4257815b0cba484c0c847fd91461a040df87fd10130cc41b347fd8ffa133c3bd871710c241b444747fd8032003408f820f1012209c3fe8800904f218408788769013083c031805f10ce08ec11e8ca489af209c41b44d185f20064006811f10922024268887111fe21dc836871d0f02135a43bc20f0422085442992cb120521263408611017e02d402f800d003636c41ad81e5095e197422590190b5e088c461887b10ee2122461cdc51ba2092c64948778422085442b48679bbe37041238dd289a320242688877021e205a268c4d10ef61c5c430810f20da083c3fec211042a1ff4965881c9013230c433810f10114b5e257865c9b63018c02f8dbf1b62090c64852d59bd6325c1218dd2a5a7188c80883f709294b4640f83af101d4b3e031805f19c63c041228ec6a59b08fc11d8ed2a59716b429352c980ca018c963c4ff0a9d4b1611f8f3ea587003400d8222a58302d422650278d12184406080b505b648c42d79026a57f043c8f952bda04a188c1a99010a2633fac009904e841b1804302820ca123010495a4eab808e44c2358ceab047e3a7a0a5c29f019a1aea001d01b209d000618382690006052c00080072121000e37086df0e0e1ac412980030125424614c9090a5770dfc30352b9854208aa95bc051074d048e0bf8122a56b035403a52b3809e1492958c37f081d4abe3a18714940f4abc9588943021e281a958c10b022226b2957c96713ae043456348378fee20440888800904f4abc413810f106d4abe086810b10e121ee109821110f5372e6e58dcd08ca364a956c0630462008406252ab8f821e2428552a98c4e19da953c6190c554a96345865ca5470ef41ff52a1808601da94fc5ed05e94a7627c850a8bc317842f1925ca53706bc90a5299a08e19922f5c59f042a0bd438d871d0f1a1db428685eb08b54a5e32d818f031a0124053527d89fe49f294ac5b509f61632949c5af01420a42948c395073600aa877c01121dd4a3e02680aaa51b0d8c16185d08e33183c38c528b99c63c2c1e28f0ca5133bfc787858b1e2d1eb63c187aca50f1894942c6890c814a0e3db901f05e14a063a985e708b549fe086925ea4fb15e428f527b8426144a93cc0bd24ef00848275275a42e134a939c76d08b149c6043801f001e0224937c11f032136b66da8dad02d235126d5c4ab1b5549b6179926b8e3e1f2c3175269810e022c148828d0b5a493a933c78d0e3521d6043808910e9499608281908e331c648364db389f214326d5c08d011213042534d6d811636ac6b6816902d636ca6b6cdab010e022c6a081671ad9498e304908524c315cc31648758966077c0c7480790ea201a449c56b0a1921d6043801f001e022408f84af0321201e4018893100e219445082e5102b0bcc38e876d24bd200e93088751006044440a4875821a042c43a52618ff620ac087883aa4bf114423b845aa4bb116c92dc2f324b31c7c3b75257810e007c0078089023e062a92ac00f00420872929c7bb0d36173a739d18905251ebe3d787ba9b57021c04580891abe39cc0b68daaa4a302f405982dea49f003c0108222a49b46e42c7524b8f76492634d85d2a48f19343a9420b8c9a082a922c5a10fad490e14382daa4230dc4908524185ca3fea852c02f00da42943d3523f817a02cc16d523d8d361eea8e2d1c50f6d48ee8ee84589ae705ac6b9430b809a029a105c59d04a21f44390830a841308241058606a4731944175860704160c7291bc1fb046148d62649233816e112a918c0e7089545861b99160a45f021421986b6a45b092c78a522b81b209f40534315836a0c540b152298c3a199a913c0e3244b06bc062522381c639c60d880c49c830ab416d4e118b3e47d2288c4f90a21378e1668fc49b4f1a6c3e34d9f89ee13ec5984d979b3e365c09a81431ce2162c7204d979bc604f46cb858b1b4d378e6f1858b1c2148866a7813d1a6d487e17c8642a12309a40499091214148762a38230a437162c2045219833e03bc0a552178f021f5a894c03d2251485604582b701891b161e7845700da1b1408b5213885a112a908c68f0d45483e029851b044548360f9826b2141482e3418676a4130a640f9826704a9481e21c852b076548160d980f90255480e0da8315056e0cea900c31f049e) (ReplayFast.packedGroup 6 0xefc030805f17ea32c41e18cb909ce13b431e880e834f01940318877034e3e746ec480f9c0e19720d3c877101e01940d38ddd09ce13b46138c650cb9309e27380c100ca3e746c58c27267e328a6c5d163194708fc6f341a79e32328c01a8877101e07e41df80c1016a01940308055003639449358e37034e11247b88eaf082216bc2168433019e09746c58f3305421f6c13482db1e7d3c6665183d110ee3c6406080b500ca08fc11d8f5324863bd278cc80f077e18f4703c0b51c0d398613680969c6f13bc9604ca3877e02d42268065266a21dc0318f190486328a716c4ff0a3d328e99a887700ca0184730880f09de3aec09c8f6908de3e4c1ea863d0ea2208c3e3863090ef07e41df880f266a0f146518469016a018c0308c2d1c6e113425884ed0cba08ec43b8e2ca66b0efc00e800d0742203c99a8ddca68b08fc6a15343847e09146e053418476371299ac4b1077e4cd299fc35d0cb94cf631e933b877e126299cc353104d14ce2dc8532a66b4c647c48ceea6631c7c17b4cef89da19725f9cbf31a160f3c7b44bf387920f04684480f97e60efc00e8019001a203c25884b3074233bc09093309bfb186c3174cef80320034090806500be33bc64f83cf1bf933be1e483c11939203e5f983bf016a111c2128cef101e4cc6032805f194238141e28dfe99df2fcc1df80b519de111a5f9cbf303f20184998933507924ce497981f908d24cd299cc06300c24cde2348e3aa66b07e4032806300c24cd478f84631c714cd65f9933100ca018499a823f1c894cd60fc8bf300ca4cd42318f4e9e6f09a479b5335847e4cc2999c23f1e814cc60fc806500c2017c9988d2308d232d2998d33103f134661e383cd1a314cc6032806100be11846cec463196530962348c8e97e70efc06080b500ca017c7ce8c25193e2fcc65083c1193a458c7c492a5089930967ce83bf018236741e283c9184a37fc96091631f124a926cec1f900ca01846ce84631c0931e663c8f9107a63e4a63cc3cf07a23e6a639cc79079e31ca7cbc3c507960f247cb5329a656030405a932908913d2e11f8f4aa65f391c11f8e3aa65b169c10b82f724ce144a651c3bf19454cae98c8c74a6533f8c16d5327847e3c6246cc2cd11b14c96161823f10e14c8e11d8ed6a643007400684b107414c7e69383c11a3d4c7611c8cfea637188c31f5319803a003430983a4a5c3030405a82daa4d702d420e844883f33e740fc511da4d641da7c4c01d001a0e942d583a09e9b3e248b48f4c9c0f11242d5858683f3017c03281f9193e381c0308d9d1bba1374702813d1c0311cc4084ddd877e4b020fcc3bf016a07e41e583c91bba383c8958e129bbb0efc96083bf03f20f141e48ddd09ba37fc031911d25c137760318ddd1c02447411d8dce994702d422441f980be328c1df81f909a2203c24d8ca083f3017c0308c8f08ca137465041f783f207dc34a531789f21664286531589fe1482677c019001a12d4090487b90f633ba989c5870b0a13fc2925311818202d42c385ad05b51f5604087d4a61f1d5437a45518e2e0bda2a6c5510bf61532986c0bf016a07aa612c01d001a184c1d28c24a6174c2c1e983c91eed4c2e7b983cb1efd393e72781391d59447600e800d22394b3e96692ce9cef146c961411782da045a6b2cd651cee05ac6b84d6582da059c6b2530980ca018470f81351b714c1e1b88406a60b1f04981c71705e14c0610a906ca26f02fc05a81eb25b5045e04a9137022d40463119010a5ff00d403683910e7e1a8a93dc5a724f540de2289036a5fb0ebc6f852db80c2017c96d52f18b3e49d2977c5ad20054bb62ba8d26a5c716b432e52e19bb608ec6e650e185a23402764c45108b1389616883509207119471248dd86da4382438c06500c6017c67388019d92091478144d189a24bbc970880125d21a0431f92e325e2237497092e90d0218fc976800d0036088c06080b500c60b7c46c887112060b4410a8ec491bb4b8497486810c7e4bc406080b505be4bf4168847111b94bf6032806300c23c0c2328e3291ab0b4446a52f1a5e211e445152f1a5fa003400d8223018202d4032806105be4bc411d823f1dae119471452fd8afa2262978c0b501820b7c02f800d0036088c9788cd325f70b4444a52f190c2085445352e3a5de4b8426892e90d0218fc40080c1016a017c006801b258215f416f822325e24b8c97cc2390476340297bce111fef499c17847b39fee1eca978c00d0036088c765c0b501820b7c031805f103b33ac40e8ecaa5c7017c66c823f25c54ba605f84c8a5c70304006801b22c64bb41118ed8a04f324c09b8ca89d3b08fc0a18dc4902f32b409b8c9690034bbc97092e309a2018c030805f001a006c344863f102e409c6758e3b25da088c4008ecb02723a741ad881d848a3c12400c80100c6003400d8223103a085476552e780c6018402f92e71956050c6ca52e780c6017c09e8137192923be031806100be23ba813c06500c60184006801b101e15f411192e71002207410a8e2508ca3b22477cccf027a389240bd2e9204d203e407847d090223ba407c81708f2203a970c0bf25c1409e34492ef09a202fc05a805f001a006c97884c90c46409c31f8d0104723364111857d08994bd609c8804a5e34bbc26892f0a5e708fc72352f1a5821a2405f92f125c218fa978c00d0036))) (q (q (ReplayFast.packedGroup 6 0x18b20fcc47508f623fa034c06100d2018c11481f909b60f2471d83bf078a398c24e92f289b7018402f83bf00c632d465583c1078e32c465c849d195a39dc24dc23919510eb625a819280d301a46ee41a782da1c12034c22903f2069c1df8069078a0eb401884e709ba13b427784cb00c202d432e8ca31f1238747328d5d019e04fc0ce90db1a490eb60309319185901a6030805f045201a40fc8bf510a60efc7c4880e864f08e46554229864e0efc71b81f9064e0efc24d81a710fe04d40fc83cb078a212419380eb00d20efc0608063099613b426e84e709b6033c3578f1d047e08a41d646af88d207e226dc0631d323af435784da90ff212419381a700d207e443f813326760efc02f863d1c6e33e41e18cc690ff0c9c0fc83bf10fe126e645849a90ff2124193806903f2017c43f88230c7a13742348d1d078634ca43fc327077e18a424c4849864e01a499e83bf064e01a40fc81a718e6212409a801d001a0e9443f92c90c6e126243fc06300be33e443f852f1c6e330243fc907021e21fa67cc05f1c6e3332677c7670ef61362645c46909a131ce0d3813310930c9c03481f9077e00740068c730c6e21249684c73877e12641934c4d806e3492617c59f0a25309e90b84d891b31134429c4e719dd1fb60b686cd819644e2357c0c1016a18f48b19311089a161c27386132549136e11f8ea4875b066407583ad0d9a1bc40e781d102da0d1c8b18d848453132c0cc80cf018202d40068229075a1b3437881cf03a208ec0b2834701460b7c62a842b1da90eb623491731e990c9e6ee832703f211a41d684db09c20f141e483bf00c61abc0fc8ddd064e11a41d683bf07920f149958f891fa11e9e0b681671ad10eb61df81f907920f149958f951f124c8495283ac8d5f3c6c9948f4a875b07e41e480c100c63c9c11f92ea864f0c9c23281f8864f07e41d6832700be069c3578ccb00d207e43f6819900be018c67580eb077e030405a80550f7a1b2c3d390530196034c6458d010452346c1b6803d1bce33e413e82da8f4f018c02f8ceb05360a9c68093391a2d1abe0fc83bf016a1abc22646b38f021cda357c05f0d5d0c9e02f81f9034e0efc05f80b50266332c19381eb0d5f138c347c4691a590c9e35792c080d3069c02f8069064e1a3c09a81371a1d1a3e19381f900c2017c65783c91ca50c9e03481a7020a0c9c96d4069877e02d4226805f00c201a465781f908ca343c23484dd1a2108a605a910c80d301a40fc83c507920efc06080b500c608a47b58c631e1608ec11f8ee11e7a0b6c8b18287089a139c9524229877e08a424e8e77259d12767c49319018202d48b18449089a10949524229877e07e41e580b504523dec1c1c419089108a60fc83cb034e018c78a823f1e8a08ec77480611cae03ac032930b00620efc02a808508620dc411486cb1c6e1ef475a422980c2395c0318f15018202d402a868f1bce08a479a905304f606640d282d71d6a0d5c7b241f990a607e2193c3bf1c6d07e6030806503f2394419383bf1ee64b0427184631ee907e619381f900ca0e0c24e88530d663d3c1e98f5300ca018c781823b1cee3b5a359c853093a0c9c0fc806500c61e9c35983d310e308fc791485788320e823d3c3830f4d214e1df8e37064d1e9e73b88708e0b09b4049449d864e07e403283bf093a38dc63c449d83f2069c193838300ca0efc06080b5003638dc7a48ddd093a309c22485ab0b5e0974357870510ae214c1c484731f211c1603288d908e63cdc6c746af83be135a24ecddd09d6019424e92a50d5d12761df849d18e51ace03280630e091abe1c1806500c61abc7a486b30e0b08fc78f46b380ca018c1e793268d5f13bc986438386b6209a193c1f9034e01940318c2f1d5e3a6c6268ea7064e4b8414286b2864f01940318e9b006235c4064832707061abc04982651e661ace11d8e8c870701940308e1f01d6041498486cd22e645a475c432780ca35c40308e1f01d6018c74d8105261200c406080bf016a00640b28d6502c60c143598eb9034a0a9c8b986d104761cb47468327068e0b5c132827b07063a82359c019017e058c18280c1016a01941a983151d4242dc1c1c06300ca3a6c0fa82a1019201fc1df8055003a003485087050e0e1a44359823b0f4e090c746841107063b048818eba989b07e4617806300ca08fc74d4c2f989a06640308065033a39a461781f9034e04fc08283bf1bba3f4426d8e07184e064c3fb4c4d877e02d4626844c90e34c940328870989b07e40d38f190de23dc4700813f019e00c403283bf00c601847c98e39189a03ac8408ca31e3d3e4e700813f020a0efc05a823f04763e4c65187f70892030405a806523fa10a416d8f489947139c6514f9380ca003400d9189187d3dc60fc81a7027e04148c18e070fed21c699188709e6700348924f19899607e40d3813f019e073c703c1a71c03059426b4dd982da37626f3c08303ea1a3a6ecc0cb0129362e36386dc9a4b05b489d41f983f2019402f92ec83f3069c02f806500c232cc6ee81f9199204cc6928e011a45045e01b80cb022d34962aa805f00ca342c23783d70ea21f1c318863d116907e602f806500c232cc27184ef1a4a118c69141a7834e019402f81f91f3a327a651c4ed0cba309e05a8c25885a11220fcc1f9034e018402f8f9d184921de6d385ce901f) (ReplayFast.packedGroup 6 0x4432716c5771c5944c68ee845ca24b1e6c3d585cea23f18f46624db18c3a36c2888c4f90e1514d647c85d1047214d2887cb7b143e3e4c5e7510d8c4a1522881c5b9179143ae80f82f692970444087894a92770444087893aa16f15b4875508b86a2422c3165085802a088a840c5f30cb940a616a82949cff1a1473f50258c2247ba80bc0c303d53ffe8d8902920d93ebe2da8bca9f2f04448f94f958aa6152c2bd8ff89f2711c408881c719de47ca7c8c0c100553e268e785b70f321f9c3334f7b873a086c2924ded9bda37ec3318df69ee317b41794ed58c923b527a7d01f05e53d36304860d15953d2e2dc92289e6f06ac06243118bda0c42791c2150ad63ffa78ec7530f8241ea4a0c10f0222250247fc52f11fd3c662ee87529dc3192430b92629dab473c2cb91b89d730b448f14ea7855a0b7a4c6c1c513193a9692c82f69d43182c7324e99838e05ca746c203056a098a73fc67d0cf6189c6964e798c4619ea50bc597142d07a60d581e89ccb192c2cc8e649cef116c739c5ef05e539a632691b2942f167c50b4e6589f24742731c6490c2e46a25f3c59f17cd39868428630955319343258aa89c7319243258ade9c6f121c244896a9c3f155c97b4001853a00022acc0d922c908a62ac8228834f034c0d34c4d819631323fec6571ce514ce30e85328d631ff4358414b80fe052a708c0cf221d1c2e2cf870a9a2f166468b4c2d810e30b2703c0391cc1379e02d8de69c030abc8984c799f2e31e26eec1a3029d376606d92129b4f0ac49134d8f806e462a129c2a304a5102e218840a8fa70a943e947cf805e1f3a42dc4af10b530c61028232982b00dc6ec490985663f5a288c5990a2123e62ab8e1091ef0af490e48e181b6447a3dec0590f791e56343879491931a0498d418980920622455c681204909d613a886f014d21f6207802906fa471c130486f802a103a42dc15b094d208632d880f82b61dfe252860506390a0e0408083236109d605c825d0052103a139c2b9018905d6139817510b61d7c3b186eb101e183c2ca887d108209d448a84c110dd09d63bf84b7101e09d4208860f0b2a020403f84d50f7606fc1418821182a036c94b487d901e020403f817782ee0444484485b810a09d42ca91aa9043203c13a859502b62082141c08100fe020c32688cb02b630c41418c1482eb09cc43e81751156203c13a85951043021403f84170ebe216a0bac80f04ea165442088e302ea24548d6919d234905d613a865b0ca61654040808500fe208427981bf082e46740ba48ab84ea104432d815b094a224e253888388a6103a43ec273101e09d43298595235a1d7c42d887d066219f433d85ff0c4e34b418b487d8c1e1654437c7bb0c9224c242dc60f0b2a1eec32688ca90a317fc18b4821901e09d42ca890910a223dc249892d10422166386869d1f552146042807f070a105c3ae8769201d203e2ca859104e91c3e2bb863f0a96152415d9195207e148a2c8c64b0c1e021403f84f58f761d7c20b42758c1e194c2ca808500fe020c38785ad0b5623ec428864b237216448e792950b2616cc47e88ab0bda189c33c84f51f7209d227ac31f059a235c10584f48e1f1c3c30786530b2a01fc04188f90b5e2164491864b101e09d416688e12372192c0408085010616448e792950b2616cc49388ab0bda1f4431387210cf20c4419888c8901f192c7dc470f8b2a1c3c42d85af101e23ea387c595010601fc10b82770e1e407c389860f05e217a4327485b8b2a216c407d19f09f21e743c1870a8e1b043c92f470b842a224a27ac8c1066223f2139c27309ea21bc2d7870a89eb1c3443e8595010a01fc20b875b0e8613d2386c2730b5a1c2e165884a89eb467c44142739106203c3d18713101e1e6c3d5870b1112194c2ca870d11561894139888d0b6e363c2e8884b0aaa13d4320470d901e1e6c3d585950b6a47da139c80f0f3a1e0c2ca8273109616b42d7887d10de13e42b5870d0a1509ce38588890b2a01fc04184f504e64044109857710f9203e38588890b2a02140419295239e467c455888d10fa15dc2d6901109ea212a386c38b10e51c2e441870b0f3a1f0c30d92608e171654042807f0106467c2c9887d0bbe16b4930870d109513d62ca808500fe020c27a888904ea1c3c38587c30e8649842ef85928e1b1f04386827489eb09942ca807f01060be427a87a30e2609d227ac6570ca6165404080850106164494a91cf233e164c2d988ab111a21f427a85770c4a4aa495e86790a960ccc407904f2036127c73f4d8f8b2a16b443e8883233e15ac3cd87ab0ba1361615782349ae7009400882229ae307ec1194d698c06153a6b2c5d71b4e18c26aec0db015134b615c85c49a4b07d495c4d1d8d0619ea68bc38b0a2133e62cb85a10b3e2ec2651c5a314e51e9e3d38d731cf1157e2b4855f0ae22f8a645cc8b173e16d45d04c8b8b7216dc5cd4c738aea15cc5cc4b9d8aae15a42b38b9c972b2e642ae8b94985b017c06a911097eb01041fd92b493af0fe484849cd81aa4602483c1fd044123fe30b8faf0cc921fe18e8344909314e41dc480f8406405a212c51b00a608842c382810c72214c32e842508892006400823f26451c1629d82348d5f1abc4e4821513991abe108821313ad13b623b847d09062ef226dc077002a3fe224ec5a50a1508a630c84f72556)) (q (ReplayFast.packedGroup 6 0x12dc33d435183920d42560c75f0ed528a65148ac11461035e0c6819101ae029a5d6d00b0e3e0bc42f485e3235129965d6859b0b3a29925d6cbad0b5229e290fc5e905e107fe9b485ab0a3e14841cb81ff243d4da6301850325394ca618c831b26c60bac99452ab823e4aaa959c2c90695328e3b184b50b56056c21193690ce20c6418d86050c060bb404584a9194602741ce92b303214da60ad842326cf13243bec0bb0ef9108e2d5842310b54d96059844ca6c7022400b926ea6c346b418b4b93972611c423d84ed13652e4e9b0847517254ca6994921ea6c32ef423f8b84a6bf0224010929c972711cc5c953339e224ccc687533b89f616d42c7502181860ce4810532981820972990c47b09062592975d29d031a064400981db014d4aae86f8319035e0632730c6091cc12b062d48ac0a4df0c6418d808b23594996044808b063548e605980bb03d6495a90fd1ad005646d60ab929ca35b0bac176802a9e3b0c6c18c808b0bfe3c727fdc60f1ff540268048bb6a21f0cc41b250df831a064406b81eaa1170b34544500b8f9646d27c9c0db08993e46340921e9e3b1a14198902106363c6615c86789947056c3b1840d0cda19c491c8f9120412ede34283310cf52e965b2860f20092e6e1ba840e96cb165c9b04a6b96ca166c2ce8a6a96cb2a242d48bb494d315dc3224a1f8b2e29a250dc1db06cd282e3f5866693f7147c9948526939f084417847c39ff2153a3bec0c3037a40823b1c6130ebb16ac7df46318b6e16342ef86668c331c6c3c6870a8bbb12bc0c89199031913d693780c484ef183c3db87bb203e1c4417a8277011e499220bc41706ea103c20c84178802203c27a8e7f16521774534841713d604447c9875d16c9105e5348a73174a282c5b48417038e0b3486f87628bbb39fc2d5933b0bba328c2d18a8925c2273a2eec77d167a121c2ee81111e9d17762d589cf13f60b3430c85dd0bd218bc3e087c70f961c5c34d873905e20d2c107831f0a4a149c2fd85550cfe16cc2e846198b56183c3db92ab0f8618643188a1b235a2e6a3bec5ab14e6282c5b48bcd059a3c642ae908b173513d6407860f08022ca43be8a6909ea3c745458a1f176e044420b875da6361d7278eca690c1e19243eb878108e2402a5b2ca5716ca105e048841689eb29a45398bcf174a282c324809109e91df6594880f095a16ac78e8ca326be443c2d18a89204a273c0888a57038e11c43be510f9946121c2d192d1139d3c7625685ab1652203c78e92eb17de409488752eb9652203c78e92eb0c1e19243e88fad0f6e1da42d593211c5a47cc088935d14354c8650e811126414bae2d5860f179e2f343248e2d0fa22f247d6935c9e3b183c78e8bcf25c2287a407c4af101e4bac2d58422a6c3168c544535f8b462a2a9aec4bb1b613c762d58f1d1cc615745cd8487211746b45e44f19838e183c1a8908b1e321cc281dc4bb20754d5e2b3861726ad2e6e2aa85710aba147c27f8b9a94d316842d18a68a67738b499d530d8d024c3299dc6810c4639e433b83370b8939fe73f868526754d6e2d1859f15014d6630d92aa9e9f3d3c2ee85e924d94d5e83d93559f761f042f69302a4cf178c7fb51f5a4ce47d2982d01f253d4a7618e8319056e09727a7c6091e9d422e0e3908a9e9f4aac3db85e31e9d40d63749034a08f4c14823934ea4e74a74939878e9ffb3ff494e5353821e116a9a8d04f0a9d4d3e2dd861d0cc94d361098fbaa697407c2f182f0a693043c8d55347802a3faa7b8cf710b194cf610b92a692db04344b64e018be617d42a4487d81be3802410c65b10fa208299dc33110a14ce60099088a66b12ec332533182be0ce425285fd0cf54cae93382f6a57b1e04805c4bb099d108e25692bd02b6203c25286010c0a402c18c8525056e108c1ce825d031e49bc00d929aa653180c80553278e72427a399c60d165211442ce91c48dab1ccc36a8146a64b125431f523b8c1a48ea98cc60d26321f5a991c10f12794bde0ad92f6a4df026c93753218c1a2fbc5ee86490f6e4c6e3b491f2a6331db438646d78ede1b5c0a35311837e0d42517ca2f14694c3631186768157012c055451188ae1442407c4af101d4aee1be92baa6174cc43275309842e0bda533c59914cd4c1627d85bb0b1928a62ce859b14514bae975886f04ea056c93752f7894a17dc32e52f38e3e0bd25d8cbb10b4e16945344bb1950216a45d84a678b3a166c53352ed8bfa1292975c027081d4b8624392d1822246aa967c06911314b2602580a4a35717848d552c185860a42957d2af0b254af622a816109494ae610a91f4a01317fc80452b58e3a1c7c3b6864f0bce1172739c1111ce61172955c60f23511df625d877ca4eb12ec93a52a986ee103a428c8510cf54a9e32584f90b324a5e7fe850ca52b071c0e189b6a4d70714613498d931a27da8d0c617234149863408e7891eb01a447a525d855a098a359c6b306a1490e0a491b0a277167c89d5241804e48a600a811ea44f15d42e7521d887e031290bc6110d0e1972909c30318791ea63a187a8a3ef054c0c751ef8d064aa28e8c6850ced471e326860f248146e63b6878ea367157495351ad873249f28d5c62f1cef1f0438b87671ced467e2f7845aa31711bc92e518181ca11328b2d3050c6139fe1988e7e9e3b192478e513b8ace398289cc57709fe) (ReplayFast.packedGroup 6 0x2ca6594864b0b32182c9b64ab18c1617745ee8a7b15a615ac99e4a7397762ef45368ac514e63eea27ac1ff1f222ac48b28d17090e182c0ad84af1ffa3d3c8d5900b09ea041439c8605031a064425481bf013a103471c834c9ffb121c8d48a9e9a2f177459e85dd1542182c32587b70f06345c10b8a469a2f17748b28d171ffa2c5a558c1ff1f2245949258487156228e43058567267a2be2558cab12353186c32591a8a497177457d4a738b4e16645394fbb842e13e42b3861b1f7548e6305913a9ffb056c25784f50c0a472c26382ed1ffa03941ce51658bba2c843058a9726fa13d4171847b0ace44ec8b2864b042e29ca27ac15b09e946a630591a8a36b286c0624b7f87160e245bf46198c320bc2865c02523690cbe3e4935f06324a74197832d219548a62db8a9e96c705240c645eb8ad617aa518c7c905b517765b18a311b66181422a815b253a006c0098319065a0cbc08f85dc946b085451a51eb8912043c3db8ffb0ed2467a89ac2d10ad61742845c1351c8d09de10b8276a0d702e42265021816e11327fec1eb0739163e27c858e9fef16dc2c74f918b2e4d6a735c64b1ff938e618f932896c728c45b18db382b64d9c8e54a318e6628c25d8c21716d33fdc6d94735859a3ea439a834a869f1cd41a74a5781ba064a518c15b146113d625a935f253a0c7418c80130036009415b833909e928c651884b52472299c52b82ed204212d4835839c94af295c94e4a318e6628c256ec21725052ad606e807894cf188c7c84a3182b612bc5b180d7239612a494e84c705da103c91490de9453182c99e4a2794ce2ec24ccd16d0779220630592a6901f46e4289477f871649ca06bc013004a035a31dc2cb0ba91216087925a873b0634735818e83ff07fc1ce8a96884711e423e899683ff0e740ff8a9884eb11cc23b899883ff18340ad839d04ea2b744408a310b4612143b1842303fe1a0434484b71c722da2242c39d04ea28c42578add0b4618340ad8613101e1dfc3408ab10cba0b342389281211509d60ad839d0c962b7413a876308461a0434484b709a207fc2aa863b0aee18e42be85c3144e0b642428ab50b6e3e0213ac39d08e209d2407c80f02b64d9a13aca290c96183413a51278afa2322845c4af02b6208425347358d361cd2245c48b157540562aa85b311924c3423793728e1f13fc3874f1d8b6612dc9864d658ae60b446b24ca381fa04b25e4c2cd1791316e072844a97932dec7e285b3063e22aa527c2d1149d2e9609984d297434c9c3274adf8596174255fc61d20291ebe16687ae956b170c56f8a35157e2ad456d8485059a16d47ac4a278c1a289c556859d247a3ea25bdc2cd24952de695e87d696e3121425d9031201d105e24a8fe0873b105c1ce86890ec6056c2578b71253a4bac5b9c01322692dc6257815b0c0a0bb4254840f002a035e08f80d696c7056c2578b72873b2b741ce86810ec62474532c2f920211df60268190873b2b741ce84af02b6203c9b484b70efa13440ff8a8b0c0a0bb4254840f002a0dd45b880d694c30e1491d439d95ba2d8c50f839d0c9615dc2be85550c1e1d4c3d58b7914ca3ea45304b798c96183c50f87530f5616dc2e74b6395ba15f42d5936502b6108c9b4877d25d22d8c8938525072e46b45454b63896a02747ee818e95170c748f5831894c712ec2684a6194c629845434a6596c62ddc530c5b5244d0e7656e857d073a111252bc013004a4aaa1cecadd05b215dc2be839d0c1e1d8c31c863b14ca108c25b8a8b16d2168c52b8a61090a0b447a04a8b8c922dec5458ba1059a121462d4b698aee15543a987ab0fc62da46d88b3696d32a2c7d48b7a94cb170c16c8b6914e62f3c5e482cd0b723d1a399c15b0efd0e7656e839d14ca23242378b290c961cca1cdc39b0a451cce58c8a3f0e66043c4bc4815821e20525b9c60508aa4a7400992aa96e3424c2914a658d021d8c48ec57d08890e765968add02b60e74344876316521924532860f123927ee2fe84a8873b2cb41ce8a6502b6183c3248b29123b1d4c3e887e30e86203c25b85b70cca19ac2ef831f26e9244e16485d0873b056c3078add073a192c2cb87530f56244c5b9891d14fa07fc16685550aee17442da8bda92272b74307815b073a192c2cb87530fc6108c25b84d1269e07fc2bb8b26873b29e44898bdf16e20b340ff86490b4615542bb875317b21eac2dc85d083ff16ac4fd8399073a4d940ff4a5185960b445284add9946287c20b8f4d16f22b2c5698add0c9638dc13a4b799946105c7a68a1f16f22a5c2438a9f0c9609d25bccca3082e2b443258ac51e9a287c9b6441782b6105c3bf880f096e4dec5958b21270211c45d2477f86623c7220bc60f19464dec535937f1642105c3bf8b78882f328c9bd8a6b26fe183c59084170eff192c23882758ea61dec0ad84af184e133c0df84b7031e1dfc13a84a6882f328c0ad937b14d64dfc257860f1642422c2388417250312dc267928126221e1220bc417094d4e06324864b17dd4a06267877b0ece4a029bfcb2b26f7328c9bd937d88f6287c7a7537b9946287c58c84751e9d4c460828739262206329bcc385201d3d3e0ad84af1e9e041406b8013253a181443784a8901f056c257880f094d4dde25b885aa6eb0c6c127858ea6e712dc26753718ca6149a9b7c4ff0a454db630d91baa6d7)))) (q (q (q (ReplayFast.packedGroup 6 0xf5c2eb82c30aba4cc41b3455d967a2c242b887510f8e1a6c2408af91f52291417e85af0cba126463343d786022c54258868326b10ce68068e6286030ce41eb83010bba15cc59e43398b4225fc2d98aed0bba2cf42418339166e157443b91b28673189c2e0833895db16cc2d08b09163e4de43b5869b244d0ce62d088b3115e17747d88b3d098a186c68e833915da19345948b1e8ea3186c241862a8bbb1a0c31185dd092618fc2aa83010b8a0afc2608d1c87af2c2418083d70ae22cf2180c30107af130498643018d060c042608676860313042d08b3d0c3625fc241862b0f8e1a6c2eb82c304521a0c18083691aca2be2180c6830cfa22cc45783d708864cc418043d78c4e2cdc59e861b12fe120c31587c70ea22c241d7806b07ad4d7e31385c10cf14d6e8bf867ca6b316542cf865d0c262cc29abc11120ed4d3e02883a084531a0c45988af0452130433b8d1d269b06bc15f918ca697078499842298c462cf49a58af90c4e2cdc30a85f3095606fc341855d0c5a1f2c39c909f148a19742ca85ad0b5e2cc458a822907162c7a9a5d34b0982188c59e897f0906189c59b85f309561a0c33e91b30f821974696934ca4db042c936534d8c462cf430485ff0b2a0c5c9238aeca697078445988af26614cf61599222a6630cd419980c4a653071c26953278b2e16845da53119bea343c09a8e52a05302648145309808e01da97bc0b90b8d4bae043808d085d46a6044808d0951346e63c8d1b235234ba974c5fd0bfe040a96ec0bb017a0d0c9b140d581aa029a000c0cd00014b3609f813319594af636d86a2a557077c8c152a7864625ba77bceed1dee3be21a0c341035e06d40c7529d8a06086429050178172405a941c193031e4a060799092a4f73c2411d8d069747123c5d1427184a209c27cfcf9f198a4b7464c4f5585ca3d525acc64d0c962d62939c6631dbd499e1279132a32f0224045831c9edf3d747b686631edd3cc604692669b0f06f418c4d819b023cc46c3826b1db136068cb826704da36028cbcd7704d23b4251bc323146d3d56191830c9def198c77b4b8d82b22e32792c025232d34ae7928d2b047e3d52933c3750055368692d8dbd194204e46d0525ba49632d409f8e20a49704cc09a8ccaa3770adc13151ab8b1609527a6c60f1e9905460a8818d035a040a8d4c3c31a4545962579164a3433d847be86631f01459622a8159081e12a28a2c155094938e671c8afaa19716a413c4fff84223ffa732ce6519aa4b3476350c9842241b285bcb6b06462d3207ec0fd0c0d3ff602690c89ccb3ff4732509b997211a4693502b857a08c280ecf111dca08ec687500b82b212a2187c3232056426c18745bb95f216ec57b4ffd848a08e46714fbb9a263d3e7a2823f1e2939a63078e689e333d847a083491d61108e23884229ccb3c049668cfc9cc7014408f4e3986462bba6d9c4b3242d03d607a80f70c0d345e17c864097bf15dc312854e97072e0c780824319f92f7625a9178977f12bc2514bbd85ca2b9a2eac2d10ba92eb604c818e91ab01a446a4b8d88aa12922a8c5510f552e0e120824b19c52ca630491ba95bb0cb48a249a195ba11cc4d04add936a12045c649a188ee2682441d1cb1106216a558c2b30cf12a2e558847715152b5620e865c95a32c7c23b84731339257e2db895e956326cc2408b8a951711cc4cf484f80d2213a53ec15b095129e605c80b70685208634581df096620840c94a7385620d0a332c64b1cc115be1c5856e81af199406b4821896610b432e478382b60e72332c2ed0c0a07fc259815b2396138c1ce421780d633620ebc4c12395035e0eb815b253a07fc25980d683af085c0eb446d8c3e11b433247758c4a17763438493065f15ec31f41d783ae056c19741d7a19607fc259815b1516075c1ce41538672054c18c456f87122e0a288c3890ade49ea27ac3371e320c5a13bc4410189085e0ff868326be12cc0ad84c106324a74998885b25ee0cdc00d8821203a03120ffc4f5042e07fc13b85dd17ae11d45dc44f5842e07fc13b8bd50c9629dc2ce85dd17ae4d64567427783fe085c59881ff042e09dc23d84f50a22167452045118c12398c59a42179562085a27cd2670a19085e27c8add0a2229e410b85a704ee13d49ab8bde8a232b7427c84f504ee14442cc8b288a231664325860b177e29f43db901f0f06144227ccadd15a22b74516877514e6185c27c4a7395ba13d456a477595ba1774569446d8eea11b227cc4f90b3229ca56ec27715ba056c18c847b063e19a48d087e49653185c27c90b695bb09dc27a8b3f0c1229242b6933d154529ce2b6934c84ef17740ff8b3304ee1774523427789ea09dc17185dd14e6182c9c08add165109de2ee84f504ed2ca62ee8aa084ef4e045a08b3d02b60c741278319063e12bc539860b15421d4c13b8e650fc6178c200937720552ac627a86051b652a06165824c8b1f16dc2b5858e94e7169c2cc8a8889eb13d40ff8a8114ee29cc5dc8bd50b3a192c304936c950329cc27a81ff16362ac4540864b0c122ca2558ca7303fe13d458d848715612ca67c8936c95632cc4325859d26b22a6a539c4f503fe177459945118c16169c10b93090a222eb22e8c73b0d55163e2d3860b0ea61f4495387ab0e861744133858e8e6716cc33f44f58e6613d42ee8a7316522ac25ddd34b0f6d) (ReplayFast.packedGroup 6 0x2f8e2b5856117c53a7693b80c49afb08fc6be4e9b806601b2736d2df028a04e47294e219c42051409c8e469c4339b465644d19c4205142684e6d82763402710ccd9027632a2709c02f0125080610091909b1f066409c8d8e9c13384c2348e089c2f0dc421883b29c2300bc0364e0b816e1122703c1b702c536e60dd812e8cd319a49668c969acb020c0408d5e996f03847054a13808a088c10e85ad0a3d27e65098945039227e2616c0e107f611325efc4ff0aee14825eec203056a413a560c0f11fe129b681f804501723faa531c235018604ba499d0df035a063248bc043023d243e06e81ea92170ddc1de47eb9e960b443f548ff8876133a472c4ab09821292316c2bd046913e631685df09f118b69aa862c914f0af491b46d780a6089222fc6d708bd123e2478957090e2552451ca7514f612244ae448f891e1234536488f863e1eac946488b9e96419c47c4867a24a1632412c41f23cd208e2388fa715823b22408c06717063d3a3fbc5310a5a3dda3f9c1ab011246323f8c1ab02c51f2e2d782d88d270dbc01f86928f7f00c40768167019e053495e806c8f730ef401482328f170f641da474f81da065c0a64723879e104c8ad46e3899a067470846c580621b121acc3590cb91b3e1b683c108ae0e3a339c3f901c213742234669827e04e46cc462f8fe61cc227ec7670e9d134609c8e2e897341dc233d25923e507e618f936a8243048425b84d11146218440288b51f561f043b392bf113904860fb8121100a07e45db8861111e0f5c44e41f9900a228c43381f9016a02fc0f5880500ca017c00c800d09fa07e405a80bf03d612e40fb880508ce018402f8e1b194e090c181863d1c45185e930849689fb11a46648135023e36e225cc06500c6018470b84691d35119e25c846710c112e609084b9176e223a25cc8a308fa02fc05a806100be006400681eb023e3682233c8a308fa12e409080bf016a0194030805f08ce13f40f5925b0c2e23940e48e2108d23afa30bc61b223913f6030805f0d0a19ec45a83550c36496c88e446785ca01a44648899224e15ec45388a9042a387a0fcc1f910090d7e190834a83f307dc09088a3017e02d4030847d03f24b9465b8e6d02723b0c0f5835f06aa19ea0fcc4d1092d07de0fb81f90c52125a0fcc8a303f2221c531888a83f313f45ef41f79f3a02fc26488a300ca018c030862f0c9219cc304861703f2470c3df8fad097619a465b8f991e4e39b46d182a708ce23fc07581a5026a049c0fb86ce83f307e4339c8a30c5e19cc25d847109a2242a339c62f1f3a02fc26488a300ca018425d84d1196e39b46d18135104518be44588a3104a11f427e890f126513f64518bdd09a110562d084148243359448b812083db17fc2fe815b234e472a090c12103da134445a41ed83da048445a44b980ca01847b984691ca507b661688a282431e2c44a88610c521e2c451806100be006400684b9095e04840f684fd092e368227ec7f725c2204225cc8a310c219cc25b85fd094a05243e5819d0396071c45185fd096e185431787c10dc61c8c3f887170c12015425c84bb105a3a748e5888f113a381c32682e5061a41b419091b108a2042408986bb03e61ee427e86909d3b22ec31388a88f97185431787cb0e7238923f8d1a50fe1381e31787c10ece47cc44e46738f162014339865f016a02fc0f5862900c2017c26482fd11d339547968d108ce71e2c05a80bf03d618a445182fd0ce623a4264882503923aca339c78b016a02fc0f588050c2a18a431787c10e2e0bf42ff8019001a4b6c082811910c2381c83b8673111e39e60ad83189c0f018402f8e551a224bd475947f38e460c323c5c78b1c0e228c0fc8615202618ba3c5c8611146381c3c58f7a8fe31fc414191cb0fe51e2e23d84b70c2a18bc3e087670f1620144168e791d391e2e30a862f0f821c8c34284b70c4e17f425791cb094a05243c5867d063e223c186c2e506193dee5ee88a29d3b123c936490f9bfa1f043b392bf121d39e62fe82e5111e472c4168f9711393836228846a91ff14c447f4e079aca22d26c7c0cf039a41bc0364bdf91462f7c05f84c9122e242c00c800d1046047c24b810f1c19359645184d1185b188c5ee4bdf897624ca5eec4bb11752e3609a813319991a5632682e50d292d6667185311a152cde31385c6965313fc032806317bd1e2e06085c48a6b13dc2cf87e30fca1f9c3c4878b0d3614d248bc1f9121611c448b41a7806e069a57cc685221d2bb60508bdc94fb12bc53e4a458b5e3dea4f5c1bd185922ce0668e06915f0f848a648778196363a180c68106011f1e2578b8c8f6b16b494e47518c922d62212c3ed08491cd630592f08e1f016482945dd81b6459a2eac23b1d391576312870e890b0b5416980c487af1c34172848484531a0c1eb822909820c063118677057e39e2114c68306022c5421e8b0907ae22bc4598277098a15d42ae8af91cf20c7c11487b50e7225fc1a68735038629144f585af1b6508a62ae8af907ae188c1808b15087a2c24341822909ba19dc2d985750ba908a61808b15096208a42b8c683098213ca2aec3d70c4625fc1808b15087a2c2424084410d0622cc45793310cf2498426284dd018a170459b83bb00f20ebc0358d2287af25fc1808b15087a2c2422084b104521a0c45988af167a15c43a887c70d36)) (q (ReplayFast.packedGroup 6 0x21ec43c847108f62b2a43cc87b0c2221e45dc487b8c26184443d8bb908ea08545eb487b8c261844238847b15ad21e623a8ad290db18441818bfe90d321947748f150476344a432c865048608f466a48659d8e0924671485d928a282408789d8907720ec42e8c870482320a42ec243049635e241dcd891afa323241bcb831f7520c695389708d631ac441b8ccc9057252c4b689dc903732dc2e5480b847a090c66e480390063a141218cbe9007092411e8cc086134b541848ca5047e377a184c309048232522e5c87b1016172c401887b1016172c669480d8a122e1a405c87b048e092411e8ce09007090466746b383921acc269407b81be01ea3fdc0df00f11b5e1d280290dad1e9e02890ac8b130c8c7d540ef82223fea05dc7a71add005e2b9885d011a022400b80bb095a129a05dc0b30895005e00b892f121a217425b864b1236183407784712009005e00b802301760ef2184c2430496374a05dc023002e3fe400b80230aaa02ec34488b8817722b442e80bb016607ac0438089001e007c08f818b1006023440683090b12221417287fb118e24844664309901a02ec05981eb001e007c08f80870112062c401881b10ca202c17288791056071c6b683091b51202e43488c52632202a40dc0870112062c3268c1b182630740b48830901b21b440688db07ae22fa2c4c0870112003c00f811f0316200c44282f30e3a1c5c37487310ff6162440d88c707ae24023fdc7fb10760f5c4184589811a071c6b68e991b760d342c483071199221604380890316023443c882b110a24860e38d6d0b1236ea432c865017602cc0f580870112003c00f811f0316200c7fd48b987be1f32456c6250046022c04488ad063a180c93c8f94915b005c2aa83df1a4121fe13582691b89217600b802311723fe441fc775077920462d78fbe8b7f17fc301854881df165c49740bd8b46378a00bc0ef1172005c40882f8802f005c05d80b3017a3a744088555017a02cc2df4811900e005c05d80b3017a155474e800f011600840449265066221fc2ff928506a649a410e85cb8486092c1248ec48b7f0b7c40843438b564d941cc92ea81df03bc2aa89290686248404580890aaa16fc403926506620c741a985cb0bfe4a1449545bfa4a20d0e49080ef115a201c41f8343066216fa41fc087011616b414845bf801e00842aa821d1902299442e4343924a22b407780bd0176021c04580890aaa0d0c43f912d0b9617fc67b892b0b7e4a141aa9257048220fc6438cbd02d2330a492c8ad01de02f40108555209e02f405d808b01124b1c492862710fd3206043808b166f321459b8c8104ce321a59bc26904d6334a456c8b901de02f40108555115a188c59b84ff26a12cde45580bd0b8922b6077892119be22b42e5c0bd0b9600841188b371a51337e05e85c722712cde29785be925302cc00b80bb017a3a7427f854d166e153a077c92101dd24962ff8d68924302cc0078fea8f4b12ac25440ef924a464c0778ce50b7f02f42e480bd004208c40468ce901163434678852b125103be05e802104620234045865f01de339466f8ce91a1a33c421883710a560a942df89210f4a1d242b483b299cb14bc45640ef81de14bc2b5892081df007c05d80bd004208c4077812b195503be05e8021046202346748431010e320c0448cbb0116337c02e807d01de067c2348ced0cea33941518307029e1b7c05880cd22fe3382686ccdf0b1633c2668c169039d249666889250aaa189405e927925b133d605d84c899a33344679c08b01120c6c4034cd18aaa33cc808892f011a022c67a8d0d19a2162c68a4cd18cea3342679c2f90662201a492c56b124933460468089234e129a642cc8519a209b467951a7816612ac256844aa32702f4010904f19ce003c8c94d299a5214b46735193847a088c66b4d21817a23242e34cf7811633dc0468d211a52162c497913912510bbe014802705dd3ea62d5851e9e0f13fc7d442e98ada3c1a0b0c16104b64d820b0c02b02c249ba083c2e9020e0bca8adc61322b5463687b83688b4b1694565516792c225dc08889388b4b0e2c561450fa60617b428744f98b4a13e22a5d0cd0a952b5e10a8bc4959f2b5c1098a32945b2b3c1098a2c8fc3014c3f083a494ef08541088a76a2b70a1410f51258bda0bc20e9c06d20de074a88ec6130c22161a5dcc61317720854562510f890a46d286fc0db0891419e0ef84f2a0a71ab460a501381b610a48c94e6b8b3239aa804ca0d021e276a367c03d0d9d3fc60d881ab20113eae3268fc49f532f742a94fa784b60c72783c21509f13b6e2d685209d9b03740f2455d8d0215744554d87836e361a43dcecd10f6336a766cecd047e08ec76d4ecd9d9a09147834cb380ae32ca173c2e705e532ce02c805d19653e6602b80d1053202c27bdc65b031d39d698691431155358632d829081ab010406a4a4b80964782512ca4b042a28923f3c7e71cea35827a7c5ab0a4d2afe2ab85b9157d1f9e0b68d608d3f0ae413146318c96165c3f387990b1a18c42ed869e8fcf1f9c3dd85d90ccd3d2e7a58ee91e8a08e478a4f4b9e96091c11e8f009e973b4c1208ec69e5b1a14998867a9b7b3fe46d7c01500e935be6a78daf02d236f26b0cd6f02ce358273ac16b1ce92f8e2b98be29d8708441098ad69d673acc54d821114813ace10a82131445) (ReplayFast.packedGroup 6 0x16414d822f056a0aec15782bd1a82351c6a18d55010606944ec86c10eb2053e0048d3901fe352c250840b1a9903a666f8d3701fe11a46a5400981d200246aa8019003e049e02d810385664362074cd4301d2040c69f8019003e016c06280e119d103a60048d55020634fc66f8d37033e03a415f82b91a8e35041838253029d00260938d4313b20022093c12701fe352c0818d3f19be34dc0cf80e9055a0ac46a08d47060e1f4c37a86db029d049e672800981fe352c21c8cdf1a6e067c14d808100b21b043a686bf0d2e040c69f853101d21c3c115896d001207c46a183b31a7a0efc035911518fd040e08180250465040e01290511a8e040c6a9853b01fe352c6aa843919be34dc0cf808100b20a6c074872d1a8627645ee86b91a821b6c183814e8207337c07f81490aaa040c15e822e82074ba42df85490c02040a07fc0271ff2337c07f90010d4e0f8c63f86d11a8627641ef83e107b248846a990bb1a9104061f08d5281ff337c69b802700b630440ca8d47024e06640cf8d3b1a7203fc08083bd0a8603946aa83e11826354a093ccdf1a6e03a4093419599be34dc07481a5024f049c0ca8c7f07be48820caca2b07ce065469d46d199be34dc07480271a1a0acc15782b1055a355469f8d471a823fe41ef83e11aa614b4692869707c61b4463f922122e5343600f805b0f611cb6157822e84a71b84396870703ea094c164911a990b08fc6424cf7a2d23512674c23f18fd339600c801f00b6031c0624cdf80b604ba14dc297004a413c14d4ccf847634f214dcd3f0032016c14d4cbd87c23fe24e7c9cf1a8d2f5e35087450d460efc8b483e107da0fdc6a38d4b1a92353c153836d197a35040fa8de701d22f5c1598d55087214c41d94bd7997a35048b48d470d4e1bcc350870100b6458c2a28fd7068e099469d90a104a605140cd83051a722f5c0e64cbd855a333a4a2c3fb0ff52366067814500d9212614384f103d516f615291aa8743038403c4205847a090469e91151a85065609d8d4e80b7081469f805b18fe06546a98945032a354c102832b848234fa103c3fb016e030c16d9163089a4414705419580b631fc1fd80b700f1016e1028d3f00b6351c6a291692689016e65e8d53040a34fc0ca80b701860a9c1958d37036606ec0d68d391aa234ec04080cf040e16f46a188d900b61bb41d0405b840a34fc02d8195245e1adc6a6843b086e35546a583e106ee212246cc34722c516f610284cd847e34fa1d0c1d10996133422683f71a9d081e1028d3f197a354c6088207074235549a283f71c1602dc22691530b5e214a195ccbd1aa602dc19583a102720fdc8628d3a8657081469f80b70186304419590a31a7206dc11f8d510476350c23184691a7a15146a78d4b050e0f7c46c432b840a34fc153819501861b44800872d0d2e08ec11f8d3d1a8635142a291631fae09ec1a38d3b1a820cac067808303ea349432f85bd0a523f4c6aa4ccf84f6151265ec205048634fa104c20904c532061ef83ba93b3034c0688d3b145631fa102c0b70186413c00981fb040a3fac63f820713b23552102c0c3209e004c05b8feb18fe02dc061904f03f634f41228d4305be31fc6a282451a860d6c1a982051a75276669e8249197a354a1f8d04f1a7d081e10383a19a9e48840a281ad1a75081e10383a11a75081e06181391a6e081c6408d3e840f333c1038d53027234dc6a2863d19ca352c067819500ae06e46a382ab036634e404086bb0e92337c24c83bf07e227641d94ce587ca126266fc5290a623f946a543a1840e0e82667c43b199e35440dd9220840f030c1218d3f040e320469b4ccf887210d46a58d4d190f0f7c88b4207827234ec6a281252442081c1d0cd53016e0d761fb90c4840f02dc06185cd1faa350a102cc871aa631fc0678d47032a02dc0618057182240fc8278bdd046a351469e80130052081c1028d410a52150429f853b048a181c6a58d551a8610e45b588dd0d4a352474d83bf22c60e841ae82db1f6e113265ec0c30e09321e6438c7e991b09ec16d4c87a18209240fd8d3c9827019400b80c50562304a642cfeb18fd32068278025025928de83e8d3c945728dc5158d5313c221f669e824710fa350a60dc3e31b5e3f32609c5cd1a8528de69f8a2b1aa628dc6aa8c13128b25146a14c139456272251bcd3f182628dc6a14c138566037450482de81fb03ec07e4bd782ca058a5dcc19b053a1ada5b5c08305461aea14dc29b0542350c86b8d4095ef19d426e84c895d30ddc7e44ad79a7a091c6a14a3793c208e469e4a2b81ba0fec03c4a0986b635124ecc36d1a91273e0cd81a5034234ec69b917d1a71272e99c8074939317346a9496d848208e411f8d531a7a415c63f494b848a34f24a2c23d21ee34f249bc2851ff90f761ee8848925f4acc8ff89ce8fcf1f9c6d6492b95ea0c8c574492995ee0c8c5754925947228dc52448319062260a490ceb1198a04f470d491b9c722d02486c13d028605146c84267921a09ac1338d5a921b355c1348e2891472dac4fe81111565123e24788a2920320ac4da48f791ee24044e5810f13912406085810d145523de4aa89370222253246dc4af228923367278d08918f0db490348c58c2641222a3c8f70a8e00a41de48bf892e319a45cc053074d22b606490a4910b1844909487b8c220c0c61048798c22))) (q (q (ReplayFast.packedGroup 6 0x2f5e19889bb176d2e7610a850d8c1e1eec327878d0e3e44942864b958c1e47aa5b5c10f14dd1a6602e869895af11ec6fe4ac98b6e4a62530c471045928de324931894570fdc2224a09895e063c33a81bd057e0d160ad834493eb06640e749d9828244a23dfc13f0f7d273e085810f13e917c627b86210be1272629d862c93771a141b28363267a19e24d4c163036e128a093c435024d25b60289241074925a604782671c4e09b471f494ba2da3fe24a2c01321e5248605c914e90bb2174490810d022225a2490c9af02162b22266c27b09992426313867a915f448433d487d879e1b8c83788d88d8b03b436248498866101a405c18f009206323e9c04f009606422afc049014904062af81008f97130c46d429b8be60a6a3d8c7b10f96330c11d8e948f97091411c8cc08f633a1c65f823f1d091a6646384390d311eb602280768e97183c7e247478e8e3cbc77e823b1a691d1e4058cf104923b3a24ec38b09390e6e27f857907350c1e7b28f35060e3a0a396c59f05d11c3e2d092528e0b168453046f7821a471237ac08d1ce11b0632983628a8315044dd847113651a5e98886971b36050c6574697827a04dc64c454188f611d44d544879346269424389a888131a2c8e643f18b5e11221eec59f0aae13dc2e787ad0a150cae736892084df09bc88582f0856b165c99d422f8b5a1492116c45107161162115c1bd099108162d781fe83eb0afc91241f1823a3e7a0d2c0d307b9065632a8192829f107c43791e0824f0dbc90d4101973a2e52074c0d904fa3902004c00901d2039c6a140e9824e31fc122823f01d234f40fd8d3e81d3002405c812718fe08fc1f8405b877e445a004c101029e03a415e8d550202272400490dd1a9500260938c7f001204046b8894a801303a415e8d55056a350404182bb1a8e0a5c080822d00b635343688d4906da002202dcd551a82020c1b880098a5210e44ec812718fe015c004805b048a34f49078d49078a0ecc3a4812b0d76069469b40e98202049c0748c7e8203350c02d82051aa606540fa8d3f02020f8422681f1115e1f2c6a2921705f507d61578541255904061028d53032a0f841158d5500b601948698d4103e222bc2088101065610742138d4d1a9210d42c5836f08121a5c3ab4195820208146a98c111a9608ac6aa81f5032a11240f886c1045e104421c812718fe0ab46a0832b083a109c6a68d490b160f1420490d507651b061b8836d1a9a1b446a4419587da35241b6812718fe0fb46a4803507ee353c1df843907661d3435481948d7f11240f8844d053716bc95241f58d8208146a98d4b024e31fc0fa8d4d0da235241e28d4b040a354c0fa8d4d0da235241b6822b1aaa10e4080812718fe015c1d9874919ee1afc16f8d471a760ab4067829a8da30fb41c146bf824e31fc02d8c1104760b644248d3c83eb352c102822b1aaa10e4080812718fe0dc435f80cf1a761b441d987470e060b7c16c82ad04ca35040fa85bc8da3049c63f83bf079211342778d4e8d7f0214102822b1aaa0aa46a58439024e31fc02b8cf705be0b641568265139e350435f858b03ea429a360d08d1a7d1a5e37b8d248a932f7483e82928657304499f8d4482030cac69f8529040a354c2a490e51aaa14c46a5810123ca22bc7e782d903e245e22dfc5070b0115261958d3f0a5208146a9854922a635542988d4b22c204042c091e5115e07c42d5842e82030814080419591b206522a4c32b1a7e081416985291aa6016c1158d550a62352c3d883e100460ee2195c5291b0908160938c7f0486092451b8d3e824f08140938d42840b03841028d5506ba354c00b805f00b60caa093c2051aaa0d746a9801700be049a2a1c0471fd5133602290a88657031415e832a840b0d746a982050a5214ac6a5837b81c2306a102c2051a9610e41ae8d531f9635241e1836d07661d2c34b837b1a7e03841ae8d531a4a090411e8d411a8634f4205c2ad19190dee1bd835d1aa636146b88ad686f708146a5843906ba354c7e58d4907860db41d9874900ba16cc5158d3b0012016c2a6837b025634dc83e8bdd208206646a18d411a8e27645b5437b8b660d74102837b0a990f7614f86ba86f70d7443e8d52840b0d746a9801700be00241028d430482091c69f8d3d008a07ec015837306f6284a102c35d1aa6005c02d80df219a34fc1f1820486bb0fec1d0429b9a82066c5b5422b8536038463f822b1a86354c26680b90e090a6e1158d431aa6016c0a782bd0a764ab212fc0e506b9094e1b983dc8457354c60880e7056645fc115844903e208be6a280e722c64cfc2d782da845714ec69f894518fe0efc1fb83ed1a9e352401a8d45121234ec06788d917ae333a0f8c449096211320caca091a7503fe0ce922e81d340fc4a5400981fe352c0048d3901d210dc218822b1aa1053e4b68d3e81d3065469f80e91aa203fc6a581f113b233946a182b3055a35546a085311a4a4c3c0a741f181fe352c66f8d3708ca353c0ca8d3f01d235440048d390032007c0f88199034a34ec6a38a2b18fe08bc11f92231a8508be26f80b921f60ccc0ac81e883e307c40ca8d3f01d235440048d39003225b48768d42845712846a641f183e2350c05c81951a7e004464241f1832a34fc07f8d4b19be34dc02c829b05660ab46aa8d410a62020c12f8d24832b03a46a88cdf1a6e) (ReplayFast.packedGroup 6 0x9144774055818204ec00e909500c6018402f8055195a02d624d8caa80ab030409d80bf003a051484a80b503c6060c0bc81650242201444a806300be015412e8ce11976320c47782cf058a02040cf90f50d561adc2718cec84bb030409d909500ca017c12e823905910976060813b003a425444a805f05a2334a0a2c8050182018402f92e704ba42540a28239204d09760a1813d0476364a0a2c06100be205a00ec01b003a0034111866904ba07da09dc01d0cd220140fb806100be006c09d82d7141e3d4209dc827100a018c030805f0f6238840a2813b064e134216bd19104bb15f4181401d8242209c44a806500c2017c00e825d05a232b4164c46519fd097602f801d21c2225200ec01d100a07dc00c801b04ba0b2409a88d511ea37a488c9191110e0c0a164c06300c24cba12ec01d112a0b44402813d028a050c0fb8061003623d46cc8e1923223e3c181401d900a225406080b500c2017c16b884f0592388400e8cc31c3204f4754401d9176225442782c9016a030416b80bf00be006c0f1801d0f3e060c47a825d166d23d6402806311ea04f476c823b1e0923d603180611c5223c611d8e329177225442782c9016a030416b880500d2018402f800d00360884478821319a638a409e8ed8803b02fc05a801d03c5099e59b8d81027a099a00ecf3303ee213c05a80c105ae2014030805f003a003400d8303165236cc2d580a7081e09742e288f51b2e2cda334c01b001a19a4031805f016a030416b88ba9007200c7498ccd04763a7a358c6b102da20ea334c06300be030405a82df100a07dc44a806105a23e2c1818f8f0d623e743344f8f817e02d40f5888703c53e2e031805f018202d416f92c30b9533b6032806300be33b421b8ce69ea3018402f890d194e04dc6484f3980c6017c122823919d539c63c48717224a1c2a72fce711cbd3cde05085af052922ee10e85ca910f16b46d941f7900a07dc032806100be0064006889d023e1a5c7cf913709be22ec443810f1b3637c479ac4691bed22ee030805f001a006408f869708de4d2443041f783ee4b3a454c6250c8507de0fb8fdf0f2b124c09041f7917607dc2bd80c10b9202d416f88a90b724bec7a341f7a59e1e5480881f69cbb39c472e450b89ee155c2854bad83b62eb23bec0510ef92f5e198926517ad3cbe99889ba9afb0adc6be4ecf9b7241c49304ec587323ea26a7cd4f05e617a42f791309d6f15f49b8857d0c7e3ac62fd85229d33140c0fd8520945b29dc5164e9581123cda743cc7318d53a16389827098e715ac6394d6780fe02146b346318b6e18c2365c6cb0e7e0e422a0c4ed0a813a0e23284631ea139c6738846908c63e2a738cf8d08ca3e3a736c05d087241621c9c457007a0e4a72dc4611ca1393e3038e4388aa114c0154e3f8106021479c4e399e7e11947214e27808a088a711c5a10bae40542e94e1b8d0634749a684f28be3183c10a92f30be1384e02582229c2319243268b5a9bfb19bc2644d33a13634ca139c08b04e528d61098a348fef3e1c3fb8f149bcf379c23b84751301379e4bb8483164121fe43f80089bc719e499e867a9b7712bc0c94daf80a641225f6c08305321aea5f5cbeb17d9202634288089b5b420c1264da988c2118c72d44fd842a4c042ad91f487ab11cc80784fd07a9323e2cf8964958b16843e8434d82920d324b2c56b1739122e4b2847d09162b124b2c96308f22592566c60b1cd507e63bd8731039207e4819462f9dca3d0411c8f1083f307e4269434d8c5e0d32507c90d0282240609d8c8e905720ac4808a0f02162b324b5c59f173925264a49009021a042c565494993662524088896a96fb0b445be4d919b7e2e347114ba385ca08545b4448d891a2e8a153c59f134d0a8e15382a31dfd362695884a2925724ac59a4d7d8bfe17e43028208935326a42544cd1832e3342489c5a312251efe0cb87be90fb00d443e4af7837a2bda6bcc61f266916762cb8ff684e316741384abf8b3e2afa6b7c0831f3135b60d8915e800306840004d69847e48b26b2c431260d356e073844c99e31a2c678429b89620a6a4e5c0df1395356607391548ceb19d48634d57810e433a6aac0c91c211d3e0b3874e9517008c5454d5387f24a826a8c07f1ac910960fe842496d316645b4477f8b321dfa2c7c6490b1d2dee2d18b7a9a9f183495a4d4d8c4a3e525d8c59d1761352e09b924a9517003c96e447f88fe2a2a13ac47104e933460658cd09a9309a47094d47836a485215cc2b9235d231e1e188c69a8b0aec11a4d4389ee29842ab91b90939350625d92d29a7f20440ff4d3d85a21aca69dc5b924a526ee34289ba9a73189489c92c721d24c5269bc57b250d34a62268d25816e13222e7c5a10b9d34860e4848909a5343634591f9081133de258911296c704145b146f78c1a1bda678c4b320cd33a62d187b697df184c9714173822205ca5f5c5b70b722faa5f6cbed0b6a2fba5c2ceb71cb204e468a49ab895a16ac2068397085d09e60488fb904f125a6305860d170d0f762dc83dc88ff11fc2418475132d108e2118275170a12044d543a580a20e92133c96904ce3562672c0e303d5337e177916c999f2f74660c23505760c5a646ce630a4523e699588f8990b0854995870a98ff3a5c71a813919c5306e30691c4937726ec33d4c13a03640aa608c609210d)) (q (ReplayFast.packedGroup 6 0x1b160a186c493ef034c5dc4693810a1a4a38cc64d0e3105869328160928727dc4a181c91421281623d8a048d3f15047bf454d8d3e15324d1c389070e268a6e9c1351cdd37161208f409b8327848c64da783be12cc95580f3031d3666329828e9b2f03cc08f42e1850a0b826c4c12f20e206b41b240638c4e018a556d35b06cd23d62db8be482bb009c0088aad11ea09640ae80c4925324a459d4d47821e260a669c4ab19a5343606d92c899db184c2d58cf6915f055426088ae99c304740044cd38c0213046c44cc381e63dea1cbc3971f510dce27f92c706e61f0a65dc4b32549325e2d692a4991b424c6464c838172112a61cd2312046112a613d2f70899281623a8a0497af27e40e181c713712ec60888c1a973312ac32e4221805200541104b8fa3b21f8a5bfc3811d912d8626481b709512d161478e13052116a60de80c484f316a413c40638956018a241c48308ea26b256bd06d23fe427255ec5c101892aee25d903124bd1f7e32487de8f2b12d43ca4a1b814212d40c74a018d1641d24cfc1df10ea2d14678496b8b8a19e24b4c1db03aa00340ad831a92c71a140ed81d506aa4d7c06244d189a2258c748813d1c29258e2688cbe922745dc1b2480785ca2ec23d4c68506ae2d823c8c4f719091a764038a0e89af0bfc1b442b584a216d415a87a91225122e3118b7f26190ba6878828e84eb0bbc4a5427383ba031406d9182844706d40d78e0b085a3dea02ac4d705d20154198822324c212dc4b48bd704e62c1434e848b04e91a762cf873500d21a7423788c90aaa25aa34ec0690d3a17bc8e2473582324c8a34ec0691ff509d60348abb13aa258c0e2873484e72f5c17480550446286c13a849511921554582845104e5088e1118bd717260ba402a8bd7157a286c034869d0f22267c500859f0def114437b469d8d3a2e6250dc3310d0a34fc2fc85f3062e054c33c800d01ce286a55ecbd708891e463c8869d97ae2e3c4cd8abd257e1a7456b4bd785d201545cbc4c11cfd09ce57f877f1611003600682729723003474a4b8b801a3cba5c4c00d1c9d2e1e0068e42970300345eb4b7f801a386a5b0c00d1bc52d7e006934c96bb00346a34b45801a34324ddc00d13751bd600686f4966f003482a4103801a040a0fac00d03e92ca6006910e82c300340b04add801a3cb255bc00d1ce92ab60069360954b003474e4485801a1212507c00d266127ce006934a8fe700343f9499d801a3cc24cac00d15b909de00682769313003490e493d801a46b247ac00d24dd23ce006929091df003494d48d5801a434a45dc00d242922d60068da6910700348cc41dd801a0772427c00d231d209e0069140903f00348a140c5801a0312090c00d1f6100ae006802a80ab135c4b4806900aa2d842cf881f16be213c02a881f16c20484340861105d201a469f8b5d07163c8c556481f80aa0484174882713122d842cf896900d2477440f48278c221a0425988930982220a40fd27f13e520160e38e24856f3a94386405580aa25a458280690b3e1f5c3b682b724fe25944b142b780d224f498c89d482330444086896280ab048430882e90d02015469f88050b3e25a4034811900d215ac15b896508e22aea15bc2b7104d201630882e90d0234fc4b48069171e2e042d087d70ea61e043d5881e80ab0484174861109661a04402889312d236cc2ca8aff00d21f5c3b6838b00aa25ca44ec38b132920166d98595100922660e388958b42309a449cfe301ad2186260889311c9213e3eb876d13e63e5c556456f9c123692174c2e90ade2c02416d16f094d209e5bf8e6b1721207e1688e22900b01a44cd931915791ec62d790028f2b003405091fd0fe606421a5c34b049e0b0c949479180d248e2355c00d0c4e3cb2334c5af20490ade1c5859f23b61dec3d584cf1e3a173a131c2630d3e0adc33c456f95260f5c4b944d7970e2ae424ec59f00d2259209dc13b262d0ba60348b450b3e2594552422d80d225aa111cb871716167c1748ab882430484585421d8b5e0284149412192d204840348475227504865cb8c7300d2165c5cc81211cc104ee7428790824311d45cc411992ca2ada07ec59f1cd101a63258a9f0c962e242f48815133901965c5856f1731018e00684c11b56386c030c4c12415017e24e91b9045900760718ea68037039c866401981fa04aa006c8050d56003400e8019023e018c090801b00c2017c6d0866903be135c09d406380d204643ca88988037048400d800d023208741118b2900d21ec4031805f110e3e7426b806511e6207c3ca857d0cd20c22032c11900360034111821d110e135c7ce87b100ca018c96787950afa38146ed852f1c1d1ec640286ab88ee2272334c01d00c2017c34b835b1b41126e2288c1a864f0bfc16742d79ee63c442988f80859f1a2c83142c9899e173c25b85b323a1097611f8e3c83ef08e45fd4145987208fc61d41198232048209dc06300be04ec0a28c950472325a0a2c23b048a374a08cc119105a00740ef82ff100a3e7496d411985fe22d4402816500c2017c00c800d0232218434b846f25a2227209dc06300be3704649823f1b8903066e99341192d015623b8ec8803b07dc3349097003a015205fd08b1bd1015602a805f017e336479c88271a0102fe05f823f104e23d205fcecb00ab2014060813b003a425402a88f5047e) (ReplayFast.packedGroup 6 0x1fa43b38781174a497a66bc68b195532b6107871884eb09d47fc4cab8c263eca653c11116413246307930a8517292c1458fd097db14e41dd4ad5819a2fb24a8c12d025e004405b8fea91e323c47ab490d88362b52481c2cb05a22542478ce831c921184722480191e2200448182391d4e1194655490399ae119465448019002091411f89028bab050c2ea813d1b2924066d0890d1202352c0a08ca6920324344808c9091e33b5c2328e2911e232b26d4cda91cbd3aee75d83cb198d3ef616c80e707e134be0c98fbd0321339667280c3212933ae1848d2f19d604dc0a18cad048232aa675c0bf19d609046804d2f9a5e04dc0a18cb8a00b2f746c2828c9e4727bc79180789f6716ac7d94ed79d4e3b5a801cd450c5a22aa800cdf119320f146f7490f8caa06540c881ab121d3fde7e98dec9fcb3c3421b8f129117222c5034fe3905616e442e4fd78aee19027ead20521663dea7e6c46f133e1502742ce8526193f2625b8f4e931b16b44c64de19bc20d92281c5ad0a0608642924fc5895a19a27dfc59717613ef60d58ce49f77184434088109f6311cc5d84adf8b4615842dc923d15bd3ebe25d8bc69f5718343078ab8978f133c8f88db0943328645e38ad89f3b16e45f44bc782222f1a7ccc60d0c1e2b1a282c1ad0a093e5653a811113a137868688362841310ac1044881842a22026e4d1f3205e37223ecc4bb0c3e192493a91a30fb121fe004887f04da37824a6c213042a2532282c0190a0a04aa7c7c65306d12de63248b78971f2e3c6bc4d3b8c9234ea217d117076a10ba569cad31c6e2b2a594c60b1651222e415888b10b93e2e2fc88109e77022404580871ef60a4a4d3c881153d1e4e3c987e3134d2ab605084b523fa2ab40c74e0fa0a239925b1cf3b1dbe0914683415782ae0c72594c7b7260a383a27ac4271975054e342833102a613d45944aad81e6398a355c87503be1a2c22086298d562ab2246c0292109121e314848d090d1cb60ef85708c3741dc5b1830c885710ac941459983fa098a2b3c5670e5a1664325861a8e5b1cb454f445d871611727a8c6490f6d269e6d884610a65266e4d389ad070a266a44ec9a311390ade08782b6957711f455d4f4f8b42401234cc3c30d312f5e1a38bd69a83187c6a04b6d96da103a7a4ceb31dd13ce697691d08f0712bc3c147cb90ea1f2a799cd8709913cc6009881c9e5f0bfc1b14f2d85de4aea73bc0130465304634185c50ced2d2e326864b16951a5622886948c5704442f08e770c55186e30d8c109e4f16842eb45798af24dba791c0df05293c767728d0f048a3d0278dc3f719e1375e3458b989b9311f481d4c9b9bae326c11d8dc89e0b49ec76f4ecb90d2401c7a54a7f8b3e29fa754c2cb1db13a7674e92a09d4f200498e8ce69d3f0b4474f4b4f969e11c45a64ea59b0a0d9a5e2c56b17890b863bd87ab0591012e02582e0975316845d44ea38d0a0ccc9af4baf975e11c45d34e9f859629625a9c56b16a51dfe22884710efd3a4e169812099b73a4c718813919b53a762218fea9d2b28542388a0c9d1b0cd40b14e619cc20ffa3d7c5a30f5d2f9e2cb8be685bb0b7433e4e85860217121c3c385134d01961c3806496af19343258b56844f3ef4113867891b7131c46d4dc390fe370a34fc4970d3d1536746854c9ceb11dc37b47cb8f96031268cc4270b612e3668c8b8d194922764cb889d133539ae2d1859f12b1399e4bb897d12ea25ec6a18978979f2f3c2db91029cc303842254bcf9f5e2f3a727c64920d138662db8bd0870f0e1c5e2838507122eca1c3c38707122e9a153c5a1054d383e3059296931f2f5c4c748f58b6a23d26e9c4c9094936966898eb50272395a6c8c4510efd0826104828c9a5f383c6e98d2e9a3702448654d199b2204fc09c8da498f3346c63c8d191c311ac635883089c87324c11c8c949a3f3af468f81391ccd2e166458b84971b2e3465c4aad941e2ab271dc24b04863d5c8448f2691531a244544de79e2204f471a4bf397e6379a67dccfb0a5a14bc7bc4cfb9e1a14ac78b481da11241441b346d7903a4be466c823f1db102fe36b823f017d1b5e6ed81351c750aa628d86d685430a841548cfa84d73b1c6bd826b1dfd38f679f8f3d078a33f24e0c5b7138138ce7a4823f1e360f1478f4e218172030c0f24e1b806200bc0044e1998f24c7a6f3cde71ed5218625588609c1315dc94347b38f66175a702c4bb157d379e68783c51ee50f561c283d49997333488f8cca9bc712bc5f74b6d804e058a52bc159005515c6255857091ff096409045cf8b42173c26c84cf0bae23fc14f819d209522be34188ae93ab13048f7497f8b2e1d4a42cc5ab26263d3a332c6650c52379a332c66512fe2a7c42c8b1e8ccb15cc2cb8664803b3cdc00e821c939f0fdc2c347838a021e0a4c6c29324ba0a524c5c07921224a8452b493b9276273c4c540778466004c03b49438bfa3472490c23f1d451cd611f8f3a8233046439a89d4910724844414151825a04bc07d81508e47250c94a898d16d905760648722803f007c0ae46958c1e1a5234ec3310d39224e25a88929a9303246a4450b8b3e142a6bec4af23a535b60728d6c8a03009c8b243978a020e5a6b3c0811acd0c4e1898d7c830b061408e4d398c96493268bc6871a2d219e2cb88668a6b15ac29a472380761c8a5dcc5771a71))))) (q (q (q (q (ReplayFast.packedGroup 6 0x338c04b8070834f03c47318f0b005e019c1df928b222e3fe478787dd02ca17420b4c067037e04fc6ea907f18fd052e3df8e7c818f42cc71a4097818e312407380db01ca03847808d7b1d2e338c03f802f00ae052c78b836b012e09140368ec7077e1c3c1298d69266605a4786928b0442146c21286ad1dfe39bc14c8f0f08621ae20b4c14b1e2e039c78080e119c6036c6bd836b012e35a401780c700da0efc5f6409782963c5c0708ce301ca3a5c06d8d7b01ce3c0406380b90d421a8c35286ad08761c3c0d38dd504d2025c3c58f0b07a23c5429c85c4812f0efc6718057005e01fc786928b1fca0f2c02889f715aa3c547848eff012e3b1c45990f5082205940b4900d062a39f204bce450a3610444838265012d09a667182531e2200bc26e83d31e1a4a2c1e580511e2a28ac20888b3012e3b1c13282690a36241c77f43d384a63c441df91951e162fb41e88f1484a70f3c1e983c91e163c541298f0c8e1f0e8c78883cf07923c2c35ac78b1e1910ee0738f0101b635ec0708ce302963c5c1b586a30d5a0ae46238c4b106e155438742b9915a22cc132826905723b1a0d3c6a30d5a05b40d388771a923b1c13282b985723bfa1d1c19d03363c4c57b8f0886d7038467180e51d2e02dc556414b81c2338c06d8d7b005e039474b80c70746052c789836b251610ec0368c7f027e42d46ea443b86d63c3421c814b1e26039c780829f01c2338c02b80db1af601fc0728e97018e1a845c386b7032e39f21b5cc151e220e8c78580e71e02036c6bd83df1ff2445c1b58f0f086a104c20387590d6a0b2c8c3414b81ca3a5c0ce80db1af60384671843b01ce3c0414f8c151e220e8c785805702961a941258f1507ee02dc6ef928b1cca32f488b8f0f230a099481e4ddf99c63a5c5568d54982b0e8c78580e71e020a7c0708ce300ae036c6bd802f00fe039474b80c7079e23643508c151e2610ec0ce86b6982b031c07380e101b635ec0728e9707463c2c671802f079e236473286a30d5a3c0405c8b871cfa05a46a480931dfe09948d74b878d461ab435083a31e16039c780829f01c2338c02b80db1af600bc03f80e51d2e031c5c389f70d6e3c240cc8e3501f23054562c4131589305604b809504d2059418a8efe970f10d4562c4a11e1d0e8e0738f01053e0384671805701b635ec017807f01ca3a5c063878b1e1a10e41d18f110792236435086b7033238d405b812e87471e2c786843901ce3c0414f80e119c6015c06d8d7b00fe039474b80c707d62b1435c86ad1cca0886029802f1ad2146c1d1822104ca025c2088e44958b039474b819703322ae673e83a5a40a38d21d1c3a3074a104460a8dd4955b31fc09f81291ba9295e74c90e6943718443408d3e82770b2c109856b027527fe344857d203126ae2e18f86931f06441279242931b2e1c805802a8fd3131c74247958c7a108c36b47158c4a1262281c6250c7d046608c899713fe042c55c44f185fe37821a1cdd1194a08ec6ef421b8fd2263a10cc473206d07ae2da80f6816719945f5401d803a47f450d80f30166424c10e40b3803a47f450d80f3011202840f58f37055a02cc8b141eb9356332207bc6651679007600e85ad0c2613c200ec0f7016612d41a18d6d0f8e007207bc0b3004e005407281eb0186047c3ca401d99920072059c0a1096a02cc281821b043226340c880f7004e047a07bc4b5014202cc281821b04321c540ea898d0322077c30987b1005603dc6e9498d9356295a38ac50323fa4a0450d4503896a3cdc38a8a1b01422ab4281815b13191c562d6861306c102ce04680b310ea2bb41cc844c8c37183c32685a1158a41cc3278721037e186a1a6c31f0cf619e425b85b3205a0d242e9434b869a041483b87150e2e1c84398834b22650d3625a80a123fa06440df834c88d7168c2354d4f8c1a353a30dc71f0c353a0e0df88949a73183c3258d390bda3fea737c419073d397e067904c83a7033c0e94e5d8856087a724ca070ace2522722c51b073d229e29d88a6994f329c4f6480190021b5a6d4cda91cb9122e249848a9c53130425886830bee17cc25280610cf606d415f82769b87161c74348c38976230c6bc45d186de104c42485d10129365e8f08d970325182e3058f9890ff21fc6e14bbb81064522519cf9514652b3e10f8c4315072b3c7618a82959f085456746098c122eec931475d8c261a143ae4a698c4a29a270dc6430c4a16026d0c6251fad322e27f85770c4a1f0c81f82bd1ff244e2244cc8b0e8d07e6087848903f2367638b876705e617bc9a94d958b2e34e26a5c60f248d09c616582709a4f17b43854271842209c488590c899ff29e48a34ce788c211a47374a5385a20b2c52942178902085a1fac0dd07e9332610d821900552f5e324882b18452e9670d806c940b281474a4b8f95322a5c5d2896090e32e3c4388d270482339a438c24b10e12e3e7a98cff04863c0a5b7cd9d1a452b5e02e808508621aea28bc5171ae52b1e2b5872293f3064c0c780f3122d1fa64fc8bd7038a2dba3dec65305b2426446a82928e0b29bc1088ac68d973aec1e183d119911aae26086aa8c3b0b4456b44d388a211cc382446d8b16174a235c2110e310ec6228861d097611c46bc8b8f08da1f8c3f287e90ece1dcc3c091f308d6134c01e87bd07621b2a5d2c471097611446bc846d0fc6) (ReplayFast.packedGroup 6 0x2ba478641e581a6438a0d1c4cb03463a5c27784611e21068e03f843700ba00ec6ea8073012e0674065816d209a0a5c59b81b308d238d20bfc03b1baa132c03980ed034605ac2308f1109de3a5c66880958dde1b6c0a640598ae626ca024c03511b100ee08e80951e1600ec6bd81831d2e05fc73e819700b205942658073012e31240248ce3006a033c0e786f10d4a01b41df83cf1e2211242168852809300ec6bd8049012e45446a98f11007635ec02c8c491e1a0794216836a83cb354c788803b1af6012402c8c4903ca23841b5cfd10517118478941e5812e31242308f13051611241fd8f4a812b00ec6bd81831d2e05fc73e81970092059402c878b012a046e7e58ce2812b3c3426580731892033c0e786f10de61a9404a8ec71d3609141e48f011e22031e4708852812b3ff42148c49126e09fc1458f011dfe3f946b7403b812a39f40638e970236338c01d8f0b00b231240f28f1107d6214c213839f0a32147443441e5811203240b284cb00e6025c3c58f0d0792355435186a70d5a1bcc0e786e303363c4c7848b5d103e069e77f8d491e0102560638e970236338c01780c900763c2c02c8165099601cc66886f10dde1a943568d55012a0efc2088338818f016406384e309de3c4c2318f10823700ec038cfcb1e1500ee01d80c901960f4c671403b80b2046c78880711c6a354c01d838102ca132c039809719c613bc74b89f50de21bbc35286ad1aaa42ec04a928b1e2a104483c407182363c4402c8165099601cc04b80f102623c4c0388ce309de3a5c0ce81cf0de21a940d38d548237025c08d8e3503ca0dac73e8059099601cc1e78d550d4e1bcc66890b31d2d0dae0388ce283cb0e9408dc03b02ca0164265807308c63c4c08d81791d2e27d437786ad158a025208dc059011e312427184e11ef64b5a02cc073012e061c1df836b1e16016408d81650ba2104420f8d7b007606246718d5307c601c40f241899aaa03248ac4169a6422b4a08dc059012e046c20f855e823705a40c38d7b0236061c1df8073012e112c20888ad04ca457208dc3bf1af601cc6aa86a30d5a025c763844b082222b4459826504d639047804059830e025c02c80f100e2062478883f70e1e1e9c08d470f86d63c2c04b805900e2338c01a8f0f030e0efc03981650e1e35ec6aa80c908264562387c05903123c44787818707be3c3421883f71e2a025c0388ce306d63c2c03981831d2e033c2b088dc83130dac785809700b201c46718035030e0efc38789071af6062446c83cb03063a5a0c4c9071af6025c02c807119c60dac7858f0f06de1a84353873b0de606240dd81ad1e263a5c371884902ca10442af41898d42241c6bd805922021c3c78a8017012e0164038836b018a0a5c4838d7b1bb2062467180571e1e3c2c6248165030605fc74b865d1cfa033c43e819723363c4c6fe8f16920f1c3c78a809700b201c41b5818719c63c2c787836f077e01cc0ae80c90826059497f850922ae3b1a387c09700b201c4671836b1e163c3c1b78187077e01cc1f08f0d08621c3c6bd8d550826101e350873b080d1c3e787818707c23c34218836b1e16025c02c807119c600d402b8085077e021c3878165030605fc74b8e7d019e236443e81970d423c4c35b81bb10cb0a5c062470f80923fa402cc1871c6a01641fb83e11e22119478640599c6a3c3c02c870f1e211e9e027886880b3061c1ef8f0d0862354c6718f1500b202141b58f0b077e11a478987a702ca0c8474b90f92022125a190c0351e1a005c02c8073012e033c0cc8d8f217623743508cfb0db21adc57b82971e12031419081b7243239f23d3c18707be3c342188d531e2a02141df809707961a843a28e170a5233ec57b8f0921fa3a5c4fb917f1e011c3e71a818708ca3c341f1870f08de1f742a08ff307791c3e671846f1e1e0dac785807302ca05746bd818902fe15044fd86448797338c0398d55106e21a48328d7a86d7061c1f583d90f4e07967868f1108ca38d20b4c16919c5061e24a84231e2105a604b905e80e705a474b818719c60f2c0b48e97012e13bc03981e521fa06b47898e3506d60f7c276c4691e190dae0b48e97012e13bc039902103c901ce0b48e9709de46041f58f0b07be3c341b683f71e2a005c1df81691d2e13bc0398d7b030e338c064807f012e35a4780886519ca452c276840b03aa3c2473e82a3020605e478b8dd50d3204d41b544ed802e3c340398d7b030e338c064807f02d23a5c672914b03aa3c2408181a11e2e33ec1558e6c830f32dc0b48e97030e138c7898f1100f210ee1f1842588c23c321e9d0611d2d061e0b48e97030e41846ea41879e2205a474b81371c6a3fbc257810502d23a5c78881371c6a3fbc0399205032101ce0b48e97084a060c0bd81871baa10ec387809d085a0f4c67180731e2204dc71a8933204a13b2387c43b0ba3025c225443b82d23a5c21281831baa13bc78881430ba110960b48e97012e27bc671842503ca13bc7888de7028610ec6ea442593de109467145d193de338a212c1691d2e06b471a8135084910ee02490aa884b43fc6ea43d382d23a5c87f8dd5026a441c71a43cb9e22379c0a190b31ba90dae0d08ab8862b42bc71a42218da6051a0b4c09702d2338c1108e350266417c6ea422182d2338c1108dd5028209a678883f900f3025c03c422182d2)) (q (ReplayFast.packedGroup 6 0x26b201bcf13000a3c5c03c8f090336025478880471e1e021401d8dd500e6025c35d86b90d6e1d0435686ed000e35ec0438041006e05940b380a51cfa10440db80c505663c041a481d1099601d47e383ef1e1a1b3c78540378336011c78780850d721ab435b86ed000e35ec35d874100e641340f284cb1e02356c5fa83ef1e2a024c7854007833600ec6ea807302da21dc0f281cd04ca3c041a38d58800b01e4784819b012a3c440238f0f010a00ec6ea82ab000a3c2c0038d7b006e032c06a811b01f3015c08b40d5800a3c2c04a8f11077e035467183c901f103560038d7b0076375406580051e1601e478482ab0336025478880471e1e02143c58f0d00ba0f1c35c8f150d5a415c1358876800f00147858f13012e312406a83bf1ffa10a400340d580f23c24155819b012a3c440238f0f010a00ec6ea80d519c6015c01880cf022f411446c40d5800a3c2c789809718923ff421483ef000f0fc47e88446800b01e478482ab0336025478880471e1e021401d8dd500e6115c0248ce3000e001402e8f0d022a35ec06a83e311d904562098116800f011c7878085012a3c4403c8f0903360aac0248ce30076375400380d51af6032c20990530d7103561df9090800f011c7878085012a3c4403c8f0903360aac0248ce30076375422b8381000e032c0698d7b1e0201045fa88e11e2a024c39e8745118e3c341f191151d8e149c4064093808e3c3c1b7803b1baa115c01e8393071e1424208804b1d8d001e0238f0f010a066c155804919c60dbc01d8dd508ae00f403986bb0d72466c36387410e061bb41c78411082635ec02089cd01aa059413281e522523c04003922b0b7a3bfa024c057079e033c822804880f302547888f13008e3c3c01d8dd5012e06f445d8eff01263c2c01e845706de04546718057079e033c02486a30d4a1cfc1c784131af6021c4138f171776065c0cc8e7d00f238d208ac03b1baa025478880931e16115c78980471e1e01cc04b81151e2e27ac4138d7b0112104c08b812781da39f208ac03b1baa024c785803d1e2606f404b88bb1dfe06fc0238f0f054a045440f8089010e39f40c587e71af61fbc20987d4822b011c7878eff0b163c2c04b8f01022a0fec82b8ec724121c243ac90db024d045678085cd1e29024e08d80951e22024c1e486b48127033c01d8dd500623c4c0de809711763bfc04a8f1111b21a8c35681151af605b40498d4904ca3c041588544822b1a8c37d86a10e021a94067803b1baa00c402b81bd012e22ec77f831f008e3c3c03980871ffa404c41385a9103e09940b28f1725120a5c78085bd1776095c9048007032e045207cc3b51e190256789809722560fac1df80471e1e0254786843100ba021401d8dd500e6025c78583f907ee338c78a80cf11ba42ec00b8cfb0d420e8c35b8297018a06dc0dd8e7d1c6a059c1904095812e137485f4047808e321c0a68d7b02623a5c01d8dd502da03e4785803d008e01cc04a8411196e338c9458188829b107c0988e97008e321c04a4131808e025c0988d7b083e069a098c0f9008e32dc09883bf222e4a2a098c03b008e03e46ea81311cfa05ac65b8ce31e1600f4039818908220e92098d17d1c6a128478984ed190e011a07cc0470ce60fac2af405b884a3c42023c0471af6107c4378b9b1e1600ec6ea805b1cfa03b40238d7b1e2201cc04b80a502ca44a436186d901f23a5c280814d033e0c5207cc03b1baa3c4402d8e7d01da01cc89486c707a50326271844a80f303e4098405b808e35ec2508f13083e3c4420783770849011e0bf8f1300f2011c74b803b1baa05b41e986c709c1011e788808d00e6011c671805b1e1a0f246aa81a1008e100406484a11e25016e200804701923c4c02d8ce280f3128473e405b80b61b6a023cae9008e01e202ccfdd1e25011e7868f1100763754039804707f63c2c78a8457051635b47fa805882ff10040648f1108c20daa064cce3019205fc787414b807637540d681b302963a5a0bfcf1119c6025c0bf844b007637540188073012e3124208841f0836106420e8d7b1e160f3c03681890d421a8c0b2816d02d61cac3568e971cfa118c5c881e91c6a0a5c1a3836106b245ec7808f09060a0ae40d483290cc63c5a0bfcf1100763754671807302fe10f420c8f0b03470f3c22b899682ff338c04b84910da20e0c41b886907b2012c7868d7b034605fc73e449189963c4401d8dd5006201cc78583cf08ae01b4353877708c212447868377197a15cc78a426b84ca3b1c1368f01011e09ac156809705b51b6e04680731aaa12840d0c1a11cf919ce1ed9116839f13bc0e78e968abf106404a916b1d2d068601d8dd502d603b435086a30db21ab40d0814c874b00ec6ea8e7d02d6338c06480971e161b1478881a789de112a0d0c03b1baa05ac04b81a11e1223bc45a81a6812b025478684a11e2611a41d241cf80e6132c26e81cf033a3c4a04ac03b1baa39f40768167032e02540df8f0d0abe338c067803b1baa39f40cb816700e6025c0e784cb088e0efc3df455f9cfa00ec04b83f90ce6111c78984e702fe35ec020818d0149138601d8dd502ce03b40398f1109c244a467180471e150f4e01d8dd501da065c1e9437580e60acc15f8f0103ca3c22023c375008e0fbc42b44e18076375406786c51e161e2c78683c90f7d0f4e36e814c86d7) (ReplayFast.packedGroup 6 0xd9c025809b141d015e0ed81d51549012e08f8dba803700f425a85af24e2430c00d403d8d0a00c475184b5000616bc32b86ab1a7e49c43ae821f0bfa089c22986050c0208346a68b89013a012c01e90c30205012e4c589f920b601bc5c8403d8b9639942bd8794806312d400185af0d0a195c3558d3f24e21d7410f85fd044e11543028601200626643f4820d02562e2401887c920b6202c5c587a90b9618f44004031893e3a12001c75d0b5e195c01880b90006087c01e4003846a189c001403d8062039c01e40479c56335409c8e88807b00c43e4815903b6026c1d688db096a1aac3ae868506d2245c05c91a90b9626243ca858680631a1432b803d096a46a446d875d141e03149af80471156188c2d982bd22fe2e2c1b38505006e012c02c8057006101661ae881b119100c6018863d0dad015e237863f06ba2002025c3bd05de2662023c4b5235200dc25a88db2352283c34280c526be1d742bf8be30b5e0bfc7a4403d83ae34fa01dc685043a3cdc2d78aed20523f0c15688db166d00de3ae8685096a087c05085af1f863e2c84088db02a612142cc82908063172c6098017802e00c469a82451df900c6125824719b9005e7ad8d0504923b72006c65312263e3a003c0b90566152a002c005002e3c2a002c037077e00346718007000a3a5c0398c4907c23c541248ec700621a8c6aa83cb1af620dc2ee804b22123762018c03b1baa00f4788845700e6003467180471e1e0dbc003803700620efc1f08f1504923b1c0028e97012e1cfc37d838f0822104c6bd92c902ca05ec0939128807b00dc1ef8006806f001474b803d006e016201ec0171e16003467180051d2e025c1e790c51e2100de0068ce3000a3a5c0398c49006e355437c8d7a806f011c7878433006e005c785836f080d00de04b90da802f1e2c003400d996e001c1f180051d2e003471a81ad22790036788800707c6001474b846300b1001e0028e97220e3c3471a800708ca09a2003c01719c6001c71a8f0d000a3a5c23484651e263c4400683bf1fb9003678680471e1e01cc00684291aca35ec3ab86a51aa9005e01d8dd519c600c40038e35008e3c3c7868371000a3a5c785928b08d23c4c23281b11e22137c2648d650eae1d243a08e170722156c2838f1507ee0152006c0051d2e137c2e840079c6a3c340028e97012e104423480c91e250016002819d008e3c3c01d8dd500e6001c785803d001a005c01b83bf07f20f7c6718f0d019e01b43528ad6809310b41f891e0806f005c0038f0b000a06740238f0f007637540398c49030e132c0248d7b006e033c0698ce31e020104063403780e600ec6ea80471e1e00140ce80071e16061c26580491af6005c4eb80368093104c6264037802e139c006803b1baa001c785803d008e3c3c0028433033a12dc042807319c6015c35d86a500da128c94584531ff1005e78880071e16011c787803b1baa001400b8e7d006e011c7878085000e3c2c0028433033a0034024843b19c500de0428433033a00340248ce3240a00da00bc0ed02ce27646c5874e801b001404b800d19c6005c02d8dbd1e19016e002846104d1005e1f183f900b500360568297000e3c2c0238f0f000a10cc0398071077e01e478688dd08c211a47888e3507ee00340a58f151e02005c0818cfa80f30efc04b83df07c23c4478a8463002e38d40a580c480e3019c0038f0b189201c41e8928b1e2a0eec29c853d1e2e252c15582a51e120c4c77f4071800e019c03880ad00763754785803d00e601b435386f3092a073c0b2811880e3338c785803b1baa01cc0d18f10801b025c14e8299053e3c2477f8f17011644fa003c00500e21e2c7868fcb00f239f404480471e1e00347e58ce3019e015c1df8007000a10cc0ce808500e6397c35c84cb0eaa35942088444811306cc044809710c901e667180cf0076375402b8007008e3c3c0028433033a0214039874f0dbe1b6405886ed052e07341a382c522c63c02006c00d1cfa022403c81b30236011c787800500763754039809700ae00c4067806d0d42219407f4079800a01c671a84690d69003601d8dd50f7e046a003c03b1baa05940b690131af500160238f0f000a10c478680070f163c2a003cf13012a011c787800508623c3421a8f17000e3c4401d8dd500e2338c01888d90d4e1bcc351873f0d421c04057809708ae0dbc1c784110826100c6bd87bf010e39f40db800d018a040c77f83751e02059490492c91d8d01c67898095008e3c3c00284311e1a0f8c1da8f0b006e06ec89e4037807637547888457008e3c3c0398e3501d6424408a8d7a800f3c441df83b51e160f3401b4005800a3c5c04a8f11000e094c6718071000a3c5c04a8f11000e0efc1e083cd1e1a00de5f68f14800f001478b80791e12066c04a8f111e26011c78780850076375404b803719c600c406788d901f21a8c353829d05461ab43798f01001a001c0db8d7b1cfa09f40b386c51ffa3c2a01bc0051e2e01e478480951e223c4c0238f0f0076375404b8c490126035401b829d05463c0400684cd036e3b1c73e80ed02ce081c7e58f151e1614241b789d907261cbc36440d5812a01747868f11007637543c583e31e16115c47640939e26025478881bf0076375403980cb01a635ec78080870082040c5fa88e1036e3c542ac8fcb1d8e149c785850908ae))) (q (q (ReplayFast.packedGroup 6 0x40120fac0431d3907a62438bae83c7168c8df41d780a60aa20e6c57726dd01ce2bb8c8b072e01cc81e419f961a2c140e6819f15fe16842aa860f1dc22c2c2bb8d3b160d067e582819f0aee2c1c2dc8b050b56104404b8b0307622c020cfc19f13c61554585907b0f821c5c3b381d7041e21641c08e731601075e4f181d705ed067e00e8a3b042212d42d581e315e218745718665033e2c2a0f1c01d147608442d1806903ba182458541dd8d121d8a0ebc111160107360e681cf8cca2c2a0e6c97300d207340e781d70ec6278c0858fc51476076e3078ce9042243aa0ebc973039e2c3417c8da1160e16e42b081ae839f01a43438b03039e2e5458041cf8b2e2c220e6cb0d12e62bfc2d08a37160106f62ec8a0a835f40444d5417f8b3e2ea20bdc61325dd058e7258d03026a37aa0aacdad20d900ee5538bbd0075048e64285e5191d039640a85e9263103762b08f44819333f431e8d0280c70854168824d1ce21bf202bc10f163100ee58c8815130900c615b8b18803300640188063093210f400c84c10d0600c4484806313aa17046d58861036a048424c401980621a0c26089d51b5600645af8908803336ac01889d50b8200ec06280e700c6124c3088627019209dc0708cd30032015c31e85390aee01541cf80dd023a3e7c4b08e3d20020b4449d40dd8062275401d8dab0c4e170413b88610192056c4574057a022032417c403b8062018c2498683098212ac48481b5094e382c308890c806300c42608e84806300c4316803a806300c42b8805707ee161202bc03b00ae030c2e24057807636ac08180c905fa00c42b8849907f220da01dc4c1261a032417e86830cfa01842fe88e5036a12ac251890b006215c46d5866509322ce409083f70576052a018cdab0062015c0bc88e50bfa00ea02bc11d006300c426086830956015c9308d1d0cfa17f42d984a308022f8c3328b390452367c433405781ca36ac0fa81af0062015c06484c1095601842fe84a311ca480c0f1815501ba4a4c146848d081d037626080c9261a016a02bcdab116a038c26086830cfa0acc09140318192130434184ab0062038c5f7915505b900c626084ab00ae128c2fe80310b8a018202bc68300ae03746559347081d015e06484c10d06015c33e80610bfa239498682fd0cca2ce4902890b095613bc3f9869705760cdc5f7895d1322261c4e38cfb056905560bd888280af015c2e241239b5613045c881f51286239202bc68309562fbc01884c106020af415f8d2d0b6610046768b9b0192199459c85fb037e1304341877910a20bf409180570a45048e3328b5716ca083c07b84fb0b1a1e743d18799203e1ce40918ab320da2d0a091d09f23d229d2064c4c10192077c2558b9703b220b46d589f31a3a17f447287f1004e103c2f9841d254903262608b970d0612ac06481231e7219f419a869d088205fa091c0c9172e13042558123016e11040bf88608247048c341869d06cd048e09182b30a890326260868302aa280468e867d0566039c06441558d3a110c2b88dab06661a0c260833504e6039c16787c70932047c849863d0026207440d4123824636ac0e68162824706f46d58155090a0b3c091862305fd06b67608ebd078a3332091c1cf1b5606f40aa81ad06662e5c1398485059e048c0ef82ff0d0612ac3088208839f1cb46d584c1037a05540d683330d062e5c1398485059e048c09081df0f8e12ac2fb85fd04ea10ac24c811f18220a3431e80130a9907362558e290f61058e25584c10d062e5c0de81cd0946103c01381630fe202dc31441cd8bfa1154746867a837b130434184ab11ca129c2298fb7081d06b62428a00834f16dc46141a39fbe0d5493041a185a216220cfd21703fd06761c584f70aae142c02f87890f25065e2bb8502830f441c838836682ff2db48b7416d8222353a0b5c119075e21720b3c76b0ede1e6438f8f7082b311cc7b94153a4e63b9a0a8cf471dd6091468a414d8e6a341a0a5ccfb0fed04c651a8a8504222b62037c94d00dd049e4ca831682372fe443c8c08822f07840ec8ea30189045683f8ca302a103fe7d78b1c81f311c43068b7881db252467040eb821a042c54b40d5831e202c024c0db0091033e0de8344819317f43e540c78c26325a057c259065a0c6a056c4b50142263c10e409d8b7227a204dcb3b0b6a2cfa04bc4b1242d025668a823f1e8d024e5ac8d148113192464740798f5a3c8a039c5ad1c5a2f7c5dc8053217901c62cf821512ca17a470f406da40a36e465184a480b7016c2b3806c80df2564108896680db01b4529805b05b20bec10f8ed308ea1c12036ca5300da0b641818f45139e3d02036c57300b70b6474f821f15060bec76940598a1a269a02bc3fb1cc900ee01881dc806f199474f40318982018415f8d1c800712d4342875d0006409496b8fc125d6236c01881db03be0314751857f17c6125c2a08c7c80631a1400184b525d600dc01d92d7204a1d7401883670d3a10fc0708c730b0e012e6068c43007b091462f4031896a4bac342908101ce006e34282db141e2ac2001c5af000617f400d8031247e0bfc0738b8a8063006c34284d7003616bc3ae80030d56087c2fe84b503b6075493884970a8200c436b82ff06ba3d2a018c685141e19e455e862c8037000c3428455096a49c40188ea3007a413c009801b00ae) (ReplayFast.packedGroup 6 0x75e0758dcc80ef084447b8de9048a08e465080771bb505ae0cb8eb31b9a3b6408cc2cb11ed02fe6ad903d0d12087c0cb83b91ae21eb4792812d0232075c05f411990e205ac18440bf884602fc7198ca102d6348a05fc973023202fc65042ef940e20ac55f885c841b2f746c2828e818303ac060417988ee11f458c40359f8a077425a81150c221a2469f800302f20c54177894f12de083401a42ef81fe07743448003096a184469f811502f20c5410f810f163211f4177835b1d5228f218ac211042a2dac037426b99b23bcc21383c51ddd05e610f8611064237346e58d930846118c6e7817906f20ddc66f862316c105e61de857b0f99000e199811d248212d481292710006398c0288421004a2632001c11d02f2075425a86110d12041469f81dd065e0c8419483150006374c2fe863f0af60c4c1354333823a0774308868903060cbc25a832d020a34fc1908f9120fe134438c896e865f1a2430888108653047425a832d062a0efc0ee86110d1234fc08283290cd20c82196c11d13de41844fc43298c221a240c1811d096a40943348d1900010c86108821514ee289425c8a6e862b04740ee86110d12060c25a9241084625b495086691d6633647778001078a3fe47794183823a424c4088f24806b09c44df40019dde03fc83f8e2f02ca0d1c66c80351b1e3a441aa835b030605e477686d71db235dc73d8bdd00023b42189c47d12f623e44be42fd896604540ef92ab13de2402177c10524b627bc1d642c5843e3acc6e641ad8afa06b431f40b592020d6c05a42bf846e30c466040eba2ce03ac4f2810f13a502d605a86d68573084417b871b0dfe2a02152cd451d490a7e3248ade8537490495192b71cc6330c29042699e4a424a10cc48d11724a8a0accf291eb208e411f8ef913c234c207fc159054a1a247f08fdf154603fc54d857d152609a46d887e50ee6086454b426982b21a247ef8aa3054a2a4c1348a99075e22a47f084ab077625841ae806d00d62dba07fc15905362a644cf8fdf15460a942dc868901fe190c30a88a90c222afc29a84b70cce375c18f811d1fee1b0214dc1591fbe2a8c15285b90d12190c30a853526b90a666b9909282b30a6c3448fe107da0a7c14d8381054a0f7407f82a5053622a41db81591fbe067c4cf811d25f9056615f85070d1222a414d83b7053e0a947f08fdf033e0ebc0ac8298853f1a247f08fdf058a141c2be819f05720a943448fdf1fc215f4283819f075e22a414f42c59fbe2cd415280ff0f210a6e1528fdf05360b1416ecb3509ee1c2c3c7876d16461c344c142c58d123f7c14d82a511523f84283857d033e0ebc14f82b988e62c8a14fc3bb1ee50a6e30782a50d123f847ef829b0a0e15f40cf829f04d20ae215ec5510c750a6e3448fe10c8617ec2ff85fd0c223f6c34482a5058a0efc2dc860f01fe3f842aa8643057a0bdc38d869b0c760a6c52042bd8d120a941df860f0c863acc14dc29b05790b16307859f057b0a942dc86891fc21554321861505890a6e2dc859f0b422c4414d8b1b07622c9215cc2a50b721a247f085550c86185416285950b46287c84084b1147d0a7e344864301fe0a94134829f05720ebc2dc860f1fc2155430a85fb045e083c15e82a9058a165c58f42c58c921f7c3a9888e84f70d8c13d8316857b1dac3b787970e3e4a7c29942b98c922c9458d84730936134c2d18b110536290214fc3bf053d0aa62399038854b22a415c8b27054a1a247f088a9055215f458342a58d123f7c7f088a901fe0ae415282a90afa0b1415e847911860c7c2d98d2923410b165ed8b9f08f237d41dd8bf300863f9a15ec4791a810aa615480ff0d123f842aa88a91fbe2cec59782150c92167c59442a5854a0aa407f86891fc2155445482bd0afa290c1c0932d165d0af615c88a9164e1a247f088a90b02141c1548fdf033e1a247f0851b054a0e04154860f11523f7c23c82bd150e084477242bd88f22dc45bc85a314e10a9615e82a524823f1495b42a5857a1a247f082a5055222a47ef8fc521de04b434b89c5011226f215fc6891c363f8215ec6891fc20ae42be8fc508890ae645482b90b42168c58988a90d12190c14d8a428573267c15486891fc222a47ef82b90afa2c7459d864908a227a47d88b06857322a47ef8b3b0c920aa407f86891fc2155415c821516510ae64548b2e856b0b2c68d42ab8716203c22e42a991522a72152d17507ea0da2151cd451b0a0d8a14fc8a90d1216fc7f040ff81fe0a8c14f8111021e24e214fc0ff053e279214ccb191c0a0a6458d40ff855222a44cf82a5163225dc23e80fe854b267c15582a30552043c152897885570a8c4548b1d021e25f2151c29f05450aa67ef8aa31a8e2c8a152c4bb08e22f1a151c8a91fbe274c5518a9d133e16e45c7429f81d62584075811112ed0a662be826916010a2e54d8471026f40c495f40b581821754145813701690a5e72381351a01030606093431c850a2e2ea881684fb0b2c52742758afa404202fc4f700bd09ce70e8cc7026a36da135cb19056e25e2134c4791f5d095e312832e84a70b44793424d8c9625fa114c60f0e961c6432782c3041e1ca4933828e843b1e2410a850e841b169c38c41cd8926449a0d6c5fb1d8901ce03981cc83131b2c0d6402f805e06220f2c19b03c9049e8cb81268413272452b42079ae2)) (q (ReplayFast.packedGroup 6 0x4408e8001074224040f0800308910046000800312e60ebc2b2897507aa25da004c99506310006255877500061a2430880bf006a110c011801700220004107821f1ae6493c812840f050e0d9c18f8995141e1d4472e9093043226a44458901089e25844b782e50aaa02944bd40018022005c0048689006a13cc07f80bf0eea0efc265804d0aaa18d41f6806d014620041a98cf3003601dc0008485036e063c08e40a58be22da44e140018586000c1a3811d02ca063c0ad8d97094200b40008eb309a225844b781d302a90006759816509a235ac0008e8b197e057474740a38d120a92036c689006a1dd415280ff0022005c0048689017e000c3088801267e0a242d8404d8022005c0118009006a1dd495188c90d1213cc25b80bf00060e9c95b804d00d9004600b802300121a2401a84f3088602fc00189ef03ea448c7f5835d2556003c008863f0bfa17fc135840f0f4a110c70381b711fe049a00bc443002e3f2c8918eb6802f1a2401a80c70afa008c22180ff017e1dd4001861125460c2c00b8f25212635c428e890125564cfc3588938802f000c34480350886031c2be80230eea4a8c18583810c7e17ec0e680bf23be16542e1801701460a6c08e40a392024aac05140178e8e361400b40a392c23f8c6a78bce8047002422180151fd6008c2be839507fd008e3448035088603fc00a8feb0eea00a4119800909e612dc05f8611091a200499f88e100460fb4464924100d9008e00a8689006a110c07f8feb017e00243ba8029046612344008611267e238401183ff0c6a006c92080778d1213cc25b80bf00db2404955806c80371a2401a844309e61314749801a80db01b41778dca80db258410a897a80131a2401a844301fe02fc3ba83bf0996000c3088347107e1ee483c83e3004e0054464811f120201b424685cb10060d4c99f8fd311c21d1c9558fe30012326c1a180cb0336074437886a5174a325411e8c9280db1e2c41f80c7207a3ada01ac77501fe1a241ad80350afa2fbc03b806d107e1ee481e85ca80db1a2407f803500ee000c0ef857d0c7e2fbc6ae9081039a0d6c1aa80bf0eea138c6d4811907fe0e5403640779f96278475b406d8b8604742be92a30a3a200400b8bdd1fc6198c43f8a48806b07840ef8775000600d403b92170466004c05282070b6100d63ba8689017e028c036803512c2077c4f0835d09c6075c10a8a07137a15842b7407781fe1a2405f835b0146200403b821e814703fc03681df06b61dd43dc883f002a12347f680c080db077c07f835b0d1202fc3ba81f50fba25143e28233100232f42e540358d1202fc3ba80350f720ef407f8015091a3fb405a403583c2077c07f835b0d1202fc3ba8003006a27bc96480a51cee200201ac77501fe00d4103868903be0d6c0df80bf000601dc146880100da3fb400980a30c462e5c13140a395362a5454e8a97033a2a8a03bc0ff06aa33cc0ec835b0eea409427181210502122c2e182c080db081c001880119f2019c0eb8215140e00245888b1b165e2cc423b870d08be16d42098166806b077c34480bf043e09aa001c06d000610f41d040038d1201b4655807701fe000c4b0868900da12c405f890103c20d6c7e28035016a2f7417e80bb0eea08cc51180130146099a05dceb3042e2a4a03bc06d03ea0474344806d096202fc7e28035000625840ef84d119ae3aca036c07700da05ac08e406d80ee27bc036800312c22a6423e81a3035605640db80ba82b301b40ac8076817702ec4e941ab83623b320d1c07713de01b425a8191032606ac0acc35d1192132203bc0ff00da36e400189611f8a01dc4808355095a40942d5821f016a056487c835519e6258c80141599c4243e411a88c90a7622aa03bc07703ba047203bc003153201b46dc807680db000c4b08a9908fa12b40368159034607740d680779f8a000c5118fc5043e000c4b0847d00ee3f1407f800312c20d6c82186d717ba099a0d6c0ff1f8a000c4b08901058a0d6c14b82cb1445068e0ac80ff095a01b40018961153211f47e2811d120240941aa8e21034616ac2e3821f058a0c4c47b8213140d0566256800312c22a6423e8fc502b2047481281ad153e16ac73f82c511ee281c2c7882a835b3f14256800312c211f48128aa90b2a16ac16288f7140e084c2b5805882b303fc4f784ad0006258454c847d1f8a1a243088d3f03ba262c54f816b043e095c1d6835b03463fb42e1801304c208cc6c08a2f02b105ae25a832c80ef3acc2684003800612c43348003087a01da08cc11d1b4604644784077800606b40b58077006a1a2425880bf023a09ae75981d781d6372a0d6c0ff09b605ac03b8003006a1a2425880bf0c220eec7fc86250fba45b431f82e30aaa437405a897300de0bc438e876d035a281c15489ac835b0bc438d878d12e6253c5b48511136105ae0018611087a05ac7fc9241104105ae3448003096202fc01a8077087a077c4c5861109ea05ac312863f0aaa32ec75984d112e625ec1358893129e2b44403896e82d71a241528581077620044648c7922fe122205fd1071b7213ca03bccd7000500d666b821e80071a247e28077000606b410f40038d1201dc12b8fc5006a000c05f8eb302d6075a189cdcd1dee20aa0b5c17901d60c4c4bc40bf8b5615f48ef40779f8a00d40018689084602fc6ad816b00ee) (ReplayFast.packedGroup 6 0x27e05f807d0142020403f80831082232c47191d70e4e1ba40bb8a9e80fb0294050807d013e02d4067891501ab12ac0ba9216819f021404191cf0f421d848ea889a816b192406a8597016a033c41a40d5908223ec8d2919d23a9033e0428083234a1b9c375879901fd027e03e80bf11c602d446b407d8c9202fc042808300fa238c2cb91cf0f320ea4435407d814a12b405085af242e01f43008453019e245425d861f013d033e0428083239e1d0c2cb86490c623a843e8831f0c1a0584522890480fb033c03e84b7014a12b42d792170142027e042808301aa2b248e7407d814a12b405085af242e128c252815f013e033c03e80d5908224540e391a50dd61e1426a40cf810617642ef88b10b6e365204fc4ad014202942d79217010a027c3308631108224540e390352349027e25684a502be128c05285af242e01f425d891480fb103425685af00fa02140418597239e3e242db879b063e1eac0b0809f019e262412c92c10ba5033e05285af242e027c32f807f2302309c2e983491ae9029649680bf11ce028442280850106192c2cb80a50fae1f443748743234a473c48c8019126902963078888814322dc05f80cf014207fc05280a101c2224405080d501062134040861f061e03f207fc5930bb6193a06ac0a5014203fc25d80d481ff217c469808101063ffc44640e180fe020c475885f11a6038444640d5810201fc04188df123e2b9c42a80d523ad03f67ff886a814b03f405080a501fe053c6a840ff8d02188c11340fd814a12849308301036a0cea052c0a10d02188c0408085010602941138e80814b028405286810c22060407f40a58d02188c042807f0106089c6bf40a18142029403e80fd1afa056c6b39241081d03f6257815b031e081450d90f9095e056c0c78d7d0f8e12948498605052a22d418c40a5814a3eec00e860b0232029400e81270102020c49188cb01fa2a7a093c08501063b5208cc0850106249c7508930814b184405284af0142020403f808302b204646af83411ac6049c0ae416785260a448498d2e8143184405080a58d0202920aac8bd050621aa050c0a102a9057647e832311810566040808311ae22f42d08e6910d505560aa88fd0b4224c42c8888c82ab226c05a88b0823304640ad81278102021403f808323821d6c39081271196238c8eb8930824f021403f91c10eb61d0c39085a10102020c05a85930622234a08cc081010a020c46b88fd11f6473c3d1872902b6475c46040ff82ea1972079c07f0106078c2d18fb881c30a0c06ac7250e22078a05fc0bf116e1a2c30881751731033e0ba8db28183125400040bf916e02fc40c80bf0d121844060817525ae1fe2060c9611026020403f8111017646f205fc6890c22227c0ba92d7114a20bc040807f038a04340b880bba6361b9205ac08500fe020c8e091c9239d02960ba92d68147183c93540778b862e144b9406da1620a52015c02b127a3e9a030c4851f1d017e79f8f5f06923aba026c64f1ff61c7c17282f70422293201acbe7264e00745b240239842197200bc00105fd000e0fd8e1280031a2400082570045000600b803500020e842a1800307c60d74730403581c2005a00dc5610ad626f200bc0030002005c48e8035152e2a6c01a80030002005c2aa801b152a350c54e40358006000400b8555009a017c030859f0069018607f80010006005c2aa801b009a017c73384f70c6a1c2c3c387891f5a4d74587800102f20b84591405f800600047338b1b00021c343b3877b0ed61a6c07f8003002e155400d828b09760f5c0bc863500be2d541648b4680bf000407f8003002e155400d828b097612dc31a8bb71669013607f80030002005c2aa801b0c6a01345e089bd05160f5c25b84bb16a22edc5f2404d800600047338003002e155458e859f042a114408782ab162500d695c878f0eda1c34733401b95322c6400d81791ccd006e0bf801b0e1a1dac3c6803517a62eac10a838b185d00d695c8b24803726dc4d2805f1371005e0008003002e006c22282192462172a00bc0010006005c00dcc830469005e00180010046005c9188035077e23242e5801b04d240f492a8f2512c20c24951812d11e607bc0fe8fcf190648d45258cb310e21724026806d107601dc2078113021234ac71f92111aa900d600b800101fe2a6458c897907ae006c01d82bf03fe00d408e80b4802f1a2431f85fb1192000400185ad1db61ed4812851f1ae200d400b8fcf190648d42e4806112f201b623889af136a12ec790406180c201dc0368ce71f4101de3478cb480db090c99b8e3a80c33e6c78f82431a4501364d789b5179e158425d8fa2806b000400186892462061a00bc017095e0472011c0010006111200dcd711e4a04b4849801781fe24041ad8cea802328b403781c50d5d000600080030022005c86f92aa802f03fc000801712e60044259868903be262c67880030c2249049a78ff918f232ec8a684490c6a03541b380b901b6282403080ce802f0044259868903be02fc000898b0006184417e9241197645347fc80d501e6424c08f8f311001004600080030022382c097401181d6000c00080110d12065c312863f0aaa006c08e8017160a08b454940178002005a00dc39f023a25cc075897708e637fc4d1838680230474000801110ba25f45838017874201ac2408ca08023)))) (q (q (q (ReplayFast.packedGroup 6 0x5be5ff8139186d05862da8f9c828f23d45f0410d9c92008a076c10d1b9101a625d8d3c80ab01540348175191e2a4a02ac1cf00aa188c0b080ed1c5a2ee42ae85770a8e0dca076cb07152603b4584816f02e903b60bd81cf00d23eac0a38af11476168c05e8753063e1eac45585b301d9051e4b9817b039e015453386810c4615845498af1160207e45818887028e278a0bdc0190182073a0b0ca9302c22bc40e7860f0b2a01a40bd8bc90ca6196c24e8b0517de05840e7827d0b5629740bd860f00d2068c00c8a5e82f712740ba41619612058432d81ad00aa05ec5498271147506be2b58ba2835b05840ba856b17462a4a0b0c1cf035a2c345718b9702c106b632f81750b2a01a454991110f1a0ea20a9c1531dd506ae1088c9082ff13ec0bf4147821e3b3c23786810c2205940e1811d01c21b4c0a38067035616b40d684e90cb906b66df863d1f3d06ae23781c3021e0384369814700d601520d2c2d91da5068e2d092450f761e0434d8e22833f1f4c112419d8cca2a82072c01901c906663328b2081cb199407240b5816a20220cbc0b515f103963118aa10c462cac0ce86230c4e2ce40cb8f4d034606940728a6b08a22ec44f681ed15de1f440bf84fb167903960d2819d0c46065c0cf8199034a068c0ce86230c4e2ce40cb8f4d03da03942da8b17013e2bba072c16504ca188c3138b390bfa378c3368bbf080215845da85a1112a3d3c92291e31046039425e876105a20e3436691c0834b188c0d241a38c46068c0d2c64b1679068e311862716723d340d18b650ea6291c0f587ab01d9068e0ce8199032e188c00e819f967a27b42288fbe833b188c59041998332188c59941998c46189c0388b38832f188c2a040b58032061c1988685032e25a433c80b51e5d065e1988ff10d0a13c20b1c309026a09740b141618002188c5c086850c7a05820c3c001030e137c62d4187800249841aa825f202106162d0902c816b0d6c05a4181890a0b542628adc82330464242417f8c421a520bbc921198905d60cf8a9282e315dc3128d1682df156c440416b9ff617bc60d41618c464c920afc19b053a079437980b082bb1eb4984852480fb01f42e7415980fa0692058c07d0161002e03e800a82ab01f4348414f85960b4452d409f8b42183c04f4141991e085490f41279ae2083208cd24f1e75042e2be83991f5217ec32240ff84220ad207ec103156d03ce3a9902d0f5606fc2e982c3101103b62b0863a817f2ad405f40c981923402070c10f1b39032e2f285e9042a186203bc5a3038e2e82021c39d023900b61bb837f0aa5006e00d802d1b8243dc536868b000a125c2a08dc50d3d00b64f7801b00ee0b5401685431fd6005402180cb0cb616bc0c98665129203b46fc8dc71bde47ec10a840f1766104c6f940cb93de01dc16a8feb008600b400d8293196e038407980cb1d6a05047bf40f39bf2371c11e8bdd0009038600d80d58cca2602065c66523f6043c5e240bf93de1fec3d680779f1e0a52016c2d521ee150c965401b8d124a1494385fb005a02fc1b48d8505aa001403b895121ee3fac76d8043047a006c7448e2b0266371a03bc689017e4a1c01680012022362406584930aea01da065c07d20224a1c01680bf0d120da416a8d891b0a001400088690486102c1428cc5191232bc2e182a10332032c68a841707be0fac68586991a1102fe9438689017e0a8c41b802d017e4a1c80885c30d120a8c00280d50a5a090c68a40d5a50e404459d868900020b5405f80d5050e18441b080e1250e40442e183570d1218440c28ded25ae2172070c61125ae43f206ac689250e033e15188688177043c55d402d8d124a1c05f82a301760004808883705a600b42e483df029500b601680cf03be04740758df8819f1a2420b40bf996e0002016c6891b12395c132834706d23ad416a8199017e27bc7f58d8d005a010c6fc81330fd902fe94386891b12404405d8da5130616e40d740bb81760b546898689250e0a8c94285ff1b12395c05f81351b4a37e41ab8869081609ec8b8830715d502fe80889c5138616dc0d740bb8d124a1c1518836816b02d400c868506ca0d8c07185f3017605ec32e82db0b56320a05dc019037e188c25786651656252459091f308e233ba05ac0190d0a189c31185f30bfe02d473c92d70b2a15fc05d8567165e158c34f40bb96722ccc55084fd15dd02d600c862301762cac5998aa1042a02d205dc0190c4e159c5928b2f1536279c23d85630c562c6a05acaa1164202d40878980816b119c17b40ad8cca2ce2052cf830a5e3dd2050ca1d0b6e288204fc7191a96494c3d582470ba5021639985d28107041405640818c1a193a03fd24923d101f6332807d017e225a03ec07d0106212c041808500fa020403f87ff0386042c0b786e90e6e3892041c0830422218a041c8630c1e0b3403f808304de17a40794085814220ba03ec07d013e223404f80a5014202fc00c882910d62a648d281c70dd221cc39b91b70109027e03e80b5017e23ac04f80bb123e469437289110ed23e5a05dc0d5014902d600c88a5013e02fc44b889f234a044405d409f817e0284419807d108e006441e80a50d02188c41c81f90ff102168d286eb0f0a498425b8471265101f603e809f010a020c8e787a30e5202d405f8154816b021404191cf0f461ca404091d71121) (ReplayFast.packedGroup 6 0x199457d42038cca29d2100c66514f507f63328a5883f3199454641f78cca2caa0fac66516b507be3328b4083db19945e841eb8cca2d220f2c6651499078e3328aee83c319945a641dd8cca23420ecc665119d075e3328ae083a7199452341d18cca27f20e7c66513e107363328a20837319944ed41b38cca27b20d8c665141906b633293268353043c8e3419785fe065a01ac6650069066e3328a890b6e2a320b0c665146e2d020a3c161028d057e1688afc81a7034c0af418385960b4452a414585a228e208cc44f03050406163835e819b21d420482cf04460ac413b40c78aea0152031c38500a9011e25980c7008d01865a691c71595011e02389ef1b4e245c955404780c2011c0328326808f018425980cd05124aac143806500c63f5408092ab1b4e077c73186651302011c0cd88cc8203018417f806589260002030c06101320402030c68b03be4aac6d3811f0026207403184b310ea1a2c0ef8e0b016e018403184b300ca000434581df1c16051431e81191035019603184b303be19941cf8e0b1b4e262c4c08c730b0e01940958d1e83471994032419b8cca2ccc10a85a4830712bc0ad91cb14fa02bc5d686f50f0505ee2d784b1019905d629b853f0115020e8369077041e020a021c64b0085001e0038f2c82df001c0c14159800e337a0a2c0071cb9050e003890c827b001c96b4139800e32ea094c0071125046e0038cf6821b001c3d84103800e34fa080c0070d7d03d6003820081e3001c40840e3800e03d2068c00710a5033600392a4816f001c32e408b800e181a03dc2150e0901d67c9842e80c7001c345881080bb15ac031405383aa47da027c38900a9010e2cb816a807b11bc0b54039800e3ed2019c2151ce1008e16c8e9f05f6360a003c139000d003e58c89411531001e00786130bea17cc308802307f60f8c63581cd001e008c1fd8c6b000e314453682471879008e30986111b85008622b91c6801f008c0078021000e092c1248c3a8043008c0078021000e0514003824504763112010c00f004200cc10190508067001c32b828f03a2184c30880e28047003c5fc800717fa07dc0078bf9000e184c308865717ba0a3c07140218042008c60683f72239008e0108007004600cc1fb803c8067008c88e80428047008400786130c22273c6214021801e074401c83bf0042008c2948007009e00cc5fe8c0d180230141f6805d18060db411c8bfb0a76303c21c83b30e92014c2308c0a80a7001c5fe805302b22fdc271887880a7003c0cd8bf709c6046a019c021000e014c01c800700660fb401e40338046008401c804f000e0ffc019824518a900ce01983bf0a52001c1b682450476311429d8c6108720ecc3a686a911b230d443c84e308c23172027c0071812091462c40398042003c309861100aa013c01c858718f900e602a80070c2601d45fe8c01180a0a7402e83c118060e7c20c84290822301c5f884310072033413687db033606a45fb8fdd181501d602a80070792014e1228c56809f2fe461f83c91881008600780210c2618441f08586809738645e64043800e00f2011c00f000e012c30986110afd0086003804a801f04e40078c6300a6001c3098657043e12348c483a7085201b2007c0070c2618446288bff001e31ac2c3857f07c20fdc2948c6518ce008411f80048043001c62880d10cb2194432b88a7008631bc011843902862372007c00704963142003c021000e184c3088587000e003c04589cb1819003e04580070bea17cc007804f0f86303400a8fd8801f01d400780070be6040c6ad9099218606047e940758116001c02a86130c2202dc2c18101181a037c03d807518ee00541dc8c7b078232dc63e40b7809e02da071c665150502de04580070c26184470080b718e6303205bc0df1b79022e05b8007223a1e2c04540b7800e0154308911d004231ec1e4849918f9022e00380550c2211fc24c8c7507a231f2027c0072239008600386130c2231ca003c007001f003c0458021010e1ff491f4043809e2312017c6651235001e0218007005e0d6c086402f81c642e2003c043000e02dc1fd81650c220c0c436802f182e456c442823b211e0012017c611060615541df861307ee319c078898112c200bc3e78483042213e2078c6590ca2195c09e8143185642cc01140b78c220d6c05b40438cb203c402189ef13f1010e30882ff0c220354021812881e3047432c86510c22195c07882ff004503c630986111c91010e5ff8c370cb2194432b816f027e06cc01180f1008502de0ef8fcd117d001e00381390361001e0039099016e0d6c0ea810c816f001c84c8611130202dc32881750272006c1b281b902dd04e630882fe825330dc0d18bfe800f04a409c85f50be60b4c003817a827302dc062412982ea02de3088613016e037c07181cf05aa06b43328981150630cc5fc8139027e04a460f41d18c220bfc61e41cf81c6037c05b86110c260c0c63581cf130215b44bd41cf8c220c0c61b886d027e05bc094887a839b153c5f141b18ae631aa0bac6130bea17cc30890c305b605d40038be2835b184c9278485043d04e6309813f0272306414c8c2882df05bc61541a38cb2194432b813f0272008c0948c2a821b196430986510c22195c08e810c82f717cc2fc86510c220ac415682b3062e19e448d8beb18e105d63098611159d)) (q (ReplayFast.packedGroup 6 0x6b40d480d90e31023e07b809100421a14047822d041a38dc09e85ad050247ec6c8408f9e9a00843428023035a19343db901f0282378c14040858b5a0084011864d035a3d346a587ab01ca1a1418292530ba6155416187b504c632b414740218472008c0ce80ab035a19340488f4d0fa21edc3b4901f00422bcc836820f14c211c47648281070202a2010c023035a19340488f4d0c9e1ce40108085100a06c2042c02100460674172864d1e9a06b4048864f0e721f4439087b7203e1eec3af80ad010a44cc12780af038e072c0e082491ff641b4080874b017a044c084874f041e07cc16182770dba1b8436f828d02aa1c1c058808f04aa10148e040af835a008c3268f4d20e602160108091033a008c3268f4d035a132c3db901f010a22549ab8a04815b06b4011864d033a02440108f4d0996193c37587d10e420c34042889502e62812042c31f004606b4326809109963d343eb87810f761a6c07281c706920264042402180463d34048864d0996008425b8185037e06b43eb8781099e06743e887210f761a6c3af80e502d202b40a4830d1cd20d341a481950ba6023c07b858b238102b6257818c804306b42578023033a0b943268f4d0f761d7c0108ffb020a02b40a484a7080247040478190815b008c3268f4d035a02443db901f033a41b410787d10e421eec34d80e5061a39a418f834d049e19fc2d98b7b0ba6080c1618d98804306b425780910046067417284cb0c9a3d343e887210f6e407c3dd869b0ebe03947fd906d020a083c0108149061a39a418f834d049e19fc2d98b7b0ba60b0c1a48d99091e2252010c64d094e10048e08415011e0084741818a8157067407b80ab0502068c16240ab80463d340d68091099603dc05580ad172619341728ffb020a2bcc7a687bb0d361d7c44a8899037e06c425780af040616b40c681930452052404783491cd211b48e040af8c9a3d343db901f20da099406c40ad8c9a1edc3b4847100c63b22055c64d1e9a089c0638eb8815315e407b817f0159024600c81f680b7067407b81af050100d62d985b5015e19e2011c1170046078a015c64b01ed008e0cb8023003200aa011c0b505b20bec62981ad189e1eec34d805b006a02a4048802281534174054928f015602e42bc82351cc902d616180b5006d045e0d680f70c9609c40f582130c1e045c1238019248a1eec3b6869b191e0b441298281006a15842d680ad03c249f41368b7e822f09c40ee868504e607e431381170302135a139c1ad01ee09c40f5827300761a146f181e1050209bc3bf42738426192c0f0805302d709b40b54271835a03dc3258009003207dc0ce860f0fae1db413d91f303310436256810c82d304140b4802b04da471c2d185a10b3e123c14981e883f72d140fd8d9880eb01d422240a7814e37ba117c199045e099e2cb80f6845f095c004860d0fa21d0c3a987e3033a06cc088818f9ff6063c07b4017802e076a111c23d0222089200bc01703d9063e2f682e30bc60a440f74157896e129a06bcf5d00aa3d7a048c0910365031610881d281671ce41a840af8c4e02b204cc223096e28142674053839e04440f04035818e175a016c00901ad00ae0ff800981ee067400482810c96323a004c27100122a2c07b803502b612bc0468bef096e1a3426184e51016063c04c80c504b2055c18e831b005618142ff867505620aec2548401005a02b405982fb208e099c7a3400984e2023402384af02b602bc5d68cf5018a00244ca90f900a6181430182ed05d60c6c405827f095226741174271833a03dc00e803502b612bc5f7808d098e19c4337866d24ca0c6c18c824f04b218141718603018a12a404c840125522e6c0c88f07045e0414056820f05ea13ec957408d895e056c42d87c7094a0234300837d0b5a00ac664877d0a4907e6023800d0032170c08e80b305fe37ea09fc1f903ea09c407b409183a6024411c413985060bca09accaf1ca60acc7284133852a266a053cc9900aa37c200bc1d702220732006c0eb020a005c023868b03be12cc95580db19e204e4006842d13de029c52580130266019431e914d103a172a099c4b303be005c08292ab008e04e42168a4b01b6029c4f78ffd031a04d478d920501aa2e34099828107361584056413581b6309409c4133826a04fc0998cc70a1232fa09fcca90a1232c209ac105027e04d413985091c29005e26e801681b308341088202802f005c4cf400d86d202dc06c828900190b161458acc85830a0410a819c856b126438a864080ab0f1402a42b387920152156c3cf00a901ae035805485570f0c02a42a987a20152152c3c100a90a861d78054853b167c89a429b8032286a14bc11d17ad0a56283889c8527007414042918b3a48048f6428b8ad20152143ceaf0c7a3afa0c4c18900a9001e3118007081d0a0e17281e2823716bc08d415785da055a030c66500c1012e332804a8503199459940238cca008a050c66501410136332804c84fb1994519427b8cca329a13bc6651f2909be3328b5284db19945a7426b8cca3862134c6651c21099e3328b7c84c319944a4425f8cca228a12ec665216d095e33293808493199442142478cca2d0a11ec665174d08e63328b16845b199456142278cca2d9a112c6651405088e3328a14843319944e842178cca2aca109c665155508363328aca840b) (ReplayFast.packedGroup 6 0x6400083f726ca002431189bb066a006434480fd23020da203bc00900ee077c3448c390012000404183f700ee02040be92850bfa07540ef901109921a240a184a28103002404c84b500ee077c04040998012000404183f7250a01dc0ef83f91a6e1a248408c3900fe27fc216819116e6067c0674083801201dc0ef80c080ef0024344836900ee020c8a6408580123ac494240838012019403b80818d1230e203bc0090d120d941b482b1096a01dc9388081036a2622040c0090d120d941b482b100fe28c203bc00901060302039c00900d31a2409e400780ee2a540048a970c1a2a7c2cd864b00e6019454c800108de01a404080851f92001a042c009000211bc075849a800f002403b80730c462edc0038689030e019409e84af0f8e16c4251857d0c0232348f381928103002454f807300ca2a64000846f034e2a8a034c009152e020454f807312c2019454c800108de1a2404281a715b216b4034813d13b902160048073152e18340408a9f0c96019454c800108de2a6c7e480090c462edc344800100e6019430b80770afa1ed45f785ad04ea46ec2578353051e34346b04081952e2a7c004800108de0e2c228859b0c9648ea039c0090002258424a800d0102047404c863d00e64c2402dc06b00b501ce00480010102047424a800d12c201ac0398cb7193901ce004896100d6000404c863d0102047424a800d196e32941558c9f190201cc04240998012020408e8001092a00344b0809180d632dc64c408f80d63262040c0090002125403b8081229a0b3a042c28b1535020606380090002125425981150c7a262c0ef804712c201dc3448b8d16e61e7c40e914d103501de00480010d1201dc25a807f0102258424a81df1316020c31e81150ec6087c0638eb319b5020e00480cd012d020603b807f1446002403b89ff15360024032868900ee040c54f813b151d01fe197800880ef2a7c54b89d30012192c4b0800108de165c37b406981da2a8a02bc05715310186812800880b7031c65240539a4e17aa026c10f01c2088201bc0090aaa158401b9011009a11f40298adb00d22aba029c56100a62bcc05d8b7680a711f416881c91c4a1acc39884bb01c22f2a026c0090aaa031c2b590111fe600fc2378a9b0ad6013457980bb16e901360e48e250e62038458d40378012155454c85610ad6031c58c810f006e3fcc237803f0097010c5ea403f8012189432086531fe613fc71683db0a9e082488640379632043c0bc804317b100d600282d71f0a118c72d402f8cc63d0a016ccaf08ca342a015c005266600ac11f8d1108c2342a015cf3f08c23d0a011cd5b106d008667e82ad1e7900762ad892a802f343c7b580551ee5002e06184c8801306740058009003a008c016801700a60794017810d0041005e01181f704ce00ac307800b01ee005c0728685066200d45db84b701e5005e117802b005a008c30782670402477400b402d833203dc325800904ce06ac08881b28047008c01682570016003430782670ea61eec32787e30f321c7c0c781388047008c133803703da058406a40378c92002c0068267018a3242016c11b00410076004826704c2471a00bc009040609f48f9400980160024010875d050203dc0d7800b001200843ae802d0d0a03c40f280f7050209bc5144009803a00dc00b80090096078200ec037002e002413482670e320b0400e803f0097043c06a403f8096027c11e40378016005c0238009005f099c8e3806104d205aa00bc02d002e04fc005800d03c6099c235820301f2080200bc2691e9a099c026400b805e099c07b864b0016083404081b88017008c07b8077001600bc32581d1042e097c30682670c9e1c7c0ed935703fa08bc123400b84ce00bc02d8077002e067430680f70c96193c394871f049a1f8c01b803f0b6e002a01fd35703e9002e306864b0c9e1c7c08882f70f761e64375807f06460c940ec80ef02da041c1738d390bda00fc2c6836f0d26002c36f8707241a178c8de8ddd1c9d01fe30687df0bc603ba01bc0f7039a073c050822506463d54318866b029212b42008156802f03dc325802f045e00dc2db819b002e075a01bc0770c1a03dc117824d0f56099c01b85d280ef016c07b864b005e07b457981b1047a09ac03f822f04063d343d78077018e10f458c405b81ee016c579864b03da09ac03f822f04060b3401781b11e9a036413c407f95e6099c0f0825d05a206f40d0405b81ee01fc02d8267005e073c32580819cea035202dc08101ee07bc2db822f04ce074c325805a810301fc07b8267005e192c12381d1045e07f4040871301fe085a03fc267005e07bc3068f51203e01fc0e89357042d01fe13381a0805f00b4017405b859a01fa017c19d0506078c02d802f0106021449781d2810b183c0fe820b01ed020e102805b005e078c0ce8083069608e2041c4af0c35016e0ce802103c6193430782670fa2193c390871f00b6021404181fc810b078c235819c80b70674307826703c619343dd871101ee016c0e9825104223e9202dc021003a016a011c19900460354087804301ed008e0108541087a11fa010c19d033202440d680230c9a132c04780a905ca3d343a9877b0f6e1da407280210d0a11c42288a6117620a0404c86770cf616cc18f80f7010a082c10c40a9847a07a4111849a811f067406a8023011e))) (q (q (ReplayFast.packedGroup 6 0x22083c0010f7904060008ce481ff000489740fd80023ef207cc001213103de534800881e7000448740ef9b420022076c0010e45038e00089de81b3000449540d5800224a2068c0011061033e0008924819b00046b640cb9fbe0022063c00114f1031600085ba81834c3400440bfa4c2002205ec00122c502ee3238008816f3fcc00440b589260022058cfe1001102be3408008815b1a1c00440ab8c660022054c6250011029e0008af28147000419e40a180020b7a04fc00103cd02660008992812315ec0044089800225c2042c0011521020e0008af48103000416c407f8afa002203ec641001101ee322800880f3190c004407380022bf2034c00116ed019631c800880c7000467f4061891a0ef202dc001158d016600082f8801b00344f24053895e0e72023ce6312da0024319851501c5010e000806b006e344a019c029127a096c18b401b801211bc0c485550c7a0a1c66580551d590046000814f034900360068a9700022bcc58c860f100a1cc41268b1e801f00040048a9714ca15f42bd8b1b00e22c72006c00d00322c8a006ca97001200043078089163605c458e800d053e28f2006c0090d0e16b425580b6800f01ac36a8e248003002400080110066006c3448763001e003458c8637000e183c2378b0f00862b94326809f1e9e16cc58f84b723a216dc59140438066006c00680430b5a07fa021c00900d200ce00d800f00662c3c2d584ad00c100ce004800f001a2c642d08411023a018c003800108de03ac4f281c50146316c60e401b8036001c01982150ad6010c00380eb0245010e004859f001e0034344810316960162019c00f1635006e0078b0f001e2c6c004800f001a2c642d08007000211bc10a8719003625bc0218033099d010e004800f001a2c6400080110c6e12dc25d8bb7136900ce00380330ef5006e004856b000e0854008800d00021254007863d003604944508043196e0f7c6418cdb1dea213c2348efa8087003c450812505320024008800d0002125431e8cb707be320c5c6903f06b6213c0b18d32803700242b58007042a003400880010c7a006c14c8d73025a32dc6418cb9171a40fc1ad8162803700240068011000218f47189233025d003600480110036011c08e806500a601cc1cf800d000218f40638e03196e016c099401b801201940298073073e00340078011000218f410f8043018e006c0998ef080e70024032800d0032003c0038073136a031c03c895504220af42db89b080f3002400085ad01a101ce0048065001a0004008863d00e6011c2d68079023a016a039c00900ca00340078007018e01ac15c8a3c80a700243448cab00a5018e007897680a700240bd8065001a003c10f80c70086006c4bb404380f6001a01ec76b0f1a014a007c009000e1a2400786490c9a00f4006810f008604144b784af02b6040c0c681871305010e003800f007a192c4a3403d801217a42f3800723160002007c03d01d6018c00785ad00e5003e0218007007a043c153800f12ea25ec1c5807e801f00240218007007a043c0068111000211bc1a3800f127e1fd4503838b0ad608743bd87ab00f901fe0048007007a043c10a871912de15ac0318043000211bc289878f0eda046422c40638086001c01e810f001a018c0754077991e25ea031c00700c611ac03b406392ae254c031807783fe25ba031c0090022000431b80070c1e11bc04f8f4f0b66256c25b91d112bd010e0048007007a043c344804300c601dc3b180ea80ef002400680070d1201bc38c896f020601da031c063007901de6478a0680c701fc0754043800e043c2d18597008601fc4a3404380121a2447b87631cd500f601e80090b42165c2ca9025095a2c5201ec009000200f4003401b8012019400080110c7a374408e907f2542077c66d401180ee03ac041800900ee04740218df10002018c0488065010204942348df71a4a43e46da81f107fa0fcc891801b010a00446e34083801201dc08e86891b12366a021c0090002010c03b811d00c602441f383e5193237e412582431bca361400240638012018c22880430102001c000846f0d12020c22d87651f5a1dc415180050bc225f44c189791af212ec2988e0c8107002403b811d008600040328c811be20a844be406392ee002403b811d0102000404880651632018c6fb84bb1645018e004800100ee047404880651632020487c8db5038a01dc4f24043801238240408077000e183c000846f0d12020c10a8043001a286403181111422285c3ec4063801200042378b19034e2f0a021c009000e020c10a8e091a6e01dc02180630e0a04744d680bf011d018e0048007042a382469b80771d662c940bd839f162204740318dee8087002470480430ef61c5c3b38009000e000423782f3233e2c6a021c0091c124a1c2aa8081000e0004237868909b206fc1b482c301322c6c0218be881330024003860f0c92478c2ca9025095a33e2041c0070106048c0048083250e382469b808100ee04746e387e10f5a029c64c853900d637ec4e089be8107002494385551c1234dc03b8007000211bc006808316320444508859f009e203c7644083801238240408077000e026450c80cb0105026600492870aaa382403b800108de1a2425d8d41063e0d8c16187b30b3e281a041c0091c12020403b8007191e2862040c0092022) (ReplayFast.packedGroup 6 0xaa47af8f651ff202ac0ac400b800613bc26e801901461e2c0058f9f01a239347b184691ebd002e0018b73016a02b419c896d008e01440b780ef04663b2a001c017001602ec03f860b000610f451385550022192401092528017005c00f80030016155403f83fb043e00744e481510043007c0108003002219242dc811b189e478c2d18a7e803b000c00b800b00fe087c1fd801f1cc9002e02080170042032c03d85ff003a0eac230800b000a009c11584c9027e3ccc0dd8034804f007c0108003014a046c7a1400b8082007423084650042032c11a8a630016395200ec07b0bfe02c432980210006004406580290236009c11a82331a8a1ee43168ccf00163a6409e8f8d003a3dda013c029000a009c1208f76804f007c01080268053007c0108f3f0f72009e1bd8836802f005c03a401f8006020200bc0210776000c05d8081002e0d746dc8135008a119400b84e301760d746dc832b0006020401083bb02223cfa00bc0030102008400b801f0542046a00fc05d1e81005e01083bb1eea3dcc05680790bfa118c0a08e5109d6004e90284a48007007c0099205002e000c01080cb025a04bc01380fb018603e41de83190b9200140a6809301a9007e8388013802e004c01080030196007c0318005266600ac1de802d047e38e200fc029002e004c01080030196007c1de8027002a00bc05680bb00f201fc2ff848d023e1a5c78280d1062e399407380e9006500be00f8021077a00540138fcf002e0044065802f01f213247b780410022040408f832b1bda115c4bb402f803e00841de80170026000c015c8371cca01fc246401f80c2000c0108013006a499400b801f015a01e42ff831704b2048405680790bfe361c015401f80c2000c0108013006a001401c801701960104016802f1a4a132487c801f036e05dc0298093023100be0088095047e00ba030c0030042004c01a8005002e004406580f901ce235418b85ff00f202b402084c9005a01ec11d807f02a60a14019c0f90022032c46a801f062e18142ff80790ca619540568107099203d46f6811501d5005e00980210006032c00b80f91fa6037c08688d513de00cc0308035062e17fc175807900f6041c03f8e2680c300841bd40358022032c01c80d5029600d403f84b7157e036201cce4d1ebe11947b0403393de005c06f80f9019604340108fd300222b04902833f0256062c3f3801f01c602747b3401780260fec00b40298042050a00bc01700063d2a00bc0cb002e02c403d80bb0ca619542fe85fb1f96284c036882516c2128a00bc3fb002700840098075015a02ec03c85810bf616b40ae401380ea02b400980392299004e01083bb002e004c2c0851b00063992009c0bb00e9000e0148bdd00c2004c05480f700f2000c6cc4013805201845ee80870022032c1198d451ae21ee43168a630026366401980b100d2019c7c080451dca3d849149091042a01fc06c40698022032c7bc8f3f1dc63d7c9148245042a342c06c807f2121019e00880cb00ce48a40348edf16c6085404d909080d316e406a406788ca3962030c0f91aad00a65ee8207015203dc03c86530a9207ea00bc13b002d004600880cb005202ec5968471164500a6014807f0196028459d82dd1545004602080110aaa02ea008c02901963dfc0508b3b002200a405080cb1b0a3f4c0a482d680530044014914d01fa025a014cd5b00230044010c0a9016e024403c80ad00e90046065801100d200a41688f4100ba3cfc1bd802080bb0a941598f3d1f9633f2014c0290aaa032c0088adb00d201fc5f282d10b3e314c5ce40298196004405d8bdb008211c45e54011819600a4058807b0ca617ec008851f0a423f3c6b885c30295004606580290162194c008812700ba20da014c0bd00fe032c014805d80ce0172014c061019600a42e1809280c302f403f802907d2018473240bd8052031405c85810216053c732851b077604ea014c0bd1e8208cc01483bd14c638e2062c2350196031409c80dc818b032c0628067021601fc02ecaa3166a0174039410b8196415c4d0862e818b050c9998837012602f41f08021876e008205ec0cb0271024e0028095012614c496240118196087c09880108143024405b40758846010602080a901ee02dc03c80910ca619540508c2d00ea005c9998daf1e39028602080b70122356a022c1552665010606580411efa04fc0228f80813701fc0a340458196349400580a119ea16a44278f19018a026a020cc69019612dc0a281430082356c05e82b123422b6c6478be50216320a020c045008205566b88f1c8083051402282371e82046c536828d1b3201047f380b0808b3d0400293330c5e09040228fe71efd053e99986bd0c5d051606585c31f02053c7b982d70b7205147bf815501963e046b881471dca0854551415580fe0a820a7c1451efe1ee40a4c3bb077a01fc1f4848d203905160a18f810a5614b47b987b90009050e06585c2828312dc25580ad09e504fe00585c8827b3de43318f5e827704ec68582ad1ed104ee15282b31a1100de32a832c8003000401b41398002057a099c00114a10076000801c824b000417441238002051208dc001030500266d980088233000410d411784ea0022064c0c90011042e0858008822b00040b341138002405a088c001120504360008a72812f025c00441098536)) (q (ReplayFast.packedGroup 5 0x1c00480050152024403e8019007e003c00a8101001a00042b5897a801b31b46d2800c802b194c41b8bdd03f600540e480011d6a044c00b401993de00dc079400f800a0024003800308de021400780910112029c01f801a801f02246ad8445000601ac0078cb719fa03c41658122802f344c41b8f45048a40fc774400f80061954032898b008500160038005001e007400b80a7000611bc04481370109005e0038005001e007400b800308de34f44bb4017800e002c002800f003a005c4b08d210ef61d9c92f81051f3e03347954017800611bc00b897d003e00644c1401f800611bc00b897d0cbe007c06887ea803f25f415f801f1c0a25ea00fc65f12fa01fc41b85610b723f4c7c3401d800611bc54c8b19164e25e400e80e10fc636c2007c0070012003c54c8b19096e000c237897900ae00c41eb8211042a00ec51f808d00950076001805715322c642378031042a2cb408b804a801f12dc25d8003000a11bc00780a7010a01cc044811700371c34087803d0105003e002800f12c2260c4be8019822e01c44bd400f8006003c23781c9002e0062007c00f164500665518117017e030454d831f0b660b441a7829c802f072495f82b7009a1dbc12280b2800b001c2228017001600240038003000a040c15f8018800b0024003800b000a41ac11a400580060014078801980ca008a002c0050146000c2378081029a2e0c41b8e65019e160481e851b07720b2c0648f3f00aa3cf200bc009000e042405780e5089a02e407f896a802b087c03781111da500260038015001201fc04f811d007e03ac6fc8db50ac2046200ac011002a001c001809f023a03ac6da8c23023203b42ad8df907fa07c40064015800e000c00a8065023a03ac04f8df900b636d200ac0a900fa0244008c007001312540014007815a0064004801101de0a5c003800d80ee2582003c003001204740088015016a02b4077846f001a005c6f7804f13ce020c0e18006802f000c05a8eab011d005600480ea8023000c6408003001203ac08e8d9b1be2137479a400b996e000a004c003196e000c05a80ad001600240088015056a0afc07e8836802b002400180b5015a1464094839e8023002400184b302ca02d400c84dd09de03f400a8011002e006c06383f116e61e7c707401b800613bc00484b3016a064c06d8c24802f035c68340159ff2005492080490325004618f8003016a006400d8cb3002201ac00b8f3f1eea017c06984bf0131005e02a8f3d1eda10dc0694011995e34442348d0a8017000c05a801909ba13bc005801101a201ac7cf88e9195e49042348ff91a15004600c80a3000602d46838f5d00aa) (q (ReplayFast.packedGroup 2 0x465180fb0156022c00580f90a2e3992002c0011946001432a8db900250016000812f025a01f405480c3004a08c400580f9106d00060038009000a02a40008011012200fc03e80190caa0034007883710d204041429282801f194c5ee81fb055e41f4092400d8102087c51681331da500060018007092a) (ReplayFast.packedGroup 1 0x590002328c097812d0186009407d8005000605d41184003800204bc09680050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29113 : (runProg 6 (evenMask 217) (s29113,get4 s29113 0) p29113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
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
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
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
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h43 h46 h56 h64 h76 h84 h90 h91 h94 h103 h104 h106 h107 h109 h117 h120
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
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29113 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3986 u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5000,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z7149,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4298 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R Z5299 u117 117),Z1109,Z1109⟩,⟨(R u43 Z2251 43),Z6717,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3291 126),Z7337,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4564 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5444 u27 27) u91 91) u106 106),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u121 Z2541 121),Z6835,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,(R Z7578 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z687,(R (R (R Z4811 u27 27) u76 76) u91 91),Z687,Z687⟩,⟨Z1712,Z5657,Z1712,Z1712⟩,⟨(R (R Z2715 u84 84) u120 120),Z6978,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3762,(R Z7765 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4035 u76 76) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z5056,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1956,(R Z6130 u28 28),Z1956,Z1956⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7198,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z293,(R (R (R Z4332 u27 27) u91 91) u106 106),Z293,Z293⟩,⟨(R u7 Z1141 7),(R (R (R Z5325 u27 27) u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u109 Z2336 109),Z6744,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3351,Z7427,Z3351,Z3351⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4676,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1555,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1555,Z1555⟩,⟨Z2608,Z6863,Z2608,Z2608⟩,⟨Z3589,Z7615,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R Z4848 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u106 106),(R Z5704 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7049,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3808,Z7849,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4107 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z977 20),(R (R Z5216 u27 27) u91 91),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z2071 104),Z6386,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3119,Z7234,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z328 71),Z4379,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1177,(R (R Z5369 u90 90) u117 117),Z1177,Z1177⟩,⟨(R u109 Z2430 109),Z6780,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3390,Z7472,Z3390,Z3390⟩⟩,⟨⟨Z559,(R Z4744 u76 76),Z559,Z559⟩,⟨Z1603,(R (R Z5508 u27 27) u91 91),Z1603,Z1603⟩,⟨Z2649,Z6889,Z2649,Z2649⟩,⟨Z3635,(R Z7693 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z768,(R Z4893 u76 76),Z768,Z768⟩,⟨Z1820,(R Z5774 u106 106),Z1820,Z1820⟩,⟨Z2869,Z7082,Z2869,Z2869⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4254 u27 27) u90 90) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5254 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u43 Z2194 43),Z6530,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3230,Z7265,Z3230,Z3230⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4447,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5417 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u104 Z2488 104),Z6807,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3447,(R Z7523 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1652,Z5592,Z1652,Z1652⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6922 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3677,(R Z7737 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z804,(R (R Z4953 u27 27) u91 91),Z804,Z804⟩,⟨(R u104 Z1850 104),(R Z5853 u117 117),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2940 57),Z7107,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3994 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5016 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z6014,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7156,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R Z5308 u117 117),Z1118,Z1118⟩,⟨Z2255,(R Z6721 u28 28),Z2255,Z2255⟩,⟨(R u126 Z3303 126),(R Z7401 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z450,(R (R Z4575 u106 106) u117 117),Z450,Z450⟩,⟨Z1464,(R (R (R Z5450 u27 27) u91 91) u117 117),Z1464,Z1464⟩,⟨Z2576,(R Z6840 u28 28),Z2576,Z2576⟩,⟨Z3525,(R Z7588 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z696,(R Z4826 u76 76),Z696,Z696⟩,⟨Z1726,(R (R Z5668 u106 106) u117 117),Z1726,Z1726⟩,⟨Z2729,Z6990,Z2729,Z2729⟩,⟨Z3776,Z7773,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4059 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z918 20),(R Z5197 u90 90),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u104 Z1963 104),Z6178,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3071,Z7204,Z3071,Z3071⟩⟩,⟨⟨Z297,(R (R Z4350 u27 27) u91 91),Z297,Z297⟩,⟨(R u7 Z1148 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6750,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3359,Z7440,Z3359,Z3359⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4696 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1577,(R (R (R Z5490 u27 27) u91 91) u117 117),Z1577,Z1577⟩,⟨Z2613,Z6868,Z2613,Z2613⟩,⟨Z3596,Z7629,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),(R Z4857 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u106 106),Z5732,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 Z2792 62),Z7053,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4190 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z986 20),(R (R Z5221 u27 27) u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R u104 (R Z2079 u103 103) 104) u120 120),(R Z6410 u28 28),(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R u104 (R Z2079 u103 103) 104) u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7245,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4399,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1193 20),(R (R Z5377 u90 90) u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2452 u103 103) u107 107),Z6786,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3420,Z7494,Z3420,Z3420⟩⟩,⟨⟨Z599,(R Z4749 u76 76),Z599,Z599⟩,⟨Z1614,Z5540,Z1614,Z1614⟩,⟨Z2660,Z6893,Z2660,Z2660⟩,⟨Z3645,Z7705,Z3645,Z3645⟩⟩,⟨⟨Z777,(R Z4921 u90 90),Z777,Z777⟩,⟨Z1827,(R (R Z5779 u106 106) u117 117),Z1827,Z1827⟩,⟨(R (R Z2876 u103 103) u120 120),Z7086,(R (R Z2876 u103 103) u120 120),(R (R Z2876 u103 103) u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4260 u90 90),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1079,(R Z5264 u117 117),Z1079,Z1079⟩,⟨(R u43 Z2207 43),(R Z6555 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R Z3234 u64 64),Z7275,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z387,Z4466,Z387,Z387⟩,⟨(R u57 Z1245 57),(R (R Z5425 u27 27) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2493,Z6812,Z2493,Z2493⟩,⟨Z3456,(R Z7529 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z654,(R (R Z4794 u76 76) u90 90),Z654,Z654⟩,⟨(R Z1658 u94 94),(R (R Z5613 u106 106) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u56 Z2678 56),Z6928,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3710,(R Z7741 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z808,(R (R Z4961 u27 27) u91 91),Z808,Z808⟩,⟨Z1854,(R Z5859 u117 117),Z1854,Z1854⟩,⟨(R u57 Z2944 57),Z7124,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4010 u76 76) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z875 20),Z5036,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7169,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z267,(R (R Z4315 u27 27) u91 91),Z267,Z267⟩,⟨(R Z1126 u94 94),(R (R (R Z5314 u27 27) u90 90) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2268,Z6733,Z2268,Z2268⟩,⟨Z3321,Z7407,Z3321,Z3321⟩⟩,⟨⟨Z459,(R Z4587 u106 106),Z459,Z459⟩,⟨(R Z1472 u30 30),(R (R Z5458 u27 27) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2585,(R Z6845 u28 28),Z2585,Z2585⟩,⟨Z3531,(R Z7593 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z703 u94 94),(R Z4836 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1735,(R Z5689 u117 117),Z1735,Z1735⟩,⟨Z2743,Z7038,Z2743,Z2743⟩,⟨Z3783,Z7799,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4068,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z5204 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z6247,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7213,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4355 u27 27) u91 91) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z5348 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2388 126),Z6756,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,(R Z7449 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4719 u117 117),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1583,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1583,Z1583⟩,⟨Z2632,Z6880,Z2632,Z2632⟩,⟨Z3615,Z7639,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u43 Z1779 43),(R Z5739 u117 117),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7069,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,Z5240,Z1032,Z1032⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6494 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 Z3200 126),(R Z7250 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4416,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5399 u90 90) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2476 u40 40) u46 46),Z6794,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3428,Z7508,Z3428,Z3428⟩⟩,⟨⟨Z626,(R Z4771 u76 76),Z626,Z626⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5572,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2664,Z6898,Z2664,Z2664⟩,⟨Z3656,Z7715,Z3656,Z3656⟩⟩,⟨⟨Z783,Z4935,Z783,Z783⟩,⟨Z1834,(R Z5788 u106 106),Z1834,Z1834⟩,⟨(R (R u56 Z2900 56) u64 64),Z7093,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4274 u90 90) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1098 u30 30),(R Z5272 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u43 Z2243 43),Z6598,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3247,Z7289,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z415 65),Z4490,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5431 u27 27) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u104 Z2500 104),Z6817,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3471,Z7544,Z3471,Z3471⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4800 u27 27) u76 76) u91 91),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1672 1),(R Z5634 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2683 56),Z6939,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3716,(R Z7748 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z814 1),Z4977,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1858,Z5954,Z1858,Z1858⟩,⟨(R u57 Z2948 57),(R Z7130 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4023 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z5046,Z897,Z897⟩,⟨(R u104 Z1951 104),Z6102,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3020 57),Z7191,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,(R (R Z4322 u27 27) u91 91),Z287,Z287⟩,⟨(R u7 Z1132 7),(R (R (R Z5320 u27 27) u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6738 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3328,Z7415,Z3328,Z3328⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4667,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5466 u27 27) u91 91) u106 106),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2598,Z6856,Z2598,Z2598⟩,⟨Z3566,Z7605,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),(R Z4842 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,Z5696,Z1750,Z1750⟩,⟨(R u62 Z2777 62),Z7042,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3801,Z7827,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4083 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z971 20),(R (R Z5209 u27 27) u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1996 7),Z6350,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3114,Z7220,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4364 u27 27) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R Z5353 u90 90) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2406 43),Z6762,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3384,Z7454,Z3384,Z3384⟩⟩,⟨⟨Z551,(R (R (R Z4736 u27 27) u76 76) u91 91),Z551,Z551⟩,⟨Z1595,(R (R Z5501 u27 27) u91 91),Z1595,Z1595⟩,⟨Z2645,Z6885,Z2645,Z2645⟩,⟨Z3619,Z7674,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z748 71),(R Z4884 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1815 u107 107),(R Z5768 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2830 56),Z7075,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z5245,Z1051,Z1051⟩,⟨(R Z2157 u46 46),Z6518,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3205 126),(R Z7256 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4430 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5407 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6802,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3441,Z7518,Z3441,Z3441⟩⟩,⟨⟨(R u109 Z632 109),(R Z4778 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1642,(R Z5583 u117 117),Z1642,Z1642⟩,⟨Z2668,Z6905,Z2668,Z2668⟩,⟨Z3670,Z7729,Z3670,Z3670⟩⟩,⟨⟨Z794,(R Z4947 u90 90),Z794,Z794⟩,⟨(R u104 Z1845 104),(R Z5843 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2933 57),Z7100,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4288 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1102 u30 30),(R Z5294 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u43 Z2247 43),Z6638,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3259 u125 125),Z7303,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4531,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5439 u27 27) u91 91) u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2512 57),Z6825,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z7563,Z3503,Z3503⟩⟩,⟨⟨Z679,(R (R (R Z4806 u27 27) u76 76) u91 91),Z679,Z679⟩,⟨(R u65 Z1700 65),(R Z5648 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2695,Z6960,Z2695,Z2695⟩,⟨Z3756,(R Z7753 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z827 1),Z4986,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1862 104),Z5974,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2953 121),(R Z7135 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3988 u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5010,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,Z5998,Z1874,Z1874⟩,⟨(R u121 Z2962 121),Z7150,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4299 u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,Z5301,Z1112,Z1112⟩,⟨(R u43 Z2252 43),Z6718,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3293 126),(R Z7360 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z436,(R Z4566 u106 106),Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5447 u27 27) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),Z6837,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z7581,Z3519,Z3519⟩⟩,⟨⟨Z689,(R (R (R Z4812 u27 27) u76 76) u91 91),Z689,Z689⟩,⟨Z1713,Z5661,Z1713,Z1713⟩,⟨(R Z2716 u84 84),(R Z6982 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3763,(R Z7766 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4042 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5193 u27 27) u90 90) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,(R Z6131 u28 28),Z1957,Z1957⟩,⟨(R u121 Z3045 121),Z7200,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z294,(R (R Z4342 u27 27) u91 91),Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R (R Z5326 u27 27) u90 90) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6745,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3352,(R Z7434 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4679 u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1557,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1557,Z1557⟩,⟨Z2610,Z6865,Z2610,Z2610⟩,⟨Z3591,Z7616,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4849 u76 76) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,(R Z5710 u106 106),Z1761,Z1761⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7050,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3809,Z7852,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4113,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z980 20),(R (R Z5217 u27 27) u91 91),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z2074 104),Z6394,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3120,(R Z7238 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z330 71),(R Z4382 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5371 u90 90),Z1182,Z1182⟩,⟨(R u109 Z2431 109),Z6782,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3412,Z7483,Z3412,Z3412⟩⟩,⟨⟨Z561,(R Z4745 u76 76),Z561,Z561⟩,⟨(R Z1604 u91 91),Z5519,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2651,Z6890,Z2651,Z2651⟩,⟨Z3641,(R Z7694 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z770,(R (R Z4894 u76 76) u117 117),Z770,Z770⟩,⟨Z1821,(R (R Z5775 u106 106) u117 117),Z1821,Z1821⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),Z7083,(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4255 u27 27) u90 90) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1075 u117 117),Z5257,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u43 Z2196 43),(R Z6538 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3231,Z7268,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z368 71),(R Z4455 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R (R Z5419 u27 27) u91 91),Z1235,Z1235⟩,⟨(R u104 Z2489 104),(R Z6808 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3452,(R Z7524 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z646,(R (R Z4787 u76 76) u90 90),Z646,Z646⟩,⟨(R Z1654 u94 94),Z5597,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u20 Z2675 20),Z6923,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3679,(R Z7738 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4954 u27 27) u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1851 104),Z5855,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2941 57),Z7114,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3996 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5017 u106 106) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u45 45),Z6018,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7159,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4310 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R Z5309 u117 117),Z1121,Z1121⟩,⟨Z2257,Z6727,Z2257,Z2257⟩,⟨(R u126 Z3306 126),Z7403,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z452,(R Z4582 u106 106),Z452,Z452⟩,⟨(R Z1469 u30 30),(R (R Z5452 u27 27) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2581,(R Z6841 u28 28),Z2581,Z2581⟩,⟨Z3527,(R Z7589 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4828 u76 76) u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1729,(R Z5670 u106 106),Z1729,Z1729⟩,⟨Z2735,(R Z6994 u28 28),Z2735,Z2735⟩,⟨Z3778,Z7778,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4060 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z943 u27 27),(R (R Z5198 u90 90) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1965 104),(R Z6194 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z3092 u64 64),(R Z7205 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z298,(R (R Z4351 u27 27) u91 91),Z298,Z298⟩,⟨(R u7 Z1149 7),(R Z5338 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6751,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3372,Z7442,Z3372,Z3372⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4704,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1578 u27 27),(R (R Z5492 u27 27) u91 91),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2619,Z6870,Z2619,Z2619⟩,⟨Z3606,Z7630,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4861 u76 76) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z5733,Z1765,Z1765⟩,⟨(R u126 Z2815 126),Z7056,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4191 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z989 20),Z5229,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z6411 u28 28),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7246,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4407 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5380 u90 90) u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2454,Z6789,Z2454,Z2454⟩,⟨Z3424,Z7497,Z3424,Z3424⟩⟩,⟨⟨Z620,(R Z4750 u76 76),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5547 u106 106) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2661,Z6894,Z2661,Z2661⟩,⟨Z3649,Z7708,Z3649,Z3649⟩⟩,⟨⟨Z778,(R Z4927 u106 106),Z778,Z778⟩,⟨Z1828,(R Z5782 u106 106),Z1828,Z1828⟩,⟨(R (R Z2877 u103 103) u117 117),Z7088,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4263 u90 90),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨(R u43 Z2210 43),(R Z6562 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3235 u64 64),Z7279,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4467,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z5426 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2495 104),Z6814,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3458,(R Z7530 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z657,(R (R Z4797 u76 76) u90 90),Z657,Z657⟩,⟨Z1659,(R Z5615 u106 106),Z1659,Z1659⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6932,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3712,(R Z7744 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4962 u27 27) u91 91) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u104 Z1855 104),(R Z5864 u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z2945 57),Z7126,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4011 u76 76) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z877 20),Z5037,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1931,Z6031,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7170,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z268,(R (R Z4316 u27 27) u91 91),Z268,Z268⟩,⟨(R Z1127 u94 94),(R (R (R Z5315 u27 27) u90 90) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2285,Z6734,Z2285,Z2285⟩,⟨Z3323,Z7409,Z3323,Z3323⟩⟩,⟨⟨Z460,(R Z4658 u117 117),Z460,Z460⟩,⟨Z1484,(R (R Z5459 u27 27) u91 91),Z1484,Z1484⟩,⟨Z2586,(R Z6846 u28 28),Z2586,Z2586⟩,⟨Z3534,(R Z7594 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z704 u94 94),(R Z4837 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1736,Z5691,Z1736,Z1736⟩,⟨Z2744,Z7039,Z2744,Z2744⟩,⟨Z3786,Z7801,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4071,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5206 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1992 7),Z6294,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3105,Z7216,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4356 u27 27) u91 91) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5350 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2390 126),Z6757,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3378,(R Z7450 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z547,Z4730,Z547,Z547⟩,⟨Z1588,(R (R Z5497 u27 27) u91 91),Z1588,Z1588⟩,⟨Z2634,Z6881,Z2634,Z2634⟩,⟨Z3616,(R Z7645 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4866 u76 76) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z5741,Z1788,Z1788⟩,⟨Z2825,Z7070,Z2825,Z2825⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4214 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5241,Z1044,Z1044⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6495 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 Z3201 126),(R Z7253 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4419,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R Z5401 u90 90),Z1210,Z1210⟩,⟨(R (R Z2477 u46 46) u64 64),Z6795,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3433,(R Z7512 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z628,(R Z4773 u76 76),Z628,Z628⟩,⟨Z1637,Z5575,Z1637,Z1637⟩,⟨Z2665,Z6899,Z2665,Z2665⟩,⟨Z3661,Z7716,Z3661,Z3661⟩⟩,⟨⟨Z784,(R (R (R Z4937 u27 27) u90 90) u91 91),Z784,Z784⟩,⟨Z1838,Z5838,Z1838,Z1838⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z7096,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,Z3874⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4275 u90 90) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1099,(R (R Z5273 u106 106) u117 117),Z1099,Z1099⟩,⟨(R u43 Z2244 43),Z6602,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3256,Z7295,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5433 u27 27) u91 91) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2503,Z6818,Z2503,Z2503⟩,⟨Z3472,Z7548,Z3472,Z3472⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4801 u27 27) u76 76) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5637,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6942,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3719,(R Z7750 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z817 1),Z4979,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,Z5958,Z1859,Z1859⟩,⟨(R u121 Z2949 121),(R Z7131 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z5047 u117 117),Z909,Z909⟩,⟨(R u104 Z1952 104),Z6107,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7192 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z288,(R (R Z4327 u27 27) u91 91),Z288,Z288⟩,⟨(R u7 Z1135 7),(R (R (R Z5321 u27 27) u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6739,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3335,Z7416,Z3335,Z3335⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4668,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5467 u27 27) u91 91) u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2602,Z6859,Z2602,Z2602⟩,⟨Z3568,Z7608,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),(R Z4843 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R Z5698 u117 117),Z1754,Z1754⟩,⟨(R u62 Z2780 62),(R Z7043 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3803,Z7828,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4084 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R (R Z5210 u27 27) u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),Z6358,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3115,Z7223,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4366 u27 27) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5356 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2407 43),Z6766,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3385,Z7461,Z3385,Z3385⟩⟩,⟨⟨Z553,(R Z4738 u76 76),Z553,Z553⟩,⟨(R Z1600 u91 91),(R (R Z5502 u27 27) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2646,Z6886,Z2646,Z2646⟩,⟨Z3620,(R Z7688 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z749 71),(R Z4887 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5770 u106 106) u117 117),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2836,Z7076,Z2836,Z2836⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z5246,Z1054,Z1054⟩,⟨(R Z2159 u46 46),Z6519,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3207 126),Z7258,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4432 u106 106),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5411 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u104 Z2482 104),Z6804,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3443,Z7520,Z3443,Z3443⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4780 u76 76) u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1649,Z5586,Z1649,Z1649⟩,⟨(R u20 Z2670 20),Z6906,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3671,Z7732,Z3671,Z3671⟩⟩,⟨⟨Z798,(R Z4950 u90 90),Z798,Z798⟩,⟨Z1846,Z5846,Z1846,Z1846⟩,⟨(R u57 Z2935 57),Z7103,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4290 u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨(R u43 Z2248 43),Z6646,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3260 u125 125),Z7316,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4539 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5441 u27 27) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2518 57),Z6828,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z7564,Z3505,Z3505⟩⟩,⟨⟨Z680,(R (R (R Z4807 u27 27) u76 76) u91 91),Z680,Z680⟩,⟨(R u65 Z1701 65),(R Z5649 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2700,(R Z6961 u28 28),Z2700,Z2700⟩,⟨Z3759,(R Z7757 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z840 65),(R Z4987 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1863 104),Z5978,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2955 121),(R Z7136 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3990 u27 27) u76 76) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R Z5014 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1883,Z6002,Z1883,Z1883⟩,⟨(R u121 Z2963 121),Z7154,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4300 u90 90) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5302,Z1114,Z1114⟩,⟨Z2253,Z6719,Z2253,Z2253⟩,⟨(R u126 Z3294 126),Z7398,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z440,(R Z4567 u106 106),Z440,Z440⟩,⟨Z1447,(R (R Z5448 u27 27) u91 91),Z1447,Z1447⟩,⟨(R Z2556 u117 117),Z6838,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3521,Z7584,Z3521,Z3521⟩⟩,⟨⟨Z691,(R Z4819 u76 76),Z691,Z691⟩,⟨Z1723,(R Z5665 u106 106),Z1723,Z1723⟩,⟨(R (R Z2717 u84 84) u120 120),Z6984,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3764,(R Z7767 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4046 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),(R Z5194 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1961 104),Z6138,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z3046 121),Z7202,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z295,(R (R Z4343 u27 27) u91 91),Z295,Z295⟩,⟨(R u7 Z1145 7),(R Z5328 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6746,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3353,Z7436,Z3353,Z3353⟩⟩,⟨⟨Z493,Z4688,Z493,Z493⟩,⟨Z1562,(R (R Z5488 u27 27) u91 91),Z1562,Z1562⟩,⟨Z2611,Z6866,Z2611,Z2611⟩,⟨Z3594,Z7619,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z722 7),(R Z4852 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u106 106),(R (R Z5713 u106 106) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 Z2789 62),Z7051,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z982 20),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),Z6406,(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨Z3121,Z7241,Z3121,Z3121⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4384 u106 106),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u20 Z1187 20),(R (R Z5375 u90 90) u106 106),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2437,(R Z6783 u28 28),Z2437,Z2437⟩,⟨Z3413,Z7490,Z3413,Z3413⟩⟩,⟨⟨Z564,(R Z4746 u76 76),Z564,Z564⟩,⟨(R Z1605 u91 91),Z5526,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2656,(R Z6891 u28 28),Z2656,Z2656⟩,⟨Z3642,(R Z7695 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z771,(R Z4897 u76 76),Z771,Z771⟩,⟨Z1822,(R Z5777 u106 106),Z1822,Z1822⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z7084,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4256 u27 27) u90 90) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,Z5261,Z1076,Z1076⟩,⟨(R u43 Z2198 43),(R Z6542 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R Z3232 u64 64),Z7269,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4462,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1242 57),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2490,Z6809,Z2490,Z2490⟩,⟨Z3454,(R Z7527 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z652,(R (R Z4792 u76 76) u90 90),Z652,Z652⟩,⟨(R Z1655 u94 94),(R Z5604 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u20 Z2676 20),Z6925,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3707,(R Z7739 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4956 u27 27) u91 91) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1852,Z5856,Z1852,Z1852⟩,⟨(R u57 Z2942 57),(R Z7118 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4000 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z5019 u106 106),Z859,Z859⟩,⟨(R u109 Z1902 109),Z6022,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7167,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),Z5312,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2258,Z6729,Z2258,Z2258⟩,⟨(R Z3315 u120 120),Z7404,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z453,(R Z4584 u106 106),Z453,Z453⟩,⟨(R Z1470 u30 30),(R (R Z5453 u27 27) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2582,(R Z6842 u28 28),Z2582,Z2582⟩,⟨Z3528,(R Z7590 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z701 u94 94),(R Z4832 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1730,(R Z5671 u106 106),Z1730,Z1730⟩,⟨Z2740,(R Z6999 u28 28),Z2740,Z2740⟩,⟨Z3780,Z7779,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4062 u27 27) u91 91),Z35,Z35⟩,⟨Z956,(R Z5201 u90 90),Z956,Z956⟩,⟨(R u104 Z1966 104),Z6202,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7207,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4352 u27 27) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5340 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6753,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3373,(R Z7445 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4715 u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1581,(R (R Z5493 u27 27) u91 91),Z1581,Z1581⟩,⟨Z2620,Z6878,Z2620,Z2620⟩,⟨Z3611,Z7631,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4862 u76 76) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u43 Z1770 43),(R Z5734 u117 117),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u126 Z2816 126),(R Z7058 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4195 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5233,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),Z6422,(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7248 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4408 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),(R (R Z5381 u90 90) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2461,Z6791,Z2461,Z2461⟩,⟨Z3425,Z7499,Z3425,Z3425⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4768 u76 76) u90 90),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5549 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2662,Z6895,Z2662,Z2662⟩,⟨Z3651,Z7709,Z3651,Z3651⟩⟩,⟨⟨Z779,Z4931,Z779,Z779⟩,⟨Z1832,(R (R Z5784 u106 106) u117 117),Z1832,Z1832⟩,⟨(R u56 Z2885 56),Z7091,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3866⟩⟩,⟨⟨⟨Z163,(R Z4264 u90 90),Z163,Z163⟩,⟨Z1088,(R Z5270 u106 106),Z1088,Z1088⟩,⟨(R u43 Z2212 43),(R Z6563 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3243,Z7287,Z3243,Z3243⟩⟩,⟨⟨(R u1 Z392 1),(R Z4473 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2497 104),Z6815,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3469,Z7535,Z3469,Z3469⟩⟩,⟨⟨Z663,(R (R Z4798 u76 76) u90 90),Z663,Z663⟩,⟨(R u1 Z1663 1),Z5632,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2681 20),Z6934,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3713,(R Z7745 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4964 u27 27) u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1856 104),Z5868,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u57 Z2946 57),(R Z7128 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4012 u76 76) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z879 20),Z5040,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6039,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z3018,Z7188,Z3018,Z3018⟩⟩,⟨⟨Z269,(R (R Z4318 u27 27) u91 91),Z269,Z269⟩,⟨(R Z1128 u94 94),(R (R (R Z5316 u27 27) u90 90) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6735,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3325,Z7412,Z3325,Z3325⟩⟩,⟨⟨Z461,(R Z4659 u117 117),Z461,Z461⟩,⟨Z1487,(R (R (R Z5460 u27 27) u91 91) u117 117),Z1487,Z1487⟩,⟨Z2589,(R Z6847 u28 28),Z2589,Z2589⟩,⟨Z3563,(R Z7595 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z705,(R Z4838 u76 76),Z705,Z705⟩,⟨Z1741,Z5693,Z1741,Z1741⟩,⟨Z2772,Z7040,Z2772,Z2772⟩,⟨Z3787,Z7812,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4079,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5207 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1993 7),Z6306,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3106,(R Z7217 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4362 u27 27) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5351 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2394 126),Z6760,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,(R Z7451 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z548,Z4731,Z548,Z548⟩,⟨Z1589,(R (R Z5498 u27 27) u91 91),Z1589,Z1589⟩,⟨Z2635,Z6883,Z2635,Z2635⟩,⟨Z3617,(R Z7650 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4867 u76 76) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5748 u117 117),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u56 Z2826 56),(R Z7072 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3832⟩⟩,⟨⟨⟨Z88,Z4227,Z88,Z88⟩,⟨Z1046,Z5242,Z1046,Z1046⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6502,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 Z3202 126),(R Z7254 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4422,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R Z5402 u90 90),Z1222,Z1222⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6796 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3434,Z7514,Z3434,Z3434⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4774 u76 76) u106 106),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1638,Z5576,Z1638,Z1638⟩,⟨Z2666,Z6900,Z2666,Z2666⟩,⟨Z3663,Z7719,Z3663,Z3663⟩⟩,⟨⟨Z787,(R Z4940 u90 90),Z787,Z787⟩,⟨(R Z1839 u40 40),(R Z5839 u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z7097 u28 28),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4276 u90 90) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1100 u30 30),(R Z5275 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u43 Z2245 43),Z6614,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3257,(R Z7297 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),(R Z4498 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R (R Z5437 u27 27) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2507,(R Z6819 u28 28),Z2507,Z2507⟩,⟨Z3500,Z7550,Z3500,Z3500⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4802 u27 27) u76 76) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5642,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6945,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3722,(R Z7751 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z823 1),(R Z4981 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,Z5962,Z1860,Z1860⟩,⟨(R u121 Z2951 121),(R Z7133 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4026 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5052 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1953 104),Z6111,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3029 57),Z7194,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z291,(R (R (R Z4330 u27 27) u91 91) u106 106),Z291,Z291⟩,⟨(R u7 Z1137 7),(R (R (R Z5322 u27 27) u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6740,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3337,Z7419,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4670,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5468 u27 27) u91 91) u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2605,Z6860,Z2605,Z2605⟩,⟨Z3569,Z7609,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4845 u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,Z5700,Z1757,Z1757⟩,⟨(R u62 Z2781 62),Z7046,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3805,Z7830,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z974 20),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z2067 104),(R Z6362 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3117,Z7225,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z325 71),Z4371,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5357 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2408 43),Z6768,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3386,Z7466,Z3386,Z3386⟩⟩,⟨⟨Z555,(R Z4739 u76 76),Z555,Z555⟩,⟨(R Z1601 u91 91),(R (R (R Z5504 u27 27) u91 91) u117 117),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2647,Z6887,Z2647,Z2647⟩,⟨Z3632,(R Z7689 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z751 71),(R Z4889 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5772 u106 106),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2842,Z7078,Z2842,Z2842⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4248,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),Z5247,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2161 u46 46),Z6522,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7261,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4442,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1232 u120 120),(R (R Z5413 u90 90) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u104 Z2485 104),Z6805,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3445,Z7521,Z3445,Z3445⟩⟩,⟨⟨Z637,(R Z4782 u76 76),Z637,Z637⟩,⟨Z1650,Z5587,Z1650,Z1650⟩,⟨(R u56 Z2671 56),Z6909,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3674,(R Z7733 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z799,(R Z4951 u90 90),Z799,Z799⟩,⟨Z1847,(R Z5848 u117 117),Z1847,Z1847⟩,⟨(R u57 Z2938 57),Z7104,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3879⟩⟩,⟨⟨⟨Z194,(R Z4291 u90 90),Z194,Z194⟩,⟨Z1105,Z5297,Z1105,Z1105⟩,⟨(R u43 Z2249 43),Z6694,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3261 u125 125),(R Z7322 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4551,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5442 u27 27) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u57 Z2521 57),(R Z6829 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3509,Z7566,Z3509,Z3509⟩⟩,⟨⟨Z682,(R (R (R Z4808 u27 27) u76 76) u91 91),Z682,Z682⟩,⟨(R u65 Z1703 65),Z5652,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2706,Z6969,Z2706,Z2706⟩,⟨Z3760,(R Z7763 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z843 65),Z4989,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1864,Z5986,Z1864,Z1864⟩,⟨(R u121 Z2956 121),Z7145,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3992 u27 27) u76 76) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5015 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u45 45),Z6006,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7155,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,Z5306,Z1115,Z1115⟩,⟨Z2254,Z6720,Z2254,Z2254⟩,⟨(R u126 Z3302 126),Z7400,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z446,(R Z4570 u106 106),Z446,Z446⟩,⟨Z1461,(R (R Z5449 u27 27) u91 91),Z1461,Z1461⟩,⟨Z2560,(R Z6839 u28 28),Z2560,Z2560⟩,⟨Z3524,Z7586,Z3524,Z3524⟩⟩,⟨⟨Z693,(R Z4824 u76 76),Z693,Z693⟩,⟨Z1724,(R Z5666 u106 106),Z1724,Z1724⟩,⟨(R (R Z2718 u84 84) u120 120),Z6988,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3775,(R Z7768 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4058 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5196 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1962 104),Z6142,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3055 121),Z7203,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z296,(R (R Z4346 u27 27) u91 91),Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5333 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6749,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3355,Z7437,Z3355,Z3355⟩⟩,⟨⟨(R Z514 u27 27),Z4691,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1574 u27 27),(R (R Z5489 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2612,Z6867,Z2612,Z2612⟩,⟨Z3595,Z7627,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),(R Z4853 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1763 u106 106),(R Z5715 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2790 62),Z7052,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z983 20),(R (R Z5220 u27 27) u91 91),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z6409 u28 28),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z3123,Z7244,Z3123,Z3123⟩⟩,⟨⟨Z334,Z4396,Z334,Z334⟩,⟨(R u56 Z1191 56),(R (R Z5376 u90 90) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u109 Z2443 109),Z6785,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3415,(R Z7491 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4747 u76 76) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨Z2658,Z6892,Z2658,Z2658⟩,⟨Z3644,(R Z7696 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z774,(R (R Z4899 u76 76) u117 117),Z774,Z774⟩,⟨Z1826,(R Z5778 u106 106),Z1826,Z1826⟩,⟨(R (R (R Z2875 u103 103) u117 117) u120 120),(R Z7085 u28 28),(R (R (R Z2875 u103 103) u117 117) u120 120),(R (R (R Z2875 u103 103) u117 117) u120 120)⟩,Z3862⟩⟩,⟨⟨⟨Z141,(R Z4258 u90 90),Z141,Z141⟩,⟨Z1077,Z5262,Z1077,Z1077⟩,⟨(R u43 Z2204 43),(R Z6554 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R Z3233 u64 64),Z7270,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4463,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1244 57),(R (R Z5424 u27 27) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2491 104),Z6811,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3455,(R Z7528 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z653,(R (R Z4793 u76 76) u90 90),Z653,Z653⟩,⟨(R Z1656 u94 94),Z5606,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u56 Z2677 56),Z6926,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3708,(R Z7740 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4960 u27 27) u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1853,(R Z5858 u117 117),Z1853,Z1853⟩,⟨(R u57 Z2943 57),Z7121,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5020 u106 106),Z864,Z864⟩,⟨(R (R Z1920 u103 103) u117 117),Z6026,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7168,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z247,(R (R Z4314 u27 27) u91 91),Z247,Z247⟩,⟨(R Z1124 u94 94),(R (R (R Z5313 u27 27) u90 90) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2261,Z6731,Z2261,Z2261⟩,⟨Z3319,Z7405,Z3319,Z3319⟩⟩,⟨⟨Z456,(R Z4586 u106 106),Z456,Z456⟩,⟨(R Z1471 u30 30),(R (R (R Z5454 u27 27) u91 91) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2584,(R Z6844 u28 28),Z2584,Z2584⟩,⟨Z3530,(R Z7591 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z702 u94 94),(R Z4833 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1734,Z5687,Z1734,Z1734⟩,⟨Z2741,Z7018,Z2741,Z2741⟩,⟨Z3782,Z7791,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4063 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5203 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1975,Z6206,Z1975,Z1975⟩,⟨(R (R Z3094 u28 28) u64 64),Z7211,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4354 u27 27) u91 91) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5347 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6754 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3375,(R Z7446 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4716 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1582,(R (R Z5494 u27 27) u91 91),Z1582,Z1582⟩,⟨Z2623,Z6879,Z2623,Z2623⟩,⟨Z3613,Z7632,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4863 u76 76) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u43 Z1773 43),Z5736,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2818 126),Z7064,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4206,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5235,Z1023,Z1023⟩,⟨Z2083,(R Z6493 u28 28),Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7249 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4413,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1199 20),(R Z5397 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6793,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3427,Z7500,Z3427,Z3427⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z4769 u27 27) u76 76) u91 91),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5570,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2663,Z6897,Z2663,Z2663⟩,⟨Z3653,Z7714,Z3653,Z3653⟩⟩,⟨⟨Z780,(R Z4933 u117 117),Z780,Z780⟩,⟨Z1833,(R (R Z5785 u106 106) u117 117),Z1833,Z1833⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z7092,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,Z3868⟩⟩,⟨⟨⟨Z180,(R Z4271 u90 90),Z180,Z180⟩,⟨(R Z1097 u30 30),(R Z5271 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2242,(R Z6566 u28 28),Z2242,Z2242⟩,⟨Z3245,Z7288,Z3245,Z3245⟩⟩,⟨⟨(R u1 Z398 1),Z4486,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5429 u27 27) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u104 Z2498 104),Z6816,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3470,Z7542,Z3470,Z3470⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4799 u27 27) u76 76) u91 91),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1666 1),Z5633,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2682 20),(R Z6936 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3715,(R Z7747 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z811,(R (R Z4965 u27 27) u91 91),Z811,Z811⟩,⟨(R u104 Z1857 104),(R Z5871 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2947 57),(R Z7129 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4022 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,(R Z5043 u117 117),Z882,Z882⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6062 u28 28),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z3019 57),Z7189,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z270,(R (R Z4319 u27 27) u91 91),Z270,Z270⟩,⟨Z1129,(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),Z1129,Z1129⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6737,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3326,(R Z7413 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z462,Z4666,Z462,Z462⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5462 u27 27) u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2590,Z6852,Z2590,Z2590⟩,⟨Z3564,(R Z7596 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4839 u76 76) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z5694 u117 117),Z1744,Z1744⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7041,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3789,Z7813,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4082 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u91 91),(R (R Z5208 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1995 7),(R Z6310 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3107,Z7219,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4363 u27 27) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5352 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2401,Z6761,Z2401,Z2401⟩,⟨Z3382,(R Z7452 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z550,(R Z4734 u76 76),Z550,Z550⟩,⟨Z1594,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1594,Z1594⟩,⟨Z2643,Z6884,Z2643,Z2643⟩,⟨Z3618,Z7669,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z746 71),(R Z4883 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u103 103),(R Z5749 u117 117),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2827 56),Z7074,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4230,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z5243 u117 117),Z1047,Z1047⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨(R u126 Z3204 126),(R Z7255 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4427,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),(R Z5406 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6799,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3439,Z7515,Z3439,Z3439⟩⟩,⟨⟨Z631,(R Z4777 u76 76),Z631,Z631⟩,⟨Z1640,(R Z5582 u117 117),Z1640,Z1640⟩,⟨(R u56 Z2667 56),Z6903,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3665,Z7727,Z3665,Z3665⟩⟩,⟨⟨Z788,(R Z4946 u90 90),Z788,Z788⟩,⟨(R Z1843 u40 40),Z5841,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z7098,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4286 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1101 u30 30),Z5292,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u43 Z2246 43),Z6622,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3258 u125 125),Z7300,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4499 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5438 u27 27) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),Z6822,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z7561,Z3501,Z3501⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5646,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,Z6955,Z2694,Z2694⟩,⟨Z3729,(R Z7752 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z825 1),Z4985,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1861 104),Z5970,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u121 Z2952 121),(R Z7134 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4030 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5053 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),Z6114,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7195,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z292,(R (R (R Z4331 u27 27) u91 91) u106 106),Z292,Z292⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u109 Z2334 109),Z6741,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3341,Z7421,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4671,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1553,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),Z1553,Z1553⟩,⟨Z2607,Z6861,Z2607,Z2607⟩,⟨Z3570,Z7614,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R Z4847 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1759 u106 106),Z5701,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7047,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3806,Z7831,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z976 20),(R (R Z5215 u27 27) u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z2069 104),Z6374,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3118,Z7227,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z327 71),Z4372,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R Z5362 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2418 43),Z6779,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3388,Z7470,Z3388,Z3388⟩⟩,⟨⟨Z557,(R Z4740 u76 76),Z557,Z557⟩,⟨(R Z1602 u91 91),(R (R (R Z5505 u27 27) u91 91) u117 117),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2648,Z6888,Z2648,Z2648⟩,⟨Z3633,(R Z7690 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z758,(R (R Z4890 u76 76) u117 117),Z758,Z758⟩,⟨Z1818,(R Z5773 u106 106),Z1818,Z1818⟩,⟨Z2851,Z7080,Z2851,Z2851⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4251,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1073 u117 117),Z5251,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2162 u46 46),Z6526,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3211,Z7262,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z366 71),Z4443,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5414 u90 90) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2487,Z6806,Z2487,Z2487⟩,⟨Z3446,(R Z7522 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u109 Z641 109),(R Z4783 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1651,Z5591,Z1651,Z1651⟩,⟨(R u56 Z2672 56),Z6920,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3675,(R Z7734 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z800,(R (R Z4952 u27 27) u91 91),Z800,Z800⟩,⟨(R u104 Z1849 104),(R Z5849 u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2939 57),Z7105,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5298,Z1108,Z1108⟩,⟨(R u43 Z2250 43),Z6713,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3263 u125 125),Z7332,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4562 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5443 u27 27) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2535 121),Z6832,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,(R Z7568 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z683,(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117),Z683,Z683⟩,⟨(R u65 Z1704 65),Z5656,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6976,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3761,(R Z7764 u28 28),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z845 65),(R Z4992 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1868,(R Z5990 u28 28),Z1868,Z1868⟩,⟨(R u121 Z2957 121),Z7148,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z3983 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29113 ok29113)
