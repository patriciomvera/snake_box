import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s32286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201653272) (lf 909828290939273254) (lf 57349)) (node (lf 10847144912192639614982) (lf 13422641224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323589) (lf 9371972915721065496640) (lf 130306155323589) (lf 130306155323589)) (node (lf 991349) (lf 138004682588202) (lf 991349) (lf 991349))) (node (node (lf 900799099506311300) (lf 102258474139659) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477613) (lf 864785693569187884) (lf 4362477613) (lf 4362477613)) (node (lf 598041) (lf 1008926170412744794) (lf 598041) (lf 598041)) (node (lf 9445881521099734106302) (lf 1103509466014089296) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1237139) (lf 112160387203096) (lf 1237139) (lf 1237139)) (node (lf 1144019871287689374) (lf 112157300195380) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7181459523) (lf 1130496974353940492) (lf 7181459523) (lf 7181459523)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 11543167020) (lf 1286173) (lf 1286173)) (node (lf 126457260597382) (lf 136347495596086) (lf 126457260597382) (lf 126457260597382)) (node (lf 136355080077512) (lf 137999715434528) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359067) (lf 8560226080294565445652) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597573) (lf 1144000075715018763) (lf 7674737340853250474026) (lf 1597573)) (node (lf 837765199746654370) (lf 16643981396) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 8265123239698251857992) (lf 6375989323) (lf 6375989323)) (node (lf 974903) (lf 1103503966308384816) (lf 974903) (lf 974903))) (node (node (lf 112710479126669) (lf 918839882200645643) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824099) (lf 1116987273641623596) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 1117018059967381604) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 828743704423596040) (lf 3285391) (lf 3285391))) (node (node (lf 702645114753925252) (lf 900803493995544600) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 140750441873584) (lf 1035951066443415604) (lf 140750441873584) (lf 140750441873584)) (node (lf 130307766132933) (lf 137998641659924) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260721) (lf 1071939184081682444) (lf 3260721) (lf 3260721))) (node (node (lf 1302679) (lf 13422362676) (lf 1302679) (lf 1302679)) (node (lf 4899512329) (lf 126450951569462) (lf 4899512329) (lf 4899512329)) (node (lf 7315693613) (lf 16846274592) (lf 7315693613) (lf 7315693613)) (node (lf 3408231) (lf 130854232965142) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483200005) (lf 14630838362) (lf 130854635896894) (lf 2483200005)) (node (lf 130303739125925) (lf 139653278580836) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229187940496) (lf 1117004865827668044) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1040507) (lf 1103490773108179006) (lf 1040507) (lf 1040507))) (node (node (lf 81605370723245044590002182) (lf 1008918473160097803) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136352328261784) (lf 105557411676212) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825498701855) (lf 1103473177297993736) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293453) (lf 6493992579054663139336) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 123155772080156) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 981886979388424246) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 936830094205911060) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 7305793435686459179020) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 15033172022) (lf 1335331) (lf 1335331)) (node (lf 1044949476249747652) (lf 9371972912422530613306) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 202317387923504) (lf 134706147655716) (lf 202317387923504) (lf 202317387923504)) (node (lf 3441009) (lf 101166210138144) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 7674737351848366751806) (lf 319495)) (node (lf 4228243499) (lf 1116987273641361452) (lf 4228243499) (lf 4228243499)) (node (lf 680007) (lf 1026940568519524436) (lf 680007) (lf 680007)) (node (lf 2007261) (lf 138004682801220) (lf 2007261) (lf 2007261))) (node (node (lf 3288604689) (lf 123154362876000) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956087) (lf 1008911876090232884) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510223393) (lf 1130514566271811592) (lf 6510223393) (lf 6510223393)) (node (lf 3326231) (lf 7231979435594699227144) (lf 3326231) (lf 3326231))) (node (node (lf 101165338640532) (lf 9150422815860589019164) (lf 101165338640532) (lf 101165338640532)) (node (lf 1026932878649893058) (lf 109956800512054) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66527500755045) (lf 1103478675795738646) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 7674584206371291693076) (lf 3342663) (lf 3342663))) (node (node (lf 29140078338083) (lf 109964048269376) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 1035933474257272896) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 1103503965637296166) (lf 2023669) (lf 2023669)) (node (lf 3391869) (lf 7674593222366639472676) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548869) (lf 1116976279532273688) (lf 130854233096230) (lf 548869)) (node (lf 126455045701766) (lf 119860458373196) (lf 126455045701766) (lf 126455045701766)) (node (lf 121509793800333) (lf 9372062987713613070400) (lf 121509793800333) (lf 121509793800333)) (node (lf 2040053) (lf 1103486374122078256) (lf 2040053) (lf 2040053))) (node (node (lf 352267) (lf 5637586955) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 900814489111822380) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510256153) (lf 1035947768177016922) (lf 6510256153) (lf 6510256153)) (node (lf 17249067257) (lf 138004683014238) (lf 17249067257) (lf 17249067257))) (node (node (lf 1728659) (lf 125354526933016) (lf 1728659) (lf 1728659)) (node (lf 1581121) (lf 123151745450036) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1103490769752735756) (lf 15504007363) (lf 15504007363)) (node (lf 3326247) (lf 828743704692031500) (lf 3326247) (lf 3326247))) (node (node (lf 10537312397) (lf 112161729380396) (lf 10537312397) (lf 10537312397)) (node (lf 4899528773) (lf 119853881704502) (lf 4899528773) (lf 4899528773)) (node (lf 13355992207901063921706) (lf 134701985955872) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3490139) (lf 1044917583901622294) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 1105972) (lf 130854233178160) (lf 1335443)) (node (lf 102266259726498) (lf 126458467762266) (lf 102266259726498) (lf 102266259726498)) (node (lf 5436465225) (lf 9371927884122838220872) (lf 5436465225) (lf 5436465225)) (node (lf 139654621749478) (lf 134706147754032) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 112711552966797) (lf 1008911878707740736) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387172460461703188) (lf 8486484153190006341676) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029675210) (lf 134701315481638) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 675614713043927048) (lf 3482023) (lf 3482023))) (node (node (lf 85772108734596) (lf 1026904284635758616) (lf 85772108734596) (lf 85772108734596)) (node (lf 5033746499) (lf 1035953265466703924) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229092) (lf 1103475377126588436) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424565) (lf 7305649320498383061004) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 15033172020) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874249) (lf 1144050653250650166) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 134702523777060) (lf 15906480301) (lf 15906480301)) (node (lf 3228009) (lf 7305793441184017317910) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10000343173) (lf 15435874315) (lf 130855038550084) (lf 10000343173)) (node (lf 130304007577741) (lf 16643981418) (lf 130304007577741) (lf 130304007577741)) (node (lf 696403) (lf 1008918473831350348) (lf 696403) (lf 696403)) (node (lf 2089211) (lf 1130525565012131902) (lf 2089211) (lf 2089211))) (node (node (lf 1302663) (lf 123151745449991) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957909034) (lf 119852807667764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862875) (lf 792708309462679560) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 7305658325498614562824) (lf 3244303) (lf 3244303))) (node (node (lf 2214797335) (lf 136349911810076) (lf 2214797335) (lf 2214797335)) (node (lf 55530505183301) (lf 102261695397942) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 1130525562193559572) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473729) (lf 1071965572361142284) (lf 3473729) (lf 3473729))) (node (node (lf 2886000675) (lf 16643981366) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249747592) (lf 900825484228100160) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 958563) (lf 1103478676869480486) (lf 958563) (lf 958563)) (node (lf 3391859) (lf 882802288551657504) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1368199) (lf 105557411659787) (lf 7674737355146901635140) (lf 1368199)) (node (lf 12819243183) (lf 94563637575724) (lf 12819243183) (lf 12819243183)) (node (lf 581655) (lf 1144034160575987796) (lf 581655) (lf 581655)) (node (lf 69826975096895) (lf 1103503967784779846) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 11879456909) (lf 1144037459110920203) (lf 11879456909) (lf 11879456909)) (node (lf 69823216672815) (lf 1144019866924613684) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564942032) (lf 1103503963624030216) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490077) (lf 7674728314962298044424) (lf 3490077) (lf 3490077))) (node (node (lf 14698143901) (lf 9371810766343270563868) (lf 14698143901) (lf 14698143901)) (node (lf 1026932878448541828) (lf 112155823800374) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258185) (lf 1103486372377247766) (lf 7047258185) (lf 7047258185)) (node (lf 3457357) (lf 7674638249566820237332) (lf 3457357) (lf 3457357))) (node (node (lf 10773348923200854310916) (lf 123158187999296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162629) (lf 8265123235300205346880) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007219) (lf 138004682555430) (lf 2007219) (lf 2007219)) (node (lf 3506557) (lf 8560081973902582349860) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548875) (lf 85765531074571) (lf 7674737338654227218470) (lf 548875)) (node (lf 58827026571307) (lf 13691076684) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707800064226900869260) (lf 9371864833728054919240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 1103490772168654896) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217805837) (lf 123151745204235) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995960976) (lf 8265060173910305767468) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794139) (lf 9372063002007264231514) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 5460866824533992112136) (lf 17249018049) (lf 17249018049))) (node (node (lf 46731190542357) (lf 139648178307096) (lf 46731190542357) (lf 46731190542357)) (node (lf 175926222913568) (lf 136347495596084) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139018789) (lf 1103496267310956556) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309867) (lf 7453151215494289850380) (lf 3309867) (lf 3309867))) (node (node (lf 120956816359564) (lf 125355869110316) (lf 120956816359564) (lf 120956816359564)) (node (lf 44535120453641) (lf 1035951066443415606) (lf 44535120453641) (lf 44535120453641)) (node (lf 893035) (lf 138001460477984) (lf 893035) (lf 893035)) (node (lf 3408225) (lf 7305658333195195957270) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 12482723851) (lf 7305793455477668479024) (lf 1089541)) (node (lf 59926672416811) (lf 125359358771296) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436448785) (lf 9150611991234194735176) (lf 5436448785) (lf 5436448785)) (node (lf 141303956299961) (lf 134703329247300) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 918828892453732493) (lf 1144019866924613643) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11437512784544503578662) (lf 1008900881645305900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305037) (lf 1130480481410842632) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 7674521149379438624776) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 8265123213309972791320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161584323) (lf 1117019159478976564) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 134702523645972) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 7453250294686092181516) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 16643981364) (lf 53330676293661) (lf 53330676293661)) (node (lf 110514274869385) (lf 8265006138411358617658) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040902830) (lf 1130512369127571492) (lf 16040902830) (lf 16040902830)) (node (lf 3391851) (lf 8191246163922941165590) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 130855172767814) (lf 11074117765)) (node (lf 1062946280693907596) (lf 864785690750517292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586579) (lf 1026932872340865100) (lf 6107586579) (lf 6107586579)) (node (lf 208915397509228) (lf 138004682752062) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1187857) (lf 7114227723) (lf 1187857) (lf 1187857)) (node (lf 105015911276715) (lf 139646432886836) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269373598) (lf 1103486371437723656) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195157) (lf 7305676339897124077576) (lf 3195157) (lf 3195157))) (node (node (lf 1677893641) (lf 1026906483658752028) (lf 1677893641) (lf 1677893641)) (node (lf 97926681079912863791333380) (lf 105558753935414) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 138004682407956) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178821) (lf 675621310113693716) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 112162668904506) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 8043699256020504772672) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 1103486373450989606) (lf 974899) (lf 974899)) (node (lf 3375481) (lf 122058139484192) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760533807327459983364) (lf 5637570571) (lf 8560226106682844512324) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 1116987273641377836) (lf 16040452267) (lf 16040452267)) (node (lf 794709) (lf 1035953265466703956) (lf 794709) (lf 794709)) (node (lf 1720444884831944766) (lf 138004682817606) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 14027202705) (lf 85772107743256) (lf 14027202705) (lf 14027202705)) (node (lf 106115691405471) (lf 1008916274136809524) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668560) (lf 138004682309640) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244321) (lf 8560181037701221892104) (lf 3244321) (lf 3244321))) (node (node (lf 12550660243) (lf 1035913683047972892) (lf 12550660243) (lf 12550660243)) (node (lf 6912811079) (lf 112157300195382) (lf 6912811079) (lf 6912811079)) (node (lf 128108608659657) (lf 1130512368188047382) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244369) (lf 130854232948756) (lf 3244369) (lf 3244369))) (node (node (lf 125355869642914) (lf 136352327729216) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124496039062568972) (lf 9371927879724791709760) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023603) (lf 1130507971483648042) (lf 2023603) (lf 2023603)) (node (lf 3408255) (lf 7674737337554715590692) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870486713761803) (lf 7305703380186586021930) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 15033172052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1035937872303784008) (lf 5436465227) (lf 5436465227)) (node (lf 1040503) (lf 936845487368699952) (lf 1040503) (lf 1040503))) (node (node (lf 81000834017453136398098442) (lf 102260219002891) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959857203) (lf 981879282807242796) (lf 3959857203) (lf 3959857203)) (node (lf 1558312547588464714) (lf 9371981940512506298464) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3187075) (lf 7231754255613330292744) (lf 3187075) (lf 3187075))) (node (node (lf 83418980732527781374738436) (lf 981868287690702872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115624272048) (lf 1035947767908483124) (lf 106115624272048) (lf 106115624272048)) (node (lf 107598678076773038304034852) (lf 138004682342412) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522861) (lf 1071938084570038284) (lf 3522861) (lf 3522861))) (node (node (lf 6375612447) (lf 139649520484396) (lf 6375612447) (lf 6375612447)) (node (lf 5436416069) (lf 1035953265466703926) (lf 5436416069) (lf 5436416069)) (node (lf 893029) (lf 138002265882656) (lf 893029) (lf 893029)) (node (lf 3424613) (lf 855785094336987158) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630585349) (lf 13422878792) (lf 1071965574777061424) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 139653010145376) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724066449) (lf 981896874993287244) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315284664) (lf 134705745166440) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 385035) (lf 1008916276754251848) (lf 385035) (lf 385035)) (node (lf 12886417560) (lf 1116987273641803820) (lf 12886417560) (lf 12886417560)) (node (lf 6510338139) (lf 1130485978969063432) (lf 6510338139) (lf 6510338139)) (node (lf 3178765) (lf 891787497707929608) (lf 3178765) (lf 3178765))) (node (node (lf 83573018345606) (lf 105563585773596) (lf 83573018345606) (lf 83573018345606)) (node (lf 15235342531) (lf 1144050653250650164) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238713586335782) (lf 1103490770289606676) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3473723) (lf 909828289194442764) (lf 3473723) (lf 3473723))) (node (node (lf 87046201075363972919820312) (lf 13422362678) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 128107132035269) (lf 1116994970223018042) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726385) (lf 936838890701586468) (lf 7315726385) (lf 7315726385)) (node (lf 3539307) (lf 1071971070590451734) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221798021) (lf 94561624227851) (lf 1044957171689521246) (lf 13221798021)) (node (lf 3288719403) (lf 981879282806980652) (lf 3288719403) (lf 3288719403)) (node (lf 5704933397) (lf 1117004865827848268) (lf 5704933397) (lf 5704933397)) (node (lf 2105589) (lf 936856482887630916) (lf 2105589) (lf 2105589))) (node (node (lf 5435957261) (lf 1026940568519524363) (lf 5435957261) (lf 5435957261)) (node (lf 1126004372998078634) (lf 900825483422728244) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 891787500862357512) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 882806691161735176) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462601) (lf 85767544553500) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907840344261) (lf 1035933474257109046) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076843046387410583718) (lf 1103473178237517846) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342661) (lf 101165002129428) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 119860459299010) (lf 9371864829330008408128) (lf 119860459299010) (lf 119860459299010)) (node (lf 811091) (lf 1130512369261789222) (lf 811091) (lf 811091)) (node (lf 3539321) (lf 1044942872669356064) (lf 3539321) (lf 3539321)))) (node (node (node (lf 110511187370117) (lf 126452897726516) (lf 1071971073811677254) (lf 110511187370117)) (node (lf 8781505959783715651750) (lf 7379562415175108132908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 794697) (lf 1144040757645852756) (lf 794697) (lf 794697)) (node (lf 140204310388959) (lf 1130525565817438282) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10134659219) (lf 10200973336) (lf 10134659219) (lf 10134659219)) (node (lf 140200551866543) (lf 112155823800372) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181475939) (lf 1130484879725854732) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 1071971069650927624) (lf 3195173) (lf 3195173))) (node (node (lf 119857371906194) (lf 9150611967044938924060) (lf 119857371906194) (lf 119857371906194)) (node (lf 127007083520195) (lf 123151745450038) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080093924) (lf 1103509462121775126) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424597) (lf 7674728321559367811092) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642884) (lf 119860189937736) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724082829) (lf 9371954901322555981888) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 1103503965905731626) (lf 1859795) (lf 1859795)) (node (lf 3539327) (lf 7674638259462424887334) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 90117) (lf 900803497418096664) (lf 936849888703545382) (lf 90117)) (node (lf 10847144912193109417990) (lf 136352864600136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 9371981922920320254016) (lf 114912724033677) (lf 114912724033677)) (node (lf 958565) (lf 101166881873968) (lf 958565) (lf 958565))) (node (node (lf 900803497552822404) (lf 105557411676171) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288702993) (lf 9150449846254446313516) (lf 3288702993) (lf 3288702993)) (node (lf 991257) (lf 9371954915616207143002) (lf 991257) (lf 991257)) (node (lf 9445881521099733975230) (lf 134706148016208) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013723795) (lf 10201235480) (lf 12013723795) (lf 12013723795)) (node (lf 9371810785588751483038) (lf 1117004865827602484) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504023779) (lf 1103478675124649996) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 6124985642184786214924) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 102266124582956) (lf 18143888187405) (lf 18143888187405)) (node (lf 126457193447558) (lf 139646433132598) (lf 126457193447558) (lf 126457193447558)) (node (lf 59930564976683) (lf 134701314785312) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391835) (lf 1071971070456234004) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204359) (lf 11543085063) (lf 882806693846089776) (lf 1204359)) (node (lf 95669055742114) (lf 17046683732) (lf 95669055742114) (lf 95669055742114)) (node (lf 6375989319) (lf 8412697192288196706376) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 1130525564072607792) (lf 17114800375) (lf 17114800375))) (node (node (lf 95118293049477) (lf 105558753935371) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824083) (lf 1144008871808499756) (lf 12550824083) (lf 12550824083)) (node (lf 14967070931) (lf 1144040757645885542) (lf 14967070931) (lf 14967070931)) (node (lf 3293443) (lf 7231790284410349322248) (lf 3293443) (lf 3293443))) (node (node (lf 85772108734610) (lf 8265042148516679974936) (lf 85772108734610) (lf 85772108734610)) (node (lf 1597507) (lf 123152416636980) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 1103472078591655956) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309873) (lf 882782497342226444) (lf 3309873) (lf 3309873))) (node (node (lf 1564831) (lf 13690830900) (lf 1564831) (lf 1564831)) (node (lf 57729259970569) (lf 1144040757645852726) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 1103473179177041956) (lf 7315497005) (lf 7315497005)) (node (lf 3424615) (lf 7305766419586253045782) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630683653) (lf 15033491552) (lf 891820490707484740) (lf 4630683653)) (node (lf 130303739125901) (lf 15435907174) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912656949392) (lf 1144026463994544204) (lf 114912656949392) (lf 114912656949392)) (node (lf 1007723) (lf 1130512370872401982) (lf 1007723) (lf 1007723))) (node (node (lf 1187975) (lf 112157300195339) (lf 1187975) (lf 1187975)) (node (lf 136352328261784) (lf 109955995058228) (lf 136352328261784) (lf 136352328261784)) (node (lf 8523604059) (lf 1130494775062216712) (lf 8523604059) (lf 8523604059)) (node (lf 3326221) (lf 7231862342004387381256) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 125354795368476) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412128323) (lf 1008908577555300406) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777063) (lf 1103496267847827476) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375425) (lf 8560172032700990390284) (lf 3375425) (lf 3375425))) (node (node (lf 2617548835) (lf 15301640246) (lf 2617548835) (lf 2617548835)) (node (lf 936859236700815496) (lf 9371981919621785370682) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202317119488048) (lf 138004682539044) (lf 202317119488048) (lf 202317119488048)) (node (lf 3457393) (lf 936839987327189024) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 1026915279751708683) (lf 8191246185913173721150) (lf 581639)) (node (lf 4228243495) (lf 1144008871808237612) (lf 4228243495) (lf 4228243495)) (node (lf 778311) (lf 1035947767908483156) (lf 778311) (lf 778311)) (node (lf 1941725) (lf 1130514570432561222) (lf 1941725) (lf 1941725))) (node (node (lf 5436088337) (lf 123152416636939) (lf 5436088337) (lf 5436088337)) (node (lf 69823350956079) (lf 1026926274868150324) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457250336) (lf 1103496267042521096) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375389) (lf 7305766411889671651336) (lf 3375389) (lf 3375389))) (node (node (lf 101165338640520) (lf 9371783744745506291740) (lf 101165338640520) (lf 101165338640520)) (node (lf 918844288368394372) (lf 1035937872303685686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032807) (lf 1130500273559961622) (lf 8121032807) (lf 8121032807)) (node (lf 3162443) (lf 828753600833699860) (lf 3162443) (lf 3162443))) (node (node (lf 29140078338053) (lf 112163071557696) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535388921925) (lf 105560230494272) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 1130525563401519142) (lf 2056437) (lf 2056437)) (node (lf 3416479) (lf 7305676355290286866468) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 10470088732) (lf 7674701309857208188966) (lf 155655)) (node (lf 126455515504774) (lf 123158993305676) (lf 126455515504774) (lf 126455515504774)) (node (lf 130305886822541) (lf 8043699260418551283784) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 1130507971886301232) (lf 2007269) (lf 2007269))) (node (node (lf 614411) (lf 119855827861558) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 900814490588217388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120868937) (lf 9371981937213971415130) (lf 8120868937) (lf 8120868937)) (node (lf 17249067233) (lf 130857453920360) (lf 17249067233) (lf 17249067233))) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (node (lf 35738356162593) (lf 125351037141044) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1130512367516958732) (lf 15504007331) (lf 15504007331)) (node (lf 3162411) (lf 7010429357724455305228) (lf 3162411) (lf 3162411))) (node (node (lf 14832345237) (lf 11543412780) (lf 14832345237) (lf 14832345237)) (node (lf 57729259987013) (lf 1117012562409111606) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355992207901063725098) (lf 138000520839200) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3539291) (lf 7305649325995941199894) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597587) (lf 425995) (lf 7305766433879904206896) (lf 1597587)) (node (lf 1417261) (lf 14630600794) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 9150593976835685220424) (lf 6510223439) (lf 6510223439)) (node (lf 2039929) (lf 138004682637360) (lf 2039929) (lf 2039929))) (node (node (lf 774704907479523460) (lf 1008911876090232843) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11363716796102272647188) (lf 981879283881033772) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305051) (lf 134701986570288) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 828744803935240200) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 83569997938712) (lf 1237015) (lf 1237015)) (node (lf 6644359235) (lf 125351439925300) (lf 6644359235) (lf 6644359235)) (node (lf 9003056068993060733092) (lf 1130496974890811412) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 828753600296828940) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 15301640244) (lf 14966841503) (lf 14966841503)) (node (lf 7047028745) (lf 7527136375461634375738) (lf 7047028745) (lf 7047028745)) (node (lf 130307430383788) (lf 1103486373316771876) (lf 130307430383788) (lf 130307430383788)) (node (lf 3309929) (lf 8560172038198548529174) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074084997) (lf 868363) (lf 936857586492899398) (lf 11074084997)) (node (lf 130303739076749) (lf 17046683754) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 9150593979034708475980) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 1044939575007182910) (lf 2056411) (lf 2056411))) (node (node (lf 1433735) (lf 123154362794068) (lf 1433735) (lf 1433735)) (node (lf 1414197357364863026) (lf 123151745204276) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 123710025195679) (lf 1130500272620437512) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260687) (lf 1071947979906400264) (lf 3260687) (lf 3260687))) (node (node (lf 1677910025) (lf 139648446742556) (lf 1677910025) (lf 1677910025)) (node (lf 55531042054213) (lf 1116994970222805046) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 1103509461987557396) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506497) (lf 8191264172823892541452) (lf 3506497) (lf 3506497))) (node (node (lf 11208532131) (lf 17046683702) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249731208) (lf 8043681241621995257920) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 958547) (lf 1130500274633703462) (lf 958547) (lf 958547)) (node (lf 3424627) (lf 1044931877552914464) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1630343) (lf 109960223064116) (lf 8191246189211708604484) (lf 1630343)) (node (lf 16040468655) (lf 981879282806997036) (lf 16040468655) (lf 16040468655)) (node (lf 6376022087) (lf 1026943867054456916) (lf 6376022087) (lf 6376022087)) (node (lf 1720444884832141406) (lf 1130525565549002822) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 14026940557) (lf 125351439925259) (lf 14026940557) (lf 14026940557)) (node (lf 69823216672799) (lf 918844280247222324) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958095056) (lf 1130525561388253192) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522845) (lf 8560172030501967134728) (lf 3522845) (lf 3522845))) (node (node (lf 12550643859) (lf 9150503880653881835548) (lf 12550643859) (lf 12550643859)) (node (lf 1026932878649892996) (lf 981896874993221686) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8121032777) (lf 1130507970141470742) (lf 8121032777) (lf 8121032777)) (node (lf 3490125) (lf 882806691967041556) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565667) (lf 125357211287616) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 8486484164185122619456) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 1103478677137915946) (lf 2056439) (lf 2056439)) (node (lf 3539325) (lf 936849888569327652) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286739) (lf 864776894657298443) (lf 8191291208715307974694) (lf 286739)) (node (lf 58827831877675) (lf 136353133035596) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 981894675970031688) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991351) (lf 909823889604427824) (lf 991351) (lf 991351))) (node (node (lf 80999653353768227677749252) (lf 7113981963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 8412634126500250615852) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909905995) (lf 1026943867457142880) (lf 52232909905995) (lf 52232909905995)) (node (lf 17248821441) (lf 6051162634893771505672) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801155093) (lf 7379472332187444281368) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691389105) (lf 139646433132596) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280644) (lf 936825696562053132) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 7674512144379207122956) (lf 3375405) (lf 3375405))) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (node (lf 7047028807) (lf 123152416636982) (lf 7047028807) (lf 7047028807)) (node (lf 7315742821) (lf 134703462531104) (lf 7315742821) (lf 7315742821)) (node (lf 3514795) (lf 7674593214670058078230) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 12885426183) (lf 7674728336952530599984) (lf 872488965)) (node (lf 24741897609229) (lf 126458870415456) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223433) (lf 9150620998433449492552) (lf 6510223433) (lf 6510223433)) (node (lf 136905775456441) (lf 134703463465030) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 253969) (lf 918844280247222279) (lf 253969) (lf 253969)) (node (lf 11437512784544503578646) (lf 9371954890327439704108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 1103463281693196296) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 8191029983444245594120) (lf 3260681) (lf 3260681))) (node (node (lf 87421443301523) (lf 10469408796) (lf 87421443301523) (lf 87421443301523)) (node (lf 15235326147) (lf 1144040757645852724) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 138001058529300) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 8191120057635816423436) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293657) (lf 17046683700) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107132035271) (lf 8412580091001303466042) (lf 128107132035271) (lf 128107132035271)) (node (lf 17047609518) (lf 1103492970386636836) (lf 17047609518) (lf 17047609518)) (node (lf 3441003) (lf 8560181045397803286550) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221601413) (lf 17046757502) (lf 936859785516154954) (lf 13221601413)) (node (lf 1062944631225090188) (lf 900814488306352172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 9150611993433217990732) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 1103490773510832196) (lf 2105595) (lf 2105595))) (node (node (lf 1140957193) (lf 139646433132555) (lf 1140957193) (lf 1140957193)) (node (lf 12819325107) (lf 864793387331960884) (lf 12819325107) (lf 12819325107)) (node (lf 1144037465621479582) (lf 1130507969201946632) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227925) (lf 828759097586614280) (lf 3227925) (lf 3227925))) (node (node (lf 2214797321) (lf 1116978477548339228) (lf 2214797321) (lf 2214797321)) (node (lf 97926681115941660810297348) (lf 981890277923356726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 134700240994326) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195205) (lf 828744804740546580) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 12482936890) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 8265060184905422045248) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007715) (lf 1130507971215212582) (lf 1007715) (lf 1007715)) (node (lf 3408249) (lf 127555697704992) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205138888510980100) (lf 119855827861556) (lf 1071971073677459524) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 1144008871808253996) (lf 12819226791) (lf 12819226791)) (node (lf 696393) (lf 125351439925332) (lf 696393) (lf 696393)) (node (lf 141304358953151) (lf 936859781019861066) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 936845489248239752) (lf 8412417942723020161048) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 140200686117051) (lf 1026930672914726964) (lf 140200686117051) (lf 140200686117051)) (node (lf 140752589652176) (lf 666609718516678668) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277089) (lf 1071965572092706824) (lf 3277089) (lf 3277089))) (node (node (lf 14698373279) (lf 1116978477548601372) (lf 14698373279) (lf 14698373279)) (node (lf 6912794691) (lf 1117004865827602486) (lf 6912794691) (lf 6912794691)) (node (lf 136904835915977) (lf 1130514567211335702) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260753) (lf 7674701299961603538964) (lf 3260753) (lf 3260753))) (node (node (lf 1026915284114751620) (lf 139650862661696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124497688531337228) (lf 8486511185782886891584) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056419) (lf 1103490771766001706) (lf 2056419) (lf 2056419)) (node (lf 3441023) (lf 8560226089090658467876) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 1008892084880637963) (lf 7453340383171314171946) (lf 1106053)) (node (lf 102816082665643) (lf 15301640276) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 109958277005384) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 1103496269726875696) (lf 8523800631) (lf 8523800631))) (node (node (lf 95117487743109) (lf 102261695397899) (lf 95117487743109) (lf 95117487743109)) (node (lf 3557187619) (lf 1008900880974118956) (lf 3557187619) (lf 3557187619)) (node (lf 1558312547387064394) (lf 1117015860944126048) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3195139) (lf 7305541231908302716936) (lf 3195139) (lf 3195139))) (node (node (lf 83418980840614172431630340) (lf 1026904284635496472) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1153027620231119024) (lf 119853881704500) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108474425541) (lf 675621316220600340) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178801) (lf 6272568601973985820684) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 442420) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 125351439925302) (lf 57729796874309) (lf 57729796874309)) (node (lf 893005) (lf 138002668584992) (lf 893005) (lf 893005)) (node (lf 3457381) (lf 882806692101259286) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409392645) (lf 13691314252) (lf 1071971072335282224) (lf 1409392645)) (node (lf 97318390292645) (lf 126459138850916) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 1008918473160163404) (lf 123709085556881) (lf 123709085556881)) (node (lf 1121531563521933496) (lf 16443621560) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 385055) (lf 109960223342664) (lf 385055) (lf 385055)) (node (lf 16644571321) (lf 1144008871808679980) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701915) (lf 134699301470216) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 936823494652723208) (lf 3195149) (lf 3195149))) (node (node (lf 86871620378758) (lf 109961632350236) (lf 86871620378758) (lf 86871620378758)) (node (lf 14161633475) (lf 864793387331960886) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 1130512368053829652) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506491) (lf 936849886958714892) (lf 3506491) (lf 3506491))) (node (node (lf 87046201075363972919820304) (lf 13690830902) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912455598217) (lf 1144016568389894202) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047094321) (lf 1103503965503078436) (lf 7047094321) (lf 7047094321)) (node (lf 3285391) (lf 882795691481792544) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 837764092583575563) (lf 130856783380574) (lf 1105927)) (node (lf 3288719399) (lf 1008900880973856812) (lf 3288719399) (lf 3288719399)) (node (lf 5704818709) (lf 1144026463994724428) (lf 5704818709) (lf 5704818709)) (node (lf 2105581) (lf 1103509465208782916) (lf 2105581) (lf 2105581))) (node (node (lf 2214731785) (lf 119853881704459) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 918839882200645684) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 1103490769484300296) (lf 6510338129) (lf 6510338129)) (node (lf 3227927) (lf 891813890416492552) (lf 3227927) (lf 3227927))) (node (node (lf 101715094446217) (lf 1116978477548355612) (lf 101715094446217) (lf 101715094446217)) (node (lf 112713432342661) (lf 105560230330422) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870067985174806694) (lf 1130494776001740822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 891794094777696276) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 12483117114) (lf 15235113123) (lf 15235113123)) (node (lf 13691871426) (lf 981890277923520576) (lf 13691871426) (lf 13691871426)) (node (lf 811059) (lf 1103492970520854566) (lf 811059) (lf 811059)) (node (lf 3187075) (lf 1044949469739221024) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187435657) (lf 136348502523956) (lf 1071984267951407174) (lf 110511187435657)) (node (lf 1450033) (lf 864785692092792876) (lf 1450033) (lf 1450033)) (node (lf 991329) (lf 136347495776340) (lf 991329) (lf 991329)) (node (lf 140204310257855) (lf 1103509465611436106) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220755) (lf 10200989720) (lf 1220755) (lf 1220755)) (node (lf 140200551866527) (lf 981896874993221684) (lf 140200551866527) (lf 140200551866527)) (node (lf 6778806339) (lf 137998104789004) (lf 6778806339) (lf 6778806339)) (node (lf 3227941) (lf 1071984263790657544) (lf 3227941) (lf 3227941))) (node (node (lf 119859250970780) (lf 1116978477548781596) (lf 119859250970780) (lf 119859250970780)) (node (lf 109964519030918) (lf 125351037141046) (lf 109964519030918) (lf 109964519030918)) (node (lf 128108541542600) (lf 1130531059885998102) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490133) (lf 7674737328758622568468) (lf 3490133) (lf 3490133))) (node (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 8486529200181396406336) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 1130525563669954602) (lf 1859763) (lf 1859763)) (node (lf 1105931) (lf 855785095410728998) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 155653) (lf 83571944095768) (lf 999900283486847014) (lf 155653)) (node (lf 95668720124038) (lf 139651399532616) (lf 95668720124038) (lf 95668720124038)) (node (lf 121510062301325) (lf 1116998268758081600) (lf 121510062301325) (lf 121510062301325)) (node (lf 958549) (lf 134702523875376) (lf 958549) (lf 958549))) (node (node (lf 900803498022609030) (lf 109960223064118) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11215908654132681342992) (lf 9371810775139363586092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510256201) (lf 1026940568922259546) (lf 6510256201) (lf 6510256201)) (node (lf 9445881521099197104318) (lf 138004682899536) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14161207443) (lf 119856968712216) (lf 14161207443) (lf 14161207443)) (node (lf 1144019871287591070) (lf 1144026463994478644) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789635) (lf 1130507969470382092) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 6272559594774731063308) (lf 3260711) (lf 3260711))) (node (node (lf 156132798865420) (lf 105564659515436) (lf 156132798865420) (lf 156132798865420)) (node (lf 1646665) (lf 1008926169741606966) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 137999849668640) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440987) (lf 101165136347158) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 11543830572) (lf 891813893100847152) (lf 1335431)) (node (lf 102266259734699) (lf 123159932829786) (lf 102266259734699) (lf 102266259734699)) (node (lf 1712209) (lf 981894677043822664) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1103509463866605616) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479093893) (lf 981890277923356679) (lf 112710479093893) (lf 112710479093893)) (node (lf 102266595197074) (lf 8265123224305089069100) (lf 102266595197074) (lf 102266595197074)) (node (lf 14967070923) (lf 1144050653250650218) (lf 14967070923) (lf 14967070923)) (node (lf 3318163) (lf 7305577260705321746440) (lf 3318163) (lf 3318163))) (node (node (lf 83572884127876) (lf 9371846792941266337816) (lf 83572884127876) (lf 83572884127876)) (node (lf 4765294659) (lf 1117015860944044084) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 1103473178103300116) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375413) (lf 1044912086343483404) (lf 3375413) (lf 3375413))) (node (node (lf 1826975) (lf 688180) (lf 1826975) (lf 1826975)) (node (lf 7047094345) (lf 136347495776310) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 1103478676735262756) (lf 15906676941) (lf 15906676941)) (node (lf 3457383) (lf 8191210135125922136086) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630814725) (lf 15301927012) (lf 909834889216999492) (lf 4630814725)) (node (lf 97318390243469) (lf 136354877866086) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329734800) (lf 981896876067078220) (lf 123159329734800) (lf 123159329734800)) (node (lf 1007707) (lf 1130514569895690302) (lf 1007707) (lf 1007707))) (node (node (lf 1302673) (lf 1144026463994478603) (lf 1302673) (lf 1302673)) (node (lf 1531963) (lf 112155286749236) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 1130496974085505032) (lf 8523604047) (lf 8523604047)) (node (lf 3162383) (lf 7305649318299359805448) (lf 3162383) (lf 3162383))) (node (node (lf 1677910037) (lf 126454307012636) (lf 1677910037) (lf 1677910037)) (node (lf 55530505150531) (lf 1026922976333217846) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805324288199) (lf 936830094608564244) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408193) (lf 7674737324360576057356) (lf 3408193) (lf 3408193))) (node (node (lf 2885984291) (lf 15435874358) (lf 2885984291) (lf 2885984291)) (node (lf 8560226109437932765320) (lf 9372062984415078187066) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1657384043480219696) (lf 1103475378334548006) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 3482023) (lf 882798990016725024) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 1116987273641295879) (lf 8560226103384309628990) (lf 1122439)) (node (lf 11879702699) (lf 837764092583657516) (lf 11879702699) (lf 11879702699)) (node (lf 778263) (lf 119853881704532) (lf 778263) (lf 778263)) (node (lf 1153058959936815324) (lf 1103496271203270726) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 5436219409) (lf 1117015861950873696) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956063) (lf 105560230330420) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025212113) (lf 936823497538797576) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440925) (lf 7305793433487435923464) (lf 3440925) (lf 3440925))) (node (node (lf 101165338624136) (lf 7379562406379015110684) (lf 101165338624136) (lf 101165338624136)) (node (lf 8412634141899923931268) (lf 109958276907062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274569) (lf 134702523662358) (lf 7047274569) (lf 7047274569)) (node (lf 3195211) (lf 7674593213570546450452) (lf 3195211) (lf 3195211))) (node (node (lf 55528894341157) (lf 12885590080) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 1116998268757901376) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 1103509463195516966) (lf 2007267) (lf 2007267)) (node (lf 3441021) (lf 828759099465662500) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 10469212171) (lf 7305793449980110340134) (lf 155659)) (node (lf 1035923583015338118) (lf 125358016593996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 8486421118188385828936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 1103489672657010736) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 119852807667723) (lf 1155085) (lf 1155085)) (node (lf 105564995961004) (lf 9150485875051465343020) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704851481) (lf 1117012562409242714) (lf 5704851481) (lf 5704851481)) (node (lf 17249067201) (lf 134706148212840) (lf 17249067201) (lf 17249067201))) (node (node (lf 29139004465171) (lf 10201415704) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926223028272) (lf 126450682986548) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1103492968776024076) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 7231790286609372577804) (lf 3195179) (lf 3195179))) (node (node (lf 14832345229) (lf 119858310889516) (lf 14832345229) (lf 14832345229)) (node (lf 40136939708425) (lf 1144034160575987766) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288167125515646877738) (lf 16443179040) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3162463) (lf 7674584207470803320854) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597603) (lf 1105974) (lf 7453340386469849055280) (lf 1597603)) (node (lf 26941055131685) (lf 136354072559706) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448841) (lf 9371954905720602493000) (lf 5436448841) (lf 5436448841)) (node (lf 1693419988264583272) (lf 104465953628222) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 918820095555379332) (lf 1026926274868150283) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1387172460461588500) (lf 9150566939844758159404) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853197) (lf 16443179131) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 7231799291609604079624) (lf 3178761) (lf 3178761))) (node (node (lf 3691192343) (lf 1116976278525345816) (lf 3691192343) (lf 3691192343)) (node (lf 13356277955) (lf 1117018059967332404) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 1103478675661520916) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 7674593209172499939340) (lf 3506485) (lf 3506485))) (node (node (lf 35736342732825) (lf 15435874356) (lf 35736342732825) (lf 35736342732825)) (node (lf 114912455614661) (lf 864793388674187322) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773452463) (lf 1103489671851704356) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342697) (lf 7453376400973216923670) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221568645) (lf 16643981319) (lf 999907981276201030) (lf 13221568645)) (node (lf 792728653582860428) (lf 139654620758136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 745555) (lf 9371954907919625748556) (lf 745555) (lf 745555)) (node (lf 2056379) (lf 1103509464806129726) (lf 2056379) (lf 2056379))) (node (node (lf 1433759) (lf 123151745449995) (lf 1433759) (lf 1433759)) (node (lf 1414197357364863018) (lf 7113982004) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 140202833862815) (lf 134702523547656) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293455) (lf 6494019600652427411464) (lf 3293455) (lf 3293455))) (node (node (lf 18143619751945) (lf 9150359765465805717532) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042086981) (lf 900825483422728246) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 1130531059751780372) (lf 127008828350631) (lf 127008828350631)) (node (lf 3522881) (lf 1071967771384430604) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 105565599039546) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 900825485704495168) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 134702523793446) (lf 974947) (lf 974947)) (node (lf 3473779) (lf 107764488110112) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1122313) (lf 112155286732811) (lf 8560181070686570725444) (lf 1122313)) (node (lf 11745452199) (lf 1008900880973873196) (lf 11745452199) (lf 11745452199)) (node (lf 6375923735) (lf 123152416637012) (lf 6375923735) (lf 6375923735)) (node (lf 1720444884832141374) (lf 1103509465343000646) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11879456905) (lf 1144039658134208523) (lf 11879456905) (lf 11879456905)) (node (lf 96114251522628260181950494) (lf 109956800512052) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140752589668572) (lf 1103509461182251016) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178785) (lf 7674737322161552801800) (lf 3178785) (lf 3178785))) (node (node (lf 14698127507) (lf 1008892084881096732) (lf 14698127507) (lf 14698127507)) (node (lf 1630279) (lf 1008918473160097846) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 1103489670912180246) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178833) (lf 891813891221798932) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565637) (lf 126456722931776) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124497688531386436) (lf 981890278997311552) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023651) (lf 1130500274902138922) (lf 2023651) (lf 2023651)) (node (lf 3359103) (lf 7305793448880598712356) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 918820090991050763) (lf 8560226090190170095654) (lf 548883)) (node (lf 58827831894059) (lf 139651667968076) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854107422429315212) (lf 1008916274136907848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 1103492971191943216) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000833945388945089052676) (lf 864793387331960843) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 918828889097732140) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002698) (lf 9150612004428334268512) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1157564758855778496) (lf 6272523563778688778248) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 29139004465157) (lf 8486276976612030644248) (lf 29139004465157) (lf 29139004465157)) (node (lf 141300197744825) (lf 1008926169741606964) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304280612) (lf 1103509461450686476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391789) (lf 8191020978444014092300) (lf 3391789) (lf 3391789))) (node (node (lf 2214846487) (lf 11543593004) (lf 2214846487) (lf 2214846487)) (node (lf 4899528713) (lf 1117015860944044086) (lf 4899528713) (lf 4899528713)) (node (lf 7315742797) (lf 138001997414432) (lf 7315742797) (lf 7315742797)) (node (lf 3375461) (lf 7305703369191469744150) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409359877) (lf 12886007872) (lf 8560172052492199690288) (lf 1409359877)) (node (lf 26941055082509) (lf 15033253984) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 9371981927318366765128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956185273) (lf 134703731900490) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 385041) (lf 109956800512007) (lf 385041) (lf 385041)) (node (lf 11437512780695877238806) (lf 1026915280154820652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832738461) (lf 1130484879457419272) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 101164196823048) (lf 3293449) (lf 3293449))) (node (node (lf 711652314142883974) (lf 10469425180) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13624729795) (lf 136347495776308) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 1130507970007253012) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359035) (lf 7305703363693911605260) (lf 3359035) (lf 3359035))) (node (node (lf 87045020344130017658339344) (lf 12482723894) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912455614601) (lf 8486367067296275890234) (lf 114912455614601) (lf 114912455614601)) (node (lf 139654017630382) (lf 1130514568150859812) (lf 139654017630382) (lf 139654017630382)) (node (lf 3457387) (lf 8560199059796312801302) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074183301) (lf 17046683659) (lf 1044949475108126800) (lf 11074183301)) (node (lf 1062946280693858444) (lf 918828887084269612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119860928987282) (lf 1035940071595622476) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056429) (lf 1130514570298343492) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 1008926172358901850) (lf 2214731789) (lf 2214731789)) (node (lf 12819325099) (lf 1116994970222805044) (lf 12819325099) (lf 12819325099)) (node (lf 139653010940062) (lf 1103489669972656136) (lf 139653010940062) (lf 139653010940062)) (node (lf 3277077) (lf 7231916385199915925512) (lf 3277077) (lf 3277077))) (node (node (lf 84122774184073) (lf 837755296490635292) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907571876035) (lf 1008911876090232886) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394310) (lf 137998775877654) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227973) (lf 7305586274501646270484) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 119859250413626) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 918839884214009920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007699) (lf 1103489671985922086) (lf 1007699) (lf 1007699)) (node (lf 3449251) (lf 15973416992) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205143286557491204) (lf 119852807651339) (lf 8191291226307494019142) (lf 9740205143286557491204)) (node (lf 16040452263) (lf 7084387488397454164012) (lf 16040452263) (lf 16040452263)) (node (lf 991317) (lf 1117018059967332436) (lf 991317) (lf 991317)) (node (lf 141304358887647) (lf 1103496271471706186) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1204243) (lf 9150287705672744402968) (lf 1204243) (lf 1204243)) (node (lf 140200686117039) (lf 109958276907060) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 1103463281961631756) (lf 1859683) (lf 1859683)) (node (lf 3326241) (lf 8560199052099731406856) (lf 3326241) (lf 3326241))) (node (node (lf 14698373267) (lf 981870487788011548) (lf 14698373267) (lf 14698373267)) (node (lf 6912860231) (lf 1144026463994478646) (lf 6912860231) (lf 6912860231)) (node (lf 136904835899593) (lf 1103503964563554326) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342673) (lf 8560145015501272629268) (lf 3342673) (lf 3342673))) (node (node (lf 125355399856260) (lf 112163608428616) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 1008911876761583680) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056403) (lf 1130512369530224682) (lf 2056403) (lf 2056403)) (node (lf 3473791) (lf 828755801064947750) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 85769020735499) (lf 8191210146121038413866) (lf 1204357)) (node (lf 102815948431523) (lf 15435874388) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1117002666804412488) (lf 6376005711) (lf 6376005711)) (node (lf 974951) (lf 936845487771353136) (lf 974951) (lf 974951))) (node (node (lf 112709673787525) (lf 1116994970222804999) (lf 112709673787525) (lf 112709673787525)) (node (lf 3557187603) (lf 1035922479140995116) (lf 3557187603) (lf 3557187603)) (node (lf 14967087323) (lf 1144037459111002208) (lf 14967087323) (lf 14967087323)) (node (lf 3227907) (lf 5534689829625983565832) (lf 3227907) (lf 3227907))) (node (node (lf 86321931657349) (lf 83569997676568) (lf 86321931657349) (lf 86321931657349)) (node (lf 140750441922744) (lf 1117012562409111604) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108474425509) (lf 1130485979774369812) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211569) (lf 7305586270103599759372) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 12482723892) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 1117018059967332406) (lf 44535120437257) (lf 44535120437257)) (node (lf 892973) (lf 138003608223776) (lf 892973) (lf 892973)) (node (lf 3506533) (lf 891813891356016662) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483134469) (lf 1106004) (lf 891817192172601406) (lf 2483134469)) (node (lf 97318390292621) (lf 15301689444) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085524113) (lf 1035940071327039564) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058410180968632) (lf 16846274744) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 647199) (lf 1117002667811340360) (lf 647199) (lf 647199)) (node (lf 136352328261784) (lf 9372062976718496792620) (lf 136352328261784) (lf 136352328261784)) (node (lf 8523620447) (lf 137997836353544) (lf 8523620447) (lf 8523620447)) (node (lf 3244301) (lf 1044909887320227848) (lf 3244301) (lf 3244301))) (node (node (lf 86871553228934) (lf 10469670940) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235375299) (lf 918836583665713206) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 1103492969312894996) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522875) (lf 130854232883212) (lf 3522875) (lf 3522875))) (node (node (lf 87046201075363972919787536) (lf 688182) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128106595131529) (lf 9371927876426256826426) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317388120144) (lf 1130525563267301412) (lf 202317388120144) (lf 202317388120144)) (node (lf 3375473) (lf 936838887815544864) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 864785690750451723) (lf 130857454469224) (lf 73735)) (node (lf 4228259887) (lf 1026915279751774252) (lf 4228259887) (lf 4228259887)) (node (lf 12544308434414017740820) (lf 9372062994310682837068) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105565) (lf 1130531062973005892) (lf 2105565) (lf 2105565))) (node (node (lf 3288473609) (lf 1144034160575987723) (lf 3288473609) (lf 3288473609)) (node (lf 35738356244535) (lf 105558753935412) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338081) (lf 1130512367248523272) (lf 6510338081) (lf 6510338081)) (node (lf 3277079) (lf 936849886690279432) (lf 3277079) (lf 3277079))) (node (node (lf 828746454143238280) (lf 1144000075715231772) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907571875973) (lf 1116998268757737526) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 1103475377260806166) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 936830091722489876) (lf 3227975) (lf 3227975))) (node (node (lf 8338730055520019054755) (lf 136351925076026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14631403723) (lf 1008911876090396736) (lf 14631403723) (lf 14631403723)) (node (lf 679987) (lf 1130514568285077542) (lf 679987) (lf 679987)) (node (lf 3219847) (lf 130855843004448) (lf 3219847) (lf 3219847)))) (node (node (node (lf 684626317392527492) (lf 139647037456436) (lf 1071978771064275024) (lf 684626317392527492)) (node (lf 35737416622125) (lf 8043645201829859950636) (lf 35737416622125) (lf 35737416622125)) (node (lf 794649) (lf 139646433312852) (lf 794649) (lf 794649)) (node (lf 140203773386943) (lf 134706147967050) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 105563317338136) (lf 12013707411) (lf 12013707411)) (node (lf 864796144299262110) (lf 1008918473160097844) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 1103472078054785036) (lf 7181492323) (lf 7181492323)) (node (lf 3309861) (lf 5534689831825006821388) (lf 3309861) (lf 3309861))) (node (node (lf 119859250954386) (lf 9372062967922403770396) (lf 119859250954386) (lf 119859250954386)) (node (lf 1035937878814244998) (lf 126450682986550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129425608) (lf 138004682424342) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359063) (lf 7674755343157132083220) (lf 3359063) (lf 3359063))) (node (node (lf 10846928735012479320070) (lf 125357748158536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886871693) (lf 1026926275271098432) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 1103509463463952426) (lf 1728691) (lf 1728691)) (node (lf 105562176487435) (lf 882806693175001126) (lf 105562176487435) (lf 105562176487435)))))) (node (node (node (node (node (lf 286725) (lf 1008889888475185176) (lf 1044936279760633894) (lf 286725)) (node (lf 1035923583015338118) (lf 13690896460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 1144019866924957760) (lf 130306155323533) (lf 130306155323533)) (node (lf 958517) (lf 101166881923120) (lf 958517) (lf 958517))) (node (node (lf 106507) (lf 112155286749195) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 7527172396562072010796) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967253) (lf 9371972930014716657754) (lf 8120967253) (lf 8120967253)) (node (lf 9408965512754617893054) (lf 1103509466953613406) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1466515) (lf 123155503644696) (lf 1466515) (lf 1466515)) (node (lf 1144019321196232862) (lf 119852807913524) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15369789603) (lf 1103489670241091596) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863))) (node (node (lf 156132597465100) (lf 109962706092076) (lf 156132597465100) (lf 156132597465100)) (node (lf 44535120453701) (lf 1035947767908483126) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992207901063921738) (lf 138000118136864) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3473755) (lf 891795194289324054) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597575) (lf 11543085067) (lf 999900284157935664) (lf 1597575)) (node (lf 102266125508770) (lf 125358956118106) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465229) (lf 9150566955237920948296) (lf 5436465229) (lf 5436465229)) (node (lf 17114783975) (lf 130853695823920) (lf 17114783975) (lf 17114783975))) (node (node (lf 112711552835717) (lf 981890277923356683) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461703204) (lf 8412697176895033917484) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569931) (lf 137997837049864) (lf 14698569931) (lf 14698569931)) (node (lf 3449251) (lf 7674512142180183867400) (lf 3449251) (lf 3449251))) (node (node (lf 85771907383428) (lf 1008889885857841176) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033730115) (lf 1144037459110920244) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229124) (lf 1130494775867523092) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391797) (lf 130851279208460) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 14630469684) (lf 12819095703) (lf 12819095703)) (node (lf 5436416009) (lf 139646433312822) (lf 5436416009) (lf 5436416009)) (node (lf 15906676909) (lf 792723702625468452) (lf 15906676909) (lf 15906676909)) (node (lf 3178857) (lf 8560145016600784257046) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 936856486981271620) (lf 9463472261)) (node (lf 130304007577765) (lf 139653412798566) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329702032) (lf 9371927886321861476428) (lf 123159329702032) (lf 123159329702032)) (node (lf 1007675) (lf 1130517868430622782) (lf 1007675) (lf 1007675))) (node (node (lf 1433745) (lf 119852807913483) (lf 1433745) (lf 1433745)) (node (lf 34638576115755) (lf 5637586996) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658228184424664121374) (lf 1103478674856214536) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 828753600028393480) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768329) (lf 10469851164) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734412161093) (lf 1035930175722176566) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 1130517865612050452) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440961) (lf 8191246158425383026700) (lf 3440961) (lf 3440961))) (node (node (lf 6644080675) (lf 868406) (lf 6644080675) (lf 6644080675)) (node (lf 1044945627757707400) (lf 7527172407557188288576) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974965) (lf 1130496976098770982) (lf 974965) (lf 974965)) (node (lf 3359091) (lf 1044928579017981984) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1237127) (lf 1144008871808172043) (lf 1071984267414536254) (lf 1237127)) (node (lf 11879702695) (lf 900814488306368556) (lf 11879702695) (lf 11879702695)) (node (lf 974919) (lf 1117012562409111636) (lf 974919) (lf 974919)) (node (lf 2089087) (lf 1130517868967493702) (lf 2089087) (lf 2089087))) (node (node (lf 9731940489) (lf 1144037459715145824) (lf 9731940489) (lf 9731940489)) (node (lf 69823216705591) (lf 1116998268757737524) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490641) (lf 1130517864806744072) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473693) (lf 7453367386077380771848) (lf 3473693) (lf 3473693))) (node (node (lf 12550660253) (lf 9150449837458353291292) (lf 12550660253) (lf 12550660253)) (node (lf 1026930679425286276) (lf 1144024264971190326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032805) (lf 138001058545686) (lf 8121032805) (lf 8121032805)) (node (lf 3375437) (lf 7674611227969055965204) (lf 3375437) (lf 3375437))) (node (node (lf 10773132750418740527108) (lf 119859653066816) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336231399437) (lf 1144019866924777536) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 134706147672102) (lf 2007251) (lf 2007251)) (node (lf 3473789) (lf 7305703376888051138596) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286731) (lf 85765396856843) (lf 7674728331454972461094) (lf 286731)) (node (lf 1400875) (lf 126457528238156) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 9150503904843137646664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523817079) (lf 882802292242808880) (lf 8523817079) (lf 8523817079))) (node (node (lf 42333143932933) (lf 123154362794038) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318457409680) (lf 918828887621337132) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691900407449651839000) (lf 1144034160576118874) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 17249018081) (lf 138004683096168) (lf 17249018081) (lf 17249018081))) (node (node (lf 29139004497941) (lf 136349643374616) (lf 29139004497941) (lf 29139004497941)) (node (lf 175926223028256) (lf 7114227764) (lf 175926223028256) (lf 175926223028256)) (node (lf 55531981545509) (lf 1130514566540247052) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244331) (lf 7305577262904345001996) (lf 3244331) (lf 3244331))) (node (node (lf 121506572181645) (lf 123156845821996) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436416071) (lf 1026943867054456886) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 16845832224) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 828753600967917590) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873787397950718084) (lf 442379) (lf 8560145030894435418160) (lf 873787397950718084)) (node (lf 26941055131661) (lf 139652607492186) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 8486529204579442917448) (lf 6510223437) (lf 6510223437)) (node (lf 141303956300009) (lf 138001461477438) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 918828891648401540) (lf 105560230330379) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638307581975) (lf 9371927868729675431980) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 1103458883646619656) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 7305586267904576503816) (lf 3211529) (lf 3211529))) (node (node (lf 3691175955) (lf 1143997876692221976) (lf 3691175955) (lf 3691175955)) (node (lf 13624713411) (lf 1144039658134208564) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041038983332) (lf 1130500273425743892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522869) (lf 7305676342096147333132) (lf 3522869) (lf 3522869))) (node (node (lf 53328528777241) (lf 868404) (lf 53328528777241) (lf 53328528777241)) (node (lf 128106595147973) (lf 8043645209526441345082) (lf 128106595147973) (lf 128106595147973)) (node (lf 17047609574) (lf 1103490771363348516) (lf 17047609574) (lf 17047609574)) (node (lf 3359083) (lf 7674737329858134196246) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000375941) (lf 16644104312) (lf 1044943977549987910) (lf 10000375941)) (node (lf 1062946280693907620) (lf 94561624293420) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586627) (lf 8486529206778466173004) (lf 6107586627) (lf 6107586627)) (node (lf 1007725) (lf 134706147868734) (lf 1007725) (lf 1007725))) (node (node (lf 95668115996806) (lf 125351037141003) (lf 95668115996806) (lf 95668115996806)) (node (lf 1414197357163462698) (lf 136347495350324) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 139653010940122) (lf 138001058430984) (lf 139653010940122) (lf 139653010940122)) (node (lf 3326223) (lf 7231889363602151653384) (lf 3326223) (lf 3326223))) (node (node (lf 2214797333) (lf 85767544537116) (lf 2214797333) (lf 2214797333)) (node (lf 97926090784102505085681668) (lf 918839882200645686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 134706147524628) (lf 135805726941383) (lf 135805726941383)) (node (lf 3547567) (lf 1071978766500872204) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 109963645616186) (lf 12013838499) (lf 12013838499)) (node (lf 58829174317131) (lf 918839882737614912) (lf 58829174317131) (lf 58829174317131)) (node (lf 974931) (lf 138001058676774) (lf 974931) (lf 974931)) (node (lf 3252619) (lf 108863999754272) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9739988966106397196292) (lf 9060384820) (lf 1071965576119238724) (lf 9739988966106397196292)) (node (lf 12819226795) (lf 94565113970732) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422855913029654) (lf 1117015860944044116) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 14093884496544902398014) (lf 134706147934278) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14026940553) (lf 139646433312779) (lf 14026940553) (lf 14026940553)) (node (lf 106115691405487) (lf 981894675969933364) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564942032) (lf 134706147426312) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211553) (lf 8191246156226359771144) (lf 3211553) (lf 3211553))) (node (node (lf 14698373277) (lf 1026906483659014172) (lf 14698373277) (lf 14698373277)) (node (lf 56630151028807) (lf 1026932871938015286) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835916005) (lf 1103490770423824406) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211601) (lf 1044936278552674324) (lf 3211601) (lf 3211601))) (node (node (lf 94569074278532) (lf 12885770304) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124497688531386380) (lf 9150566950839874437184) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023635) (lf 1103486373719425066) (lf 2023635) (lf 2023635)) (node (lf 3383707) (lf 8560172045895129923620) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 85767544340491) (lf 1071971071664193574) (lf 548899)) (node (lf 90067113590792198824411146) (lf 14630469716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 1026930672914825288) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800679) (lf 1130514568956166192) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000834017446539126980612) (lf 918836583665713163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 9150503889449974857772) (lf 3691421747) (lf 3691421747)) (node (lf 1558312547588464722) (lf 1035951066711900256) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3162371) (lf 6493884492663606050824) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 9150359763266782461976) (lf 46732801187861) (lf 46732801187861)) (node (lf 141300197695665) (lf 1026940568519524404) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076771388835266596) (lf 134706147459084) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 8559955859918876213260) (lf 3457325) (lf 3457325))) (node (node (lf 4228128799) (lf 136350985551916) (lf 4228128799) (lf 4228128799)) (node (lf 57729259986953) (lf 1144037459110920246) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742765) (lf 134703730999328) (lf 7315742765) (lf 7315742765)) (node (lf 3391845) (lf 1071953478404145174) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 7674737344151785357360) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 136354475212896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085556937) (lf 1144024264971468872) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315284712) (lf 138002266783818) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 647185) (lf 109960223162440) (lf 647185) (lf 647185)) (node (lf 136902151184537) (lf 1035922479409578028) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 1103464381204840456) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 882780298318970888) (lf 3326217) (lf 3326217))) (node (node (lf 711652314142883974) (lf 102265050841116) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14161600707) (lf 139646433312820) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238713586335814) (lf 1103489670777962516) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3391803) (lf 882806691430170636) (lf 3391803) (lf 3391803))) (node (node (lf 87046200935750735069642768) (lf 12885426230) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128106595147913) (lf 9150449853951027707962) (lf 128106595147913) (lf 128106595147913)) (node (lf 139654017630382) (lf 1103496268921569316) (lf 139654017630382) (lf 139654017630382)) (node (lf 3506539) (lf 8560226081394077073430) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221666949) (lf 94567060111404) (lf 130855843856464) (lf 13221666949)) (node (lf 1433647) (lf 94563637559340) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 9371981929517390020684) (lf 5704933445) (lf 5704933445)) (node (lf 2056413) (lf 1103496271069052996) (lf 2056413) (lf 2056413))) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 3288473613) (lf 3288473613)) (node (lf 12550824107) (lf 1144016568389681204) (lf 12550824107) (lf 12550824107)) (node (lf 139652943790238) (lf 1130511267736879112) (lf 139652943790238) (lf 139652943790238)) (node (lf 3326229) (lf 7305703361494888349704) (lf 3326229) (lf 3326229))) (node (node (lf 101715094462613) (lf 864776894657511452) (lf 101715094462613) (lf 101715094462613)) (node (lf 125907840311491) (lf 1026926274868150326) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 1103472078725873686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260741) (lf 7674521155976508391444) (lf 3260741) (lf 3260741))) (node (node (lf 15235080355) (lf 123157785346106) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 9150503900445091135552) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007667) (lf 1103490771497566246) (lf 1007667) (lf 1007667)) (node (lf 3473785) (lf 891820483057057824) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205143287027277830) (lf 123154362794036) (lf 8560226107782356140102) (lf 9740205143287027277830)) (node (lf 16040583343) (lf 837764095804915756) (lf 16040583343) (lf 16040583343)) (node (lf 696345) (lf 126450951569492) (lf 696345) (lf 696345)) (node (lf 141304358887615) (lf 1130517869235929162) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117023) (lf 1144024264971190324) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913040483) (lf 666609718919331852) (lf 6913040483) (lf 6913040483)) (node (lf 3178789) (lf 8560226073697495678984) (lf 3178789) (lf 3178789))) (node (node (lf 102265185861778) (lf 9150593952646429409308) (lf 102265185861778) (lf 102265185861778)) (node (lf 98531217785703672605851654) (lf 119852807913526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 1130525562327777302) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391829) (lf 7305793440084505690132) (lf 3391829) (lf 3391829))) (node (node (lf 1026915284114751620) (lf 13422461000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 9150593972437638709312) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056371) (lf 1130514568553513002) (lf 2056371) (lf 2056371)) (node (lf 3506559) (lf 828759099599880230) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 1116978477548142599) (lf 7305793452179133595690) (lf 1335429)) (node (lf 102816082649251) (lf 868436) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 1144024264971288648) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 1130517867491098672) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293082253) (lf 1144016568389681163) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 94565114216492) (lf 3959873587) (lf 3959873587)) (node (lf 14832853195) (lf 9150621013826612281444) (lf 14832853195) (lf 14832853195)) (node (lf 3252619) (lf 666607513789169672) (lf 3252619) (lf 3252619))) (node (node (lf 702645114753925252) (lf 1116976278525083672) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 140750441922736) (lf 1144034160575987764) (lf 140750441922736) (lf 140750441922736)) (node (lf 125909316706469) (lf 134700106776596) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244337) (lf 7453160222693544607756) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 12885426228) (lf 6375858207) (lf 6375858207)) (node (lf 7047028805) (lf 1144039658134208566) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 134705744511008) (lf 7315693645) (lf 7315693645)) (node (lf 3539301) (lf 999900282413105174) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630618117) (lf 688139) (lf 999903583229689918) (lf 4630618117)) (node (lf 95119232770189) (lf 136354743648356) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329734856) (lf 112157300260940) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056315) (lf 1103489673596534846) (lf 2056315) (lf 2056315))) (node (node (lf 647215) (lf 981896874993221643) (lf 647215) (lf 647215)) (node (lf 16644513944) (lf 102258474139700) (lf 16644513944) (lf 16644513944)) (node (lf 69825498701903) (lf 1103472077786349576) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260685) (lf 6272631650169745866760) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 119857237147676) (lf 1253401) (lf 1253401)) (node (lf 8338874188302428700867) (lf 102260219002934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 1130514567077117972) (lf 135805726957799) (lf 135805726957799)) (node (lf 3277119) (lf 7453340366678639755276) (lf 3277119) (lf 3277119))) (node (node (lf 87046201075363972785569808) (lf 14630469686) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 128107132035209) (lf 9371954898024021098554) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317388120112) (lf 1103509463061299236) (lf 202317388120112) (lf 202317388120112)) (node (lf 3408241) (lf 1044925280483049504) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 900814492534374444) (lf 7305793463174249873470) (lf 188423)) (node (lf 3154468903) (lf 94565113954348) (lf 3154468903) (lf 3154468903)) (node (lf 778323) (lf 1008926169741606996) (lf 778323) (lf 778323)) (node (lf 2007277) (lf 134706147917892) (lf 2007277) (lf 2007277))) (node (node (lf 5435957257) (lf 1035951068658057312) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956091) (lf 981890277923356724) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332689952801) (lf 1103492968507588616) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293463) (lf 130854232850440) (lf 3293463) (lf 3293463))) (node (node (lf 84122707067016) (lf 7084387479601361141788) (lf 84122707067016) (lf 84122707067016)) (node (lf 125907840311429) (lf 918844280247222326) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274597) (lf 1130496975025029142) (lf 7047274597) (lf 7047274597)) (node (lf 3293511) (lf 828752501322055700) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (node (lf 14631395522) (lf 1026926274868314176) (lf 14631395522) (lf 14631395522)) (node (lf 111830139851395718072385586) (lf 1103496269055787046) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3375485) (lf 828753601907441700) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7379382255801213173892) (lf 139646432870411) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362477615) (lf 8486367059599694495788) (lf 4362477615) (lf 4362477615)) (node (lf 991305) (lf 1144050653250650196) (lf 991305) (lf 991305)) (node (lf 9445881521099734106334) (lf 138004682850378) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14161191059) (lf 109961363914776) (lf 14161191059) (lf 14161191059)) (node (lf 1144019871287689390) (lf 1026932871938015284) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6913024067) (lf 1130494775330652172) (lf 6913024067) (lf 6913024067)) (node (lf 3162407) (lf 666609712812425228) (lf 3162407) (lf 3162407))) (node (node (lf 119859250970770) (lf 11543150636) (lf 119859250970770) (lf 119859250970770)) (node (lf 1035937878814244998) (lf 7114227766) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136355080093896) (lf 134701180551200) (lf 136355080093896) (lf 136355080093896)) (node (lf 3277145) (lf 8191291198819703324692) (lf 3277145) (lf 3277145))) (node (node (lf 10847144907794593103878) (lf 126457259802696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301381) (lf 9150611986836148224064) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224480056518695862450) (lf 134706147704874) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 702645113813434392) (lf 891813892429758502) (lf 702645113813434392) (lf 702645113813434392)))))))
set_option maxRecDepth 524288 in
private def p32286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ce3268227044a00a40669090a36303ec0bf5139834244e28d6c64b0c9a46b28d7c64b0c9a00cc01a8d051a6a46b607d818902f946ae14f82e7059546a61658299135d469e13b85b2a34b112c8514dd9884610846ec51a383460c1a352c0e70d49468607d8d18a33f085413b919d8c9216ca09ac067034e04d28cdcd99032a35ca385c7db0e154666073807ca32f06ac26b51958c9637dc8768df49a17192c1ee8d0b07c200cc04a51938f9e1c0a8c8c1430261463e378918d8f9e1ac28c1c0612305462e0708d84a313051c0da4dd99bba43b46ec51878c96192423684d71bc5399e07280c08e6b1fbc39a4d0b8c9643b41ee8d0b07f2399a8c2c0e101ba32f28c1c03500dd46063ee86baa147177c32890a30f8d45fe355866ea2fb423c3ca51418bbe45043ca517b80a202aa3afc06122e51bfe36287db0d711a9602380aa8d331bfc38386990d4a1ab43af915ca2f31b24060469f81821b1436486990d3e1ab43ae915da2ba01ca8bbc7cf0eb945d60e08228a2e707240ff51718c9644f28b7c64b0c92135a8b6c06f000a04c28b5c04b219945a604982850d761c763ee871ca2cf012403e5163a2c603028b0d161018145963e786daa2c71b6c3e786c8a2c31b2c8728130a2bf0ed42aa47238d4a1c8a8aec00906ed45263ed86d8a287017c01b80db028e398603786a181821a843564e3d84e60dbe034820486070c240da4215842a38ac32686491c7a0bfa10ac303042a1954326827b049e09bc730430386060854115864d0c9208fc1228e011c56022412c836f032606ac0d38e891afa3684894805f01c21c6c18482fea263450c37f436f86de06048a7436f86de3682892c57103e90dbe8a480cb04e637a41b78cf1224a04fc0308303042a091471580e1226208fc700825901121934325864905fe0c240da86ed0d321b14060912922590dbe1818215047e38048a482731bd2072406582451c560964044864d0c920bfc184836ea24b0c0c028912500f9456e3ed86fea2af019403e4303834608548ab82690c9a192471e83029cc339841145159827e06d28abc6550c9a094412a826f039a08a23adc7db0eb5455634c91538dda06da8a8c1b501821a84376514f8c9a192c0bd514d804603248484215842a452e0d191498c9a44de32483069cc300a468cc1a32121085610a91371c0203341348e2b045a08bc6e18d1900a207bc014909086df0dbc09f814d028e35446be80f902690dbe070913100c206d437686f10d321a7c36286ff0d6203040ff807700de14c41b78429007239c474290bb1cc1451e36e87bb0e094516098806f0db2450e3ed86ac8da31bbc3ee86d0a2831fbc3e34e3d862638f289fc0e31d0944f61fc83dca2671a9438342158c9619244cc898d042a06ac2618e88842b1934324821505fd208e023807c8f631fc4269c7e30f61085671e8309132a19344c191371c020854411882722660c4c6d084d31c5544ee38380c10d4a1b3289cc64d0c9644aa89bc64d226b09bc1125133a26236820f8c1f1003e07e2898c1930c9a192c0ca912b1af944be0e481fca25b135c744512b820205fa38dc28501821c6c350c7db0d89134e326864b0c920384142871b0e421a6435086c50de603048948e8909a613640dd818102f544a63258423084239c48768e7ea24f447c6e151258c9a1924891c0c5018e0c1a890c06904e6447e0e5820481070194041511d80d209cc0e58206a2371fd43e1c5bf0d531aa43e150b980d642e288cc021005a07ba88bc04d216d445630b87ed8cda1aae3f686ab0fbf1f7c32850918c9a192c0bf43018c1e424217fc301019a0bfa884d1090e69075e0ea81d70bfd444e0508416a2231f4c393c7e30e4d443e3a5830ea21b074401747478c3619ba398c7ef0e611ca6320866e8d4f1ca418786a70e8d442e3f691098fde1c92883c2a921b7194486d8728a20b04b415947cb8f96177a3bcc7d50ef11e063c087ef0dc5440e32486230d0144063f78780a1ff1a9c39982b28efb1fbc3be50fd8faa1ca287dc1db04e2088a87cc26f044143de320866b0b7a1fb43f787bca1eb186c17082b0a1e700740158362a1e30194076807ca1df0cd41ec50ed866a0f7a31ec68f0c7943ae8738ef707263bb2874c6490d1a1992873c3a5071e3bc2872c7bb0db90df6035837d0a7a15142ff50e3835204f2870c59921bf180c28c90dd8ca21e6486dc7d50fc907460e781d10bfd4366035837aa1af03fc22a50d58d2218f2869c6250c75434601581268f1b1f6c3c650cf8962105a866c065077e0202865c5a90cc94326304863ca18f18243118638a18b16042bd86250c72194c2ff50c380ca03b404050c180ca0ef404050bf84d616d285ec4e709ca1992859c32f216542ee03583ad21730cb41be50b780ca03bc1dd8080a16b01941da837ca1670fd41ec50b1876a0dea857c3b5088d42b6328830d0fc21f8c3a250ab8b5217d42f390a9896a1992853c64507a2165424a90a58ca21e04851c7ef0fbd42861388224a13f18043168515213b1f4c3cbc7e30f2d426e32887170f8a1f9a84cc4b10cc9425e32283d1093542562a99084a12710f406750918c5a19b43e8908f8fde1fb2846c10902f1422e13a8204a113167414085c4a10f191c14f82dd059142160e9826d0419420e32284b9089a1252840c59b07d941fe21684331895) (ReplayFast.packedGroup 6 0x14cc34f4df59bea0302738c5310f9139ae13885b29beb1b248c680729be33a242368d7c8d9f1b3c0604dd99b6a39426e1c0f9024d36f606280cd051d36d61308e009b6346343b84d878c92361a34fc39700ba1a7a6c0c14723c135ee738841f1cfd342e36280c09a0b33ec12e8df0977b37a41318e50975f036c6d047c9a27607fa3aec0cd0b651cfe3f187c90bbd1b06324864d13961aee16f89b48d63192c324864d240e0b741708bbc8607192c324864d16a62fc41738bae85db0cb41b1420380ba080a108d18d0e3d083606d807780ba01da101c03700dd04be0a380db04b64512002cd7b0406033432486cd025e02e4682800481730224045846d2329001600286cd019a19242d98e00800b080c0d1913903260174325864d060600148ef81471b221b046908261006603ec060817d0d8a06043ed86b9012608ac11986bb1b01001618180b90406068c0c9805d041a00148d7813104c2458a106c303025e02e410181a303260334064805d0c961934106817d005203d409886dd0f761b2c0608261040e39442a9846d1c85083603682110d62068c1088cfb030204bc05c866f0326017406086c50d961d743ed87bb041a1bb439f822f0426362c70581b7097a0bb267dc26104b2382a108c181025e068c0c980cd00ba192410883030eba030413085b31ca11d7605c82030326017432586490d8a1b2436587db0f9e1eec37686db026203dc3609205036e12f45c646c199f646b46904303819a1924360421183021b34337819300ba0234069820d0456084411980c10d8a1f6c37683030d77072c68581ee841b034c09782030346064c064805d012647a435d83850fba1b1c060846d04c2390c7288553070104be0d280cd0c9216cc74440b9840602e40d281a303260174325820d1bc639246ce86cd01b6051c6fd808904c21d746de8037038a450c03786ad0fb61a5c6ca8e7907be0c8c09780189b2b0334324841f1cd63a246c3c5530b6d08361068d7b8172033432485b31bd133fe019803519fe46b46934d6b8c963762106c0cd0c920834682c5b322511b0606d91e2841b080c06680c9041a1b0488f864b1b6a43b42368db08d83083436682030346064c06680c90c96081401683df1b3239146fb80890d811d7606680c9223d083610180cd01921d74106846d1a0a154c88f8db09a0b03340649126841b03340648649041a16dc0e58dc28ebb022c36682030346064c06686490eba16dc04586cd08da154c7218d950d8237d23aece511b423804360c2612285080e05c81a5034644e40c9805d1ab635546b58d770d9a036c6828d5f0112098406086c50d921f6c3e786ad0eba35f4066805d0c9216dc2a982030a6235c46bd839722b9080e06686490a8616da05cd1c100da080c05c86b181b646146c540b98172069489c819300ba192c32686b104c645148ef81471a4236748d680fb19f605f404381811b0e1c1c3c786c09b0f0334326912f03fa45d46c3514580ba45b43c7870703fa004c0039144840702e40d28193019a017432686b104c6451c1018d9d028e45b43c78707225e07f48ba8dfaa2db017435a86df22d9451e35882630172064c066805d01b6034c67d91ad23f634846c3814301ee44bc8a3813084071ac413180b90326033402e864924061eec365870503fa080c0078531018216dc89452038172480c90280cd0c92478a901c0b90c9626fa358c0b9034606940c9805d0c96192432691af1b22392406d814700de1ab435886b30fb61f3c3dd86d90de248140988b8d01ea12f490152078c9619243268b8d05be2d02902c6f30dba064c02e864b0c9a051c09880f50972480e0be8181036d02e605c91c1a272033432491c09a0b192c21084231ae643b46b840b98346033402e864b0c9a0abc8d78d9101b6051c03786ad0d5e1f6c3ee86c50d76480c05c825b04be382c6f891b323f608a41158d050052024c0c0817ca407068c6c880db034a39240c9805d0c9611b472190ed1c8a022c21080c08607064c06280cd0caa094c6c0830305151c463c787108eab1f3c3aa5201839a09428ffc0f9026904e603381388ec31d043b051fd86260a428fdc64d047a08928fcc0f9024947de13585b28dff1bfc06051f580a208fc8f9c1cd03dd47c636380c0a3df192c326813101ea05f28f6c0e90515477e0a191dea3d7463c0da51e980ba034c049807123cf463435e51e5889a12e424b51bf80d246fa8eec0cd23b9085e0448216a37b18048de51d3a12203ec0c84d0b8cae192c326801d00aa01448e346cd8c9a474a360c6cd0d82030420e84210846342c6cc51e38b66368239bc7f10fc61cda8f0c05d01b606540da813122ca1bc28efc14d1aa947760628290a39f03a48e751db8eea1d0436151d980d60cb41bd51d780aa04928eac267052145ee074824522f5474e0e9826d045147463c786a2a39f091414751cd84ce08128e5c62d0ca21f4c3f187e0a393007402391c7832205f28e2c65302b60c728b3c0c50192459a8e1c06701f204e28e0c5b31af946fe133911ea37b183c31647838fe21f8c3c151bb8d9a03028d4d1391ad519be32689db0c92292c33782e7138d19be32689db0c9628ac3248a4b0c7e1864261866f0fe21f8c39b91a88eef1f8c3bb51b98c0e0a641544a778c92193453b8abb05be2a028dbc619097a19ba8dac299054d)) (q (ReplayFast.packedGroup 6 0x66c69d86c50d921f6c3e7876d0db6359c0d28d770302358c07b8d2f1a8e352426d843501c234826bbc19b2272356c8f782af08ca378a6b3d1391ab6192c326914f02fe060407a8d629a77022c69d80c11c3e03846cd4d6383361b1436487db0f9e1bb436d8131055e372c6c2918b1a4d355689c8d551ac6065c070830b01821b143ed86ed037a06d426e81811aee06948a74d51867e019432b807d233203148454cf181f6056c8b3909099870c0c33783d30116470489c8d5b000a192c3268cc31996461465c8cbd055e066c18580c10d8a1b243ed87cf0dda1b6c5de8cb501f605f415c818122b12ef607b8141026117ce129820b81d20a420fcc1f904ce01a42f985eb239a082c00f8029005a42440628cf101022ef485891f7077e15525dec1f900d247340149091034a44e4678801f018a064c326864b02fa2ef46b98ccf88ca39e25dec06900fa04fc0c082670d9a44e48f18dd91afa017c14883091b4239440458df122a12d060158368904706945d74703800a333a0fcc1f924191b765a0830283f333c419f80ed00ca195c325864d00fa07e48d78265045200a40be8191238a0a420fcccf123ee2ef432981f9063a1c0c67880ed0db90cfe024833e8e0703b403291390caa0a4c12991ad008e05848cc46dd8c961934148911f019a46c219fc6570c9619348e441f999e2208c2f985f71aa207e40ee813f02b603b403291390bea359c0238081216e0ed419f802f01ea356c6be8703033604c436e87bb0e0a37a48978e009acf195c32a825303220a3c066914e83f333c4411815b01da178c2f98655009645ac85b85270cae192c32681f503f200a412291c69aa333c4411813f02b644e473f8d7d033635446f880f71acd447e32b829105260334122908b8322453a6b3cd5b011635f472880c10d921f3c36d870302612d061e88d6716820abc6e74b4196822d3a411c0ed00ca195c325864d00fa208c00e8049238d356e02f80611ab533c600291f719e13a26034911e9d0b072c738c27506dd399e01683689cc7072c0fa4e5188323a126f8d13f1b4137b630d90a29b8f01940258080968319245a082df16e936d636580c09b1705648cc4d6b8832399a69dc419018203940718d8a9683192c3268b4916820f4459e4d2b876e020268ec0ed019d2ebe07880ce92bf00a4012813c8dff1bfc04b4703855e37a2249c95505c2257a163c669058e124a36ac00519e11ac60aa807c86f71eec36a400586f6001413b8214800b1934002913706f70014325864d06f605fc01586b107be3912358c37b0c961934002817f004600a43588dd321163942358c37b23521ac40ca8d908d632ebc1bd8e0b2352192c326800502fe03ec69a81430e06460c35687db0d8a096c045805d0c92030421086b086f70dec32580050c9a33fe0bf86c780560f7a1bdc6c72272486c3638d1d0d9a192c326800502fe03ec0158baf0e0644e46da8cff00ba19246958e631ae634fc6fb8035028602241bd80c12252135c73c437b80d2017436287db0d5a0dea695c6c71a3a1b34325864d000a05fc07d8baf0e0644e46da805d0c92022c69580c1084244b2695cd2b1af90dee038838506f534ae36287db0d5a01746a880351a553476002864b0c9234745d786c7177a192c326800502fe03ec3819139230e1b1c5de8baf0cde34ec71583d3242134ee045864b0c9a00140bf80fb01ea1c0c89c805d243134ae0a1806e9a4f0c2c0da4cff8c96001432484d71be21b1e8f08ded000a192c32484d70d8d260e4c2898305be2662363cbaf22720014381864b0c9a05fc07d919d04e2470402e86c71b8e33fc6ad8d271bc602240a18d6b1cc11b1e5d786c722720014381864b0c9a05fc01180fb233a09c401591c11a5634ec1c18e71228934ee6b88e891a7539c60e4808900ba14c4738917308421c1c6bb8d490f1e0abc0a1916c9a5734ac7448d5e8927124c85146c7a3c244e46f68baf0e06192c326800502fe03ec8e0919d04e21b1c8c3cddd228b35cc69f8e89855e050c8a24ded800a192c3248d1d89ae484a381c0db01ba362a363c329083e022c8e080052272017406086c50d8e1b243ed87dd0f9e1ab434d87031bda34748c38d5a9a3b192c326800502fe03ec07a913900ba072400c80351a3a0abc8974ded8c961934002817f01f644e46958d5f1d12371a682c3d113f133ee67d8d051bd93a260a19182975f47dc7288005175e099c90b4bafa3ee2ef4002864b0c92485c26b82652426192c326800502fe03ec07a913900ba38047449191011244a436e87bb0d962ebc0604df1a27237c290bc6570c96193490b521b833635f290cc0c10d921f3c36d91919bd201746be8d51055e464290bd14f02fe008c07d80cf01d2064290ac75b0d59484e0cd819f227235da358c4d71c910c0e3588302a423192c3298e51063e368418589e68ecb1f743b2520f84ca033a906d1f71ca1482e02e80c10d8a1f6c3568073000e1f22904c0e92409481e32583dea40b01a413380cea4070e7421a4d8784ea361a8fbc64923ed47ee8c781bca3c319248f051e384ce4672738c05d1ce1478613a85b292cb0c2c4b251df855e45128e0c25d04c6372a8d7c26523f5465631090a29ca30854728517580d2082a8b1c033012d45768c6870ea24f106402e8329224d451e02e912787220dda34fc0dd0846) (ReplayFast.packedGroup 6 0x35468c680769a9346340374d3f8a4a07c269dc0eb080602ba69ac32d06cd34be3288d2b8e9a0c3a690c333066217fa33bc2770cee0c12685c689218d33ee398872499e31aac3354ceb8092455a66bc0d7007a08d466b4ce78ed61f92670c0f9026d337601090d099af021c8b446ff810e1bfa3e4c0610f91334e320917e8d3f096c34f469980c61a623f7c19522851fae19a837c8fd3037c90147e7810e47a2180c64106011f8e2ae90ea8fc301ac69547dd80d62eba097c195025d1f6e20d91468fab021c8b147cf8c8e46aa3e5c05503dd1d1e32087468f8b0e9c87347bb80ce438a039c05d00e501be02e806e80eb017403a407180ba01c22c5c6430b151636321858c8b13190c2c445878c86161a24cc6450931125632284948a2f180c28b41fd80c207f204bc087012d0866044821886ef018c1bb4093810e024a100c061040107fe03081fe8263017c09843d581160f5204ac0870129026604380988f6b10bc84042ab8c0e0aaa154c60705510ab630382ac88bb181422e42a78c0e0a9a316c6010c5919ae320866a8593191c164449b8c8a126a24bc645092d0b3e32382ce859b191c16642cb8c8e0b2a336c6410cd919c632086708a33180c28c45138c06144a28ac6030a29030603380c08f5f1f543e547a38faa1e8a399c7d50e651e663ea87988f531f8c3f047158fc61c5234ec7cf0d391e4e3e787a88df71f3c37d46d38f9e1b4a3b1c7db1a151a5e3ed86968e9f1f6c3b1474d8e9e1d3239ec74f0e791cbe3a7872e8e331d3c38c46eb8e9e1baa3c4c7930f111dee3c9877a8ed71e4c3b546e98f261ba23d6c7c50f691e963e287a48ed31f143b4479b8f8a1e6a351c7ef0d451eae3f787ae8e831d043d647758e821dd23acc7410eb11e3e3c787aa8dfb1e3c37e477f8f761dfa379c7bb0de51a6e3ee869a8ea71f743a946f98fba1be2328c7eb0ca11f963f486508fc31f8432847cd8fce19423e3c7e50ca1177e3e685de8d471f1c2ef40198d46006234ec69d00311a6e34d80188d2f1a5c00c46b181b601743584ccf81ce011c8ab4ccb80d24732662c6072369330e32291e4997b19048db463d8c1218f265cc60921a532d630490d4996303bc85745298c1614a2653c069212908260348208840f01a410346878c921a1a342c6490d091a0632486808cff192433f46838c921a0a31bc6090c6d12a632584a8827b019c09e407f80ca01fa042c065010904de03381368a4f182c293452f8c1614ba295c60b0a5514b6305852c81030194040463b8c1218ea31cc6090c710b6632682d886ff01ac1bf438180d60e02102c3cd04092ef619a90d8950b012c8614a7781de45aa53ac06921091c760028ce68e2f0014670470d800a3372383c00519ad1b760028cb88db71a2c33246d984ee033a366c5a50cc91b2e0ab91c28d93054c0db46c5827e470a358d1eb00dd19be3e287168c7f03748c1413b80ce04ea2f1c25d01c20c2c14243d3808e019c6c543838e3a1c3219fc5a908190c0e09f82b8858f01ac1c1420580fa09a48a541f9809643c2060c0490d6101f60608e3703f2030438191390cde194c18d863f1c5e1b7403e86cd19f501f60fc80c10e0618fc19f8065227219bc329831b06060f4c36e85e32122033406281a500fa04fc16382051b1d178e89c85e28c7f0cfc03280c1227218fc062807d0d8a46b40b046c58cae195420990b7082918fe06091390c9619340bf85e381f605846a84585810e035c11a803d0125160e00c91d10e0d030600285e3018246a46698cf10db646a46c88d35028207e47058e45000a334c19f819500be1b3467d80690cae1b248a740c1a27203046b98583034a333a2c1d1391ae611948b78e78818307e42f186cd19f6194c18f80c119e2354409f82c70b0603340d2863f040a11946ce420583361614070830b040918fe2108d94840b017c045864b0c9a08140be818122a116162328e22840b01a401482048b0707e4329831f0d9a33ec0608d51027e0b1c19f80690cae453c0c880e7010216142c1846522de36722c2c069019e09d472883b51af5160e8a7818103f2194c18f86cd19f603046a8813f058e066c02f808b0b06038418591508b07192c326817f005207e47388e2a858f022c0fc86cd19f644e42c18d55083e0b1a2c1c063058f35c46c38d7c8183022c89c80051996461465c8cbd00be066c18582c7196a05042c181a519d6108406086c50fb61bb40de84b90605160e00291391972017c045864b0c92453c0c081b50de61eec36580c10842135c67542c7800a33146658ca70c9618fc32486550c9a46b407d8cb104a242441178a7714fa06945428a750b0616141638cea8bc707e489c80050bc646a46698e451c160cfc67886d9229e1b6e0d284651c911b6632b8d911a6a05046e9825b000a334c03281951ab61b260c0819101ce02043648e47076a11a472146c981c2022c6b584e122aa1b122f1d1391ab6194c0fc831f000a178c6708ddd1c2e466c6cc8d73067e33c415780e10616354469f8bbd027e1b643ed8b510dda116c0de8e5509c242dc73b45e3a272194c0fc831f060647043378d5b01160f4c6618cf11aa204fc6aa819b0bc603140688d670181178e0fc85eb0ca60c7c181866f07a6330c6788d51027e0cfc03283d10bc602041c286c9077e18dc15d46c9a272356c8e0808b1aaa))) (q (q (ReplayFast.packedGroup 6 0x3aaa750cf531eb23a84033806502823aaa7acc0671ea6019475a4f539eb2051c0a68f529eb33d640a18f84a5d3008c00d8124a5cf0b843a392e5861a1d363a687f8a5c7006c01285a50b5207da970c0cb01860a4296fc4af0cc94b762d3852ea5b701ac03492d98a06156296bc0c3088d4b5612d87c88d331a640ff52d386ee02fc0ff4d87886a361c3b852d1808e039c03f52cf87f64b3619783d88947128c0bf433d867a17fa965c4a521dd4b2602b8368a58f041409e51b181ce02024b7d1b1226d25463e687ad0b0d246e3d6878691e7246c4a888f3022625ba4a8c10f022e24a248dc91b12a2044458552c580ce01940af52c380d2033a960c78103094afe3268664a57b189c33f52bb8d26199295cc2c7078d4ade0248082a56b176c15552b386964ac627c8512a55f12cc27752a78cb60c7a2e7c59109764a9c2ec85cf255b161c955c7b10cd54aa63248d9104294a9e25d8591243a339a86fc6032546437c3d482350f7e171294bc503252d4a962d1809125471f343b483f2a3c3166427c91e10b0d339e25d84948f6b339c3da52a189fa161a94fc5a9015209421aec35506ba00ba5a0c01d16814a76170830ea5370c6c13d85bea503181c94047c18f321f0294cc7c721fa0a9a863d0c700e5138e25b84e2a52f15c429352958c3e13f48515293853e0b9c164529189ee180c851528f886e13ca946d08f0cd94a2e25a8412a5131454943c79b0e554a1614b810f05514a0e14b82a8a3c7478c3285281a1b6331293fc4f90a29441631091048a7714ec2ff527d8f9a49ee35485bca4f31eb439c52778f861f3293ac7cd0f36144a8a7c41f229d49ce8c18588a4e31f3435485c0a4df191c3d442c98c8e0b2287fd0ff0fe51f6639787d8a4db2a14190526b8532441a934c4bb092d499e019807123ce1f5267dccfb056549963d787f2a4c71aa43e647d98fb218b2930c26724b1497e02980aea4bb286c503834913ed496e320859722290b262cb82130fbe1cd416441d983b2076c2ff51bb811209648dd52598396081a92bc0c50889495607884449cff0cb473f5253811610843b152518386079a927c1a305aa05da926c6170cd9492e132828ea427166490952498896125a84ed09d0c59491e27c8516a48b0a0485652438b7e1aa43eb524182963bf291fc783092d48f615c8638a47700cc1f28094a473154c10352378896429a91ad1e70125363e0218d8ea46709bc0675231880e1112917c10702fd45768ae8216a45b072410b522b838a08cc10b438384b20a141c18216a45309640e2822d0431489e0d08101027948960d182d504de0bf2911c2d521f148862c4921f85b6083c16c521d8f121fdc3c387ad0b0e1734335429381d202ba146c293018e0a3290dc4b50152064290cc9b10ace26aa90bc3211c5e13ca909c4f70a2948463cb8514a41b12cc27641298d221992091c129003a048a901c5990fbd47de16d831ca3df18143e651eb81d611128f4c69123cb0adc31c51e38dd6061a8f0c5130f321eca1b5c6070f990d861b0802106d547463e686a90b89473607580aea39318dc2f68528a38f0a5c39782a6a38b17ec29651c38ef61f928e0c4c3092946de16f82cca36b19042cd87c6a2d7166c8b551af8b2e1f7c3d5858aa35b0a5c17082b2a3571f343d6858c8e271eac38951a98f561d9a8d1c507005d467625d8498a33710bc8ccc59b07dd46462838505005d462e0458089230f16442c54237850208da8c2c117030d460e3d687cca2ff1cd437142cf8fbe0a6439a82cea2e70a64167516d839a088a8b5c08b010e10bc1f75169810e06c40c251678896126a8b1c26f05aa468a8acc7690dcd455600e81ee8bbf1e942ef515380a602b28a8c05503e9453e194839722970ddc90a8072a28f060c04951458c1607d28a1c03901ba0e8c039513f81ae0f9c01f8096a26f12cc0c8512f80720e341bb921500e144b61ca83a1206144a602380aca23f09ac2d851098b521052278c4a3211913ae278865d09d5385e0498e17036d43c607690c1809a4302358c30b032e1ac2875c19b055e04c2873c0d9007e0fac04b50e3809e04922c1c58303fd4356078828ea1a700dc03950d189221342866c02b01fa03fc16385498a92153c2ff433786720cdc2ff50c7a26207fa85bc26906264202858cd2106c542be298837ea12b1ebc3c28494a11708ac0f850858386080c89881fca10303c41484e7f875e0dfa73cc41d0ec539de03381a7019d39c630581f09aab00cc03747cb80aa35543e54e5580660e741f58e5180e239268f380949c8f00748ab428b84d60a2a722c26b051d390e0d582fc9c6f09a414842f185e2033a717c26903562eba36cc1ab0db138ae27084349c4703e409e4e1f834e019c36c4e17a3021bba705c6d30d7938061d384e100ee37c68c781b69bd319f46c84de3805204926eec2990591376666291090591374e1f580949b97031c06282fc9b4303bc8664d9d805a07d26cdc2a70e4e1d141864d7189c206da202c5251ae1092e1258664831f03ac0c784050159366639a87de9b2b1d8c8a94d9184ee16d26c7c45b023135ee6bd82fc9b170cb41634d87a31a01ca6c2c6a30e4935f602591569af709dc33f4d77864a0dda6b9c5990f5135c619683af06cd35ae3b684349acf19f413b83049ac7437428b4d5b8a4a0d9a6aac029024d) (ReplayFast.packedGroup 6 0x8486c4ead8b3e144a66cc47508f6232a36ec2972145016e78e805b072a019c0328385071e0e247588ead19b24c2436e84631d651b760338065196e1b7485e4f95896a06426adc1831ab53e460e192d49f1712940bc4f4783de14b27a2c2170e2246ea78ec46900b5360637e81e89ab708d4049431185020c420a1c3a31ca502ae0cd92fc80b7016c88880ab0216050c0328d4980ce1ffe0af88008c7f166432840ab80b6444401a838500d601a403380db029a1ffc0558d491b0206547c88faf1f2a0e741d484330c7e3ea47d986af0d661be437981bf00ce01ac0348f91004e006c6ad83671f1614340e1828103d13606888805b01b600d403580671b023ebc975906e9b03444402d814d01b600d42198fd69a9344441d380ab0ffe444402d806b00d2019c82590111f5e03dc970830906264c3c6c040ab8ffe444402d814d01b60324061806b00d2019c011801b0302060c78e90111f5e3d140ca80ab02ee08ac1628d4922f608f47f890210406070c12f915c9a93008c0648177058a019c0358faf00d2404481b8d490c7e477c35690610e16493c91690209e3b0e9c8884d4980d6008c12d826304be40ac92790188fff35240ca806700d606647d88d6f2222016c0a680650e1a042c1c29309217a139478e815f219606443ff4d49870a030c223911100b6053406d80351e8e35243784f4789b2444402d814d01b606dc78ec06b00b644448358183070a3c7466c83a11e813c76033806b1e3a3424032870d217a11947a3506b830201ac032870d0186019c00d80ad0806101c1d08e531f5242f4232906aa277060c89d52538112072434d513b81aa0252888c05b00ca01ac0338eaf1d720504085815f2615382e01d80d51c15432e0618407088541d6157812ea0df051c7ebcdf100dd3eb611a80969eef140c2934f55a5c23a9618b86649d47070c0fe48038426421a3e4c2e124990ffe39782ac840b081476d83a1208508161ca83891db1016e02d8385004e006c10284b109660d8c011801b024e01ac03283ff1d4a0e847bb43ff872a0e247514205870a019c032820502be200a102c05b070a081406193010881081610283fe80b70ffc02d82058f9201ac0338395074e11947d7405b9fae0e541ff806b00d2019c02d84651f21016e1ff82051fae0e14061806b00ce016c012906f1eaa3e541d083ab01ba096c7d48fb31f9a110c7c58f8707ea00dc0a981991f5a01bc92986aca0df11941ff500d8c5a44441544fd78f920ffa7cec393073e3b923e4c06b00ce019423187c8840b0ffc035806700ca081498c806b00ce0e542328f9c9ddf0e541d3904a840b0ffc102831725c110a61d083ab20d9081625b8385018601ac102931325c613b422383951cca0e747294205840a12dc33284ed25c20e1496b80651dde200c1c782b725fe10a2777c38525ae01ac777930d25fe0adc4014eef80d6019c03287c988ca3aba214c393072a3bda1ffc429072a0ffa273c1c90f910ffe976842909ce0e1403583ff07420e9c98e90688ebf097c3af4ec98b6a414266cc0c326210ffe21483a125da0ffc27284e7000a4bac1c280cb018601ac2218cd91fae394c764912d21960a3a764c06b00ce3ea40ca814701b6394c034900d0186110c002812f055e417c7648309037a19943788407231a35547a04ec980d603246b3906e99b3030c1c2844325da10a41ff84e509ce001498984010cc91ff6412828110690ffe273838500d60e841d3906b20ea0ffc27644e7872a01ac3fe904d074e139c82547fd8d1e1a4c15d4429a5da4c1c1c2806b00ce01940128eef0fc64c847648eed1d5e3bc41cc8ee51f9a3b140e1931d0d261a2c34792e11d723b5c0718cd908521ff266cc06500d633644298301109d1ff612d819500b60abc18581fd0ffa44ea990c06b00ca1f8c1c2838f07123ba498e868b0d1e214c42787d18c1e46f43e8931fa11e19aa98ec4f3004e006c2588362a6373b6c1c78edca6333b6c2348eaa9ddf0e140618eef08854c5677883891dd545be1c48ed69ddf4bb4777931922de4b8e035806519b60e2466a516fa5c645bc98d90bd00ca01ac06580c3004a16a4203828f04463a6c76b931510494c6e0338065071211a475652e3a2de006c01292e3228a42f298cd2ed1dde45bc1c28401262642f298bc6230c6d45be064916e8fb31f649415315845e08d475f5313804e006c305836687ff009c00d83ff06c54c4620084428e2f032c061828e840b01940139207040a1c5a987c2af20c13b2603580691d924042986c3a7075641da983c06500d64c1c75280671eaa057c0a5930b88e62012984c38525ad4c1e1ca806500ce11a474e530589f2164c28a53038a0614a2980c023003612d409352ff8196030c2c085a7051d4bf613191de9f9b14948a84f9b8e4e0ab27adcf9b028e3f326adc0270036356a705c1831c15050e03580671f0e050c7ad52fb8b5202a420b52f986520f5297bc727054d14660f285a10a31382e04a8e0b02314bd6011801b027e0494750514b802e001c8a552f3807201c4978c3510ea61aba7b6c3711ed93a8603380651d414bbe2d386649b370a5c6cd512f864a44ba764c06b00d201941c783a71d9122e69098807a50e0a9a401c80308fa120445c4803900e11e440152ed90864bae238883c9ddf01ac03380651d6611a47774f598292)) (q (ReplayFast.packedGroup 6 0x19146474bcd980e2fb483e8bcca83b15948e8541b8d4a0f12a0cc2810b81505e2ce8ab8a82b167455d5413897a4db2a08cc65279631daa05c60728152a562cd859d15294f2e25d936ca6831a249e55301a6821a34980540f8b3a166455a540d8c1e18545d3540b8c8a50263f287892105501e1408d9b83ca366a8ded1bd25ef427c3e985db25ed50162e88806a38f07948e354038bae0aa2a00c2e119794ffe0f2898ea7fb2ab49e48b8aa56b43f495a4c9197162fbc1708c90a7f712ec99053f983ca4fba285c50b0bfd4fde0f28996a7eb0e941cf839320d14fce10e8252a7e34a24156510f8dd2443a7c8c0e11f214fbe30391c6a7db0b848564c718c0e31c49eb8a9ca6bb4d7411153eb8c0e1ea29f4c1e514354f9e0f282e11b3542762c9909d25614f9695087b126d94f8e2598178a7c307944c25113896a444a9efd0dd25614f765ba935f18ad4d76283935ca7b719348544b21a2021eac590537d83624df29ecc55d27af07949d54ce78bc217942aa4b21a5422c646738b20a6030bcc9804ccb803e332a9eac2970c3e1a8a8d1c52f0a520d7c8d153d3a78e2dfa9e8c47b18d54f3e94382ac8f271e4c8bc53cda5ca4e4264dc47119354f2e311867e8a2f201c28b45618c2215826f6c2971bd94f260f293c7852e0a9a19ec33b06790ffe1ff86509527164c5494a558b2e165452a51c7a38e1942628cc510b42167c54a4c51956a168c6284a938b2e165454953c580a202b29dcc29727714f0e13d824ea6fb0b849be53c184f609429dfc34d022e1f949db82a90ef64ef62ee845ca77703ac05653b983be0a9a2b0c5610c594ede396872f0ef619442ea845ca6734ce422e53b588e232529d9c33507b54ec61e0804d079134ae69587f8a6034c0434153af852e113485153ad96ee0b8463453ab8c8613e42c993a9a1ba14524a8c64309f2164c4a853a786760f7a9d2c6250ab54e8e30c84c319a54e86344933c917b016c45e48bb80b622ea9cfc26504514e160669384a73b03bc040539b80560084092539986b24bea9a2c64126894e5e21c80cea72b009c1ef53938c121a3c33253918c360b84336537b8f121fdc335473f8c8613f4308873f26f54e3e323860724d54e3622e938b8ef61e7298cd3190b92172c2c6891b09354c663ef91ab22024c629c4d0a522cd4e1e0ed81cd0a514e16114802d07bd4dae583936b161d4e0e1ac9296a7030d04293537f834204040bc537d8d4e4a0a9a0c2f326814dee3e9862ca6d74dac58953698ade140c9b453798ef611729bbc4f70abe166493a4f778ade3dda9bad1c308b94dce26993718f7e16f29b7c4330b794db630b866aa6d7173c58453698c4a155283ec4bb086641f2673c44b19cd1f8e26192e68f8b1f8c3e25367a1fa1e129b2c02103e94d8e2f08664a6c345ec0b153418d1a4d02094c60902514d7e14b9294a6bb0734296535b8ab6155c2b990d8a6b310cc61b5357886e13a29aac43926a70d6c20b53518e5e4a0a9a7d187269b1eb43fa866ca6970d7c0f6852ca30719048c153498c0218145885347a1fa4a0a9a2c5670f521f4c8de51ab8c8646aa435c05b10d5460e8c38591230522de02d88b6a66f180c99b52b38ad24aca60bc479182d4d0e23c8c1aa6831a14341862722514cfe1d9855b0af14cf63118682a67707340fa53378c86164c99b53398bba0aa2167c647059d4cde27c91aaa66b181408b91e2a6671664650533188924a52997c5990b222caa7aad14d1ea922e62af88b89b0f037c6c34e1781aa385a700c0df1c01356e0708d5aa65b185c29b46c981b61b227d6c03d1f59494e030925288530e5421452b38b264aca918c0eb246148762c8921ca4a300dc9284dd381b2374a8a3c03b228d470622691c09cab036472a532b82b60ae23f3c0330fcd0c0630083009f6310647d8532984ce2fda993c1a51f1544ee01d913aa5f712d497d52478b26491a992c5912541484e2af9212a64709d491c532185c21d1a6b3c1ab1acd1f8607687e08fab034c3ea531d8c9619340be802b02f60f7c0d1807c8947069425153178d124c5a8d8c047236113c60d284f0831f013c0c751038d12440a989c3fd04864c4c057802107b54c662ec849aa2e702248b95313818e088c01683daa62309c4067530f830e045c468530d8c821f32985c6410c8a2372984c08b2106236a971d2e310554c1e30386470f994c062f882d8a5c74b8c42552ff8cc6196c27652e38b1e022c04492e30b154bae2b78636a5c7163c3218607230546be32191aea5c3186433552d784ce45d296ac029003a07d2916c1cb041146ee06e8698a2f704ec7118164a2bb03ac058514b845a178a894c2710b611a668a58698a2231a2c34150cb80aa049a835c5910b3616646284f538b3a2a7a755cf531d563d4c0a48eb4a06f15a481b4c9f8ad215942b58c9e8fc741ac3f1506f81da0a423e2d06b0f8a3bda835c395261941864fe90378ad628fa815c34d069627d2619c55f0ad2159c6194c2f9862158c6174fa980663ea2251c1090945408602383bf23613fc607391288243012407c8155024107ce0e681f29faf142c0174fb1864e0f8c1ea4faf8a820dfa7d4c0d3246a01ba5fbc54322e92f96022839b0a220d425eecbe517ba11d45fb4be588e211ec5f24f1d8cda1fcc39987a30562176c29c4eb388ee11f42418c6e9d63) (q (ReplayFast.packedGroup 6 0x313425b82e1179922a60b788a8926350ac9b68ba09153078ca19856f284a18d445485750aba24c2473c7f111ce2aac5408abb27f629ba473c7f10f7e239c626861b0cd931365c493cb17412f4e014802d08a924c630389310fef5054a1a8c4909761e243fb859d26da2ada498cc8f0f521f943df878912622a464738aba9263312451548e7a6b2422460348a98b5e0a345f18a9f050240a20f1d43303c622a4470c16f28c122a6a1981e3262e1a24a128a910c0e157451a888f0c8649da447c98f050227a20f1d43302de47144478691284a2a4445488e10d22181c3d487e50fe21e245e981e3170a0a5c30d88e723ee19b2473c2b7220e044c49841e38c0e1f943c481e291c3181c3f28789190122a68e2860711c1223e0b791c50c0e223c54887e50f12239c64088a917a731349ae8c829153181c3d487f11152181c3f287890f521fc4225909717a5320662f8c3b089a425a473c607238a2a44470c7e50f1231b46408c9d03c7112c0f1488f82de47143039433284a286447085910f5219443f287bf0fe21c643c488e7288a223c454cbe927222e12447c60702de47142d285910fca1e2432887190f521fc43df88d522ce0f344478b551152186c7a9866d0a520b6c43e488f896a4e444478a6d1ea60a04a2654458c0e47143f287890f8e1de43d487bf288a112c8b383cd28a9239e0b788d5096a2fe44738ab319060a047a9944f22cd237e25a844f0502513428188df1ea5515625a85a50aba15d431a85bd084a10342098341031246c422e81650226241a470c4b502de23548e2860719022ac44708bf508963d4c140859d0f5219443f287bf0e321e2424d944f879a51362ce85a50b8216fc212855d082614a404681df047151165528be9050215bc31a828d0b5e40a2910c7bf0f7a134c847866b0ce217349104b25962211c4592543382de0782a15c61b0cd5087e3208643194907860f0821f28562c723ebc7d70f4a14e2a15c475160d087e0f0942b1622087c5818b252692112ca268b34a857087c0f0934928565174a19848728134e5457c83d1281150ce2438b0ea85711d4584541196462bf49ca945d28171f943ef87890f5650aa0f0c21f03c2502c51647938f2615b2a05cc8d2866181c3f2876b2816112c64d941114260f4485384db07da116ca27542f852e441aa08cc8d2816326c225860728661f943c490971895502e646860728661f943c48c6f18f63104464c3d1210507860f088c9090e285a8d5c65b0a5d23360e69444919311d462f41e1843e0af423a81e08b47077c29544518a0614aa227d25b09fa48820f1c4c3092d07862d181e1140e287c1e8940a83c3168c3228607070a143446688c9153631b461d83d10fca1f1c3b5878921fa2de414b82a703c6078484b85d9089e11448d5869704661d441a983f08b4750442d18595153d504661f8597151d49268529248a72b2954a2a8a5ea70f2be4583936b961e0f449b5535d8896425a934c01f005a0d8a8e2c6450c863202647c643191d31262259268952331242ca85971521312662485a315613d4e283850528a53c762c88f5291cb19143218c6491ab12d42d28021014a0d7ca24487da3e607bc43dc2a105b121e630d8f1c90e7504463e485781960c1210fc16f043e0d6415ec2bd08e211ec9ca480580ca058a18ad38706291cfea2882d8857b0af423a88d4862b515ca2942bd98de11fc60a421f8b4a0af47a38315043e21dc43d848710dd0c562d294691e8e4e0c15e862928ce0194035885710e621dc43d887d10f20f0c2ce84bb084a50ba15ed425096a169418a868d100a4e0c7a39449043e0294011873f11ca049415e8ea108f62022472c06700ca0aec0b14805862a12d42d288cb100923562398c2a9197030c9ae48059e8e087ea1284b50b4a5124a3380a50be219cc10f82d8862b509425a85a528d24e0c34a8f472892029418a862928ce008c39f8125057e3a842388804862b16947a384b52892029410f946b270650943149467287601940338163062a0b640f791c48e7f181c47288cb11aa238444788df08960a5c2b1873ea8cf12d42d2944928d60294a1d9452a72b11e460e535da72a519a10fd35d0196087ca29546b82d61152a34c5a528d23d1e01680210a0a3d1aa34c4b50b4a512405083df28cf111c206546590ee514aa31cb3709762c6aa30c6232882517e0d284d0a8bb19143218b1aa8b712f425c8b1ea8b32c5457e8b23164e48761e8921ca8af032c11154558b462c02a27cc8d0c0e441c2ee8297289d514e0b5802ea8a30a84151802ea20f181c8834c8d8c8a190c646544f97162dcc5d2944d8972429aa25c6450c862fb2a24c3df0829511e20a80eb088d51161328222a88709c434050fb85b243ec2ff46d182321b440db54418d1a0bcc341543f8fbe440484b543d865e0f6aa1dc60b0c9a0a8428385fea8730f442e754158b225052970c4bd25c150de27e9221249950d62c8859d1555505e2c89416a86750cc2ca8597152d50ce55c85a318b150c62b7863a952b164454a542f8c1e158c87b52e5a5ca19b2a16c4c325c150ae1e894298b0e176484b4bd397a64e445b65427a1b215629e6cb7705024eb49e653838b4a4e0aa12c60b0b4a4f6aa11d39105c24b92a10c6430fbe44048ce521d889a130c90e8494a83f07440f7507d8b0e17343364c8f8c82) (ReplayFast.packedGroup 6 0x2a543fb8b0114be2c3c572842f050218148e888778aba4c5a3fbc3dd28ba1fdc5838add14ae2be414083d1085e502473992551c2521be21788568fef517454a89a30c0a10bc24287f710ae19dc52947f795b219de2ba931689131ea48538745096e0c3416d933c889f0a044f2428383c6113c59182830cee113c0f082830aea078c54a9463161e21bc3fb8489123921be0f18b0f0c0a2cdc6478ae50f521fc49908acc889f078c2278b15050619dc22781e1152a0a0c64781e30aea2c1c57d8605085e21bc3fb8489123121be52c885715bd1c6614089e6889f0a0c0f1844f0e3223540f085a506b215d429385070a0a519238cc44f03c62c243029410889f0a0c227867786b223542d281e10aea2f1a227c44f03c62c4c0f1860508962c14a2d90a6889f078c9c38c8f0c0a112c52a84bb0fbe429c847942b15890a0e0f081e3089e15742b786770d22509454a938705062bf45918b15164e2bc41e8842d16421ef42de42838e32269c141848528722baa33bc44f0ade157464781e30cee2c8c5708b0914b6164430284c08cef0a342d78c8f0cee2b7478e8a5715da10cc1408e2723a119de33b8719890a2bd233bcc8f090a18145298ad90b2e130693188e6889f323c0f18677089e2354465835709822c9c5918ae11612296c43b8b150b221814a2887df0f52194488087ab0f7e1c648b383cd11bd130633b844f11aa232c1ab81e30982295c5878aed16262c1c4378add1e3a10cc14084bb28a248842e044c18cee323c0f18605098229645778adf286a21ce2198857850249c2260c4850c0a078c5298af715ea165c42b444f889e078c57e844f03c62be422781e315f618142278677191e078c9ca8b0515b612ec3ef908f26422b12227c1e307c2323c9ca844f16462c2458a86052815113e260936b07c24e54242844f15e919de0f18691284a19dc5788473161119de33b8aeb090a2be233bc4c10cee12149b5467795ee50e457a44c1960e1214577444f87a21814a108283890a2bda0f1c16f28660a0ca309433050613040f1844f08e21fdc33b444f991e113c0f186070b2a1f7c847910111924b84517444fa8660a0c26081e328c21a44a128c8f089e316c61f8c45152a181c42bc7df220231223fbc2b71969113e3489425089e1a443128636889f323c54a86070fca1e243d487f10fee282430387e50f121ea43f8844b089e4f723fbcc43089e30e2260d4330506078c0b78691284a15d42ae9461152a181c64787a90f7e1fc42608607191e1ea43df8793885e16f2260d36f181630445af84bb28550a0ea198283262e078ca198575098211c423c8bc88983078ca1982830d1250942ba855d152a181c3c986430f521efc2608471152a1ea43df842f0b8a0a044c5479388e24d0a33bc47d125513064738988862b0f4430386430fbe1eac950428382de22a40f194330fee0c542988677050628bc3038c8f152a12fe3f2878919850a0e6478607152a1f7c3d587a90fe21efc315850d10ae21cc8c58931070a222c53e8b5317a2229430d942b085e19b426084bf0b7a170417482830f2524c63d487f10f7e222c2428bca91174e445358c3716d521ce54c93cd17b5215e3038a950fca1e243d487f110e50c563fb8c8f03c6181c18a8a950f521f7c3df87ab11162e8442b8607152a1f943c4844b12624d7462b49318c0e1f7c3d58a81052e24c2540c7df0f564a54498ca6f16e9222e6478a95126121f61ae852690af311c5578c3717e1113ea1084bb18920f449b68c3c862b1fdc45481e30b4a23540b3844f06b23d1c29383150bf63d4c42b82d8889f164464786071522113c6148c8b155e2fc421982812839113e64788d50b22232c548835702d6059c2d2860710fa113c2fd94510a52222c0ef93ee889f323c30387df0f561f943c485a511aa0c5416c83050196468c0ef8a8127de113c5c34a918c0e1ea43f287bf0fe21e245488b89089612145b3935f18692e2663c8be715462e2460f4a91897631249b68b7d27222f82465c8d5096a16944658f530a4d24c630387e50f121ea43f8887310fa24c414b939126622faa498d413170d21f654c8c6317b64eb492d4873a842312425d83d1179e4c845b447f7991e22a40f186070fee19dc54a87a90f7e2a4430387e50f121ea43f889308cef50cc31292db0a061694a1288d50a52149c0b3835728a621f40e586770aad1fde64786070fee2a543d487e50f7e1fc43c4887317da2a466038abb186e316a3fbc5a511aa1fdc5e68a908fef1fdc78e4bed952a31246228bed155630de2179418979b0d645e3c52725da3d4a548cc8f0f521f943df87f10f1221cc5e38c49186e328c2b28a90978f32245f68c2515562e262b288e6926324c46248bed28022e22498cc6517c64fec5bf48a9a86624c445485750aba078c3218607152a1ea43df85bd085e10cc5e388e7150d2e866218c6918f229be1e89324926305bc0f188d528661694454856f0aba24c42fd82a103de14b41ab92ed28a124c62c886430c0e24c43f2878914de2664540cc49131929be32186070f521efc53788e713e529be32187df0f561f943c4844f189228a2498c6071316190c3d487bf1262239c5f349318c861f7c3d587a90f7e113c5f088e7850216fa454c16f286615d4454843f152a15bc2ae81e30c0e323c3d487bf15221fc447385af1262))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2e3a486808677059c345864d0bde11540138d2106762b2c56cc2f928860b62565c4b3158a103c05080ce958b10ec0674ab189862ac248dc91b212d12662c3891b09312ade321943e9567501428a45098a123f5a558c44d154b1f943c484968fa3159c3e84807900e491a54dc1e5052e2ada54ccba727f22cda160c13f05811ec614b861b0f5d145e59c93c9175112fea1587b10b11078625f81e11532145c23a8c6a9533145c0f084bf090e286a28bc4bf03c2145c51f492ba3b610d22d0c5670b42180c3d487df27561efc3d585bf045a24aa536c2591e89297614b91a4897f12fc28b8a5d08ea145c51b4a5d98da31bc54d8b0914da297225fc471097d29b62d08593153d12fe28b847b097d29760f284f90ace184c84f44bf8c062a8463d85a10c8605bc25f8c6694b7180c852471583ca1c52452c8a5262d1c5614b84f908922ada28bc7150a2e07845184931a51a1ef238ac5170e2a2c8c5c98ab103ca16840b791c5052e180c94c47e385b61f8a38ac51702de1c5432184f928c224c452d86030c3211342618a5d0cd61fcc54889c094bb145c4d44a5b89f2164c3218b15170a186414b86032146112462f49318c06320c5628ab28fc7186422684c3247e1ca238ac517153205bc27c85930c86180c56f87e30e2a2a9453682e127451c5628b816f1532180c321859309f21c5456f945903ca0a0456c85930c86180c9f7895107a22db23f1cc8315c22aca38ac517153205bc25a84f90c86180c52e871514b62acc5528a6d089a4e4454887f28e2b0a0456c8ae10fc60794a1684f90b261fc43fa87970e2a134c35492470472161c49885c08fc71f8c5654ae189f2190c3018ac5972e2b145934ad9962a2e1456c8d9a94bb190c5fc8be915c22d5430c844d0986297256fcbf917d22b845aa8619275d2b665c282e119052b160f28297089a2ade3108d85278d2476344891c9533145c30186430b2613e40b78a99156e296c5528a6d08962a443e34ab78a2e164c3218603262e15749eb84c115c12a663018c5f16122de454c844d156b188414b8d84955702947ca4a9995364f245bc4a938f32484a548c2970c421eba547c4b719a5297614b92652855145e0f0891914ba07840b78517191e2a4454984bd151d2a4e0f084bd0a2e323c58b86190c0e33c2548cc8719861e243f28607165d297628b816f191e29745484931811a0d041e6893094bb180c52e4a918c06145c0b78c8f152212fc5574a918c06323c3e387df21fa44045488cc3163d2a460f293c719862e32547c61926f6330a53fd1f10eca3ec252ec4bd0c3233c252ad10b278d294e9a6892b89f21622490c28125cd24662c8940e91c313f451d48738c864f7a28bc8e103c2182428b868927b624640b789210b1e24ac4f58a5513221a2430493db0b1e181c43986071846191443b84c0925724ac5298479130d294e14081e50c0e294c21985690b8a2a3c8e84a53950e079430386510e5e4f1c4dc492b9256512c53f4921a8ba163c4908ae315e6297421988570c0a2c2a490c9211522294c52b4a919522180ca2e84c0952315a44d04a8f8f7e174c9084a878c8a190c6124a8183ca201c93f492b925629ea53fc60703ca1f1c87e8799054e176c14b85150ad22d3253cc281211212241864a598f821712529c48514a529563228643190924c6212840e9257121453c492384e2440a490cad9090a2b7248cc16f02ce4c5c2b989190d120be448ec4d12679246626885b12681237e00f8de291970cf41ef48c9a2ce21be48d85868a3311749c592b08a2f145c437851903c2305a452c2a70aba4a2228bc86f0a32078444588a51836246446f88cb0ba6175c61f83490a2e078432686890c12232228bcaab03ca145a465c6031195237e344860903c2237a48cc6030c8a2c3c465c7c721fa2a7c0f293d2914b21bc0f0888b123222941a486430c061f1c3cc88ca92331464437860315da4c5c9ec8a88914b190c30187c721fa2be45b493c9151d0fb61e883ec90df14640f0886f090a27f2437c88b0c121a2432688a510de232451548df8c9a232458d486f890a190c30287c721fa1e64437834d119721dc95848c9895e2322452c6050c8a22942428b651516471c57a48a5890a112c32286050fca1f1c3b590fd10de0d341e890a709b60fb2437ca8716be4f24575451991c2182434481e10c9a4c5c2ae85730b5619942578519145621bc5838a99114a3182454c297117121be302888b134e237c51386431195146698b855d0a32287c322888b115221bc3038c71062a237a437caf91616295c217860310ad146632293170aba222c302886f12321f1c3cc8a11085e474428c8ab505022ff228cc34d0a32144c27b8ab69233222c5808b2b14be0d3421790de90df112c30286450d124c5c2ae888b10de237c1e889190f52429c3a284b7267a0b6c26e830e9233181448c8b5726be2fea48cc605069a4f5c9588a7f0f2a1eac99248df93124f5c506486f8c0a19144d1899f119621bc52e48cb8c0a0d349ef48c98b561992454cbdf15ba29ec452c60327ad222e5498c508fef1a24311923c8e93193487d428388f211f449041e182de07820f1c47308ee248a0f0c28303c6509434481e089131aa43a441e38506078c54a943328ba1fdc5918b1515fa2c24225860528c2296c3448ae1050212223fbd46128ba) (ReplayFast.packedGroup 6 0xf1a38dc0e5083a1c6a613d3730b0d309602c8aca98470fe48f54c1b8d1e18da60bc067020200ba609c25b237530462c8859b1421302e30d90ff0e8d301e10d81e0980b16a41464bfb80ba37d25f8c2c7005a08225f7c3ad23b12fb61d083e71ca12fae26e81990d912fa6080932697c70c941c48be188b60d3a5efc0dd00e51ed62cd87b497a3045c94142cb85320b2a402c06710092f3e86e8eac979b12c49ab4bcb8076356a45bc0a9116d2c262588b08979316a49a54bc78b264ac25dbc0d71f592eb6347920c974f03548a3467f8d1219fa591c5a716451b7630386dc974b190c94a4ba180be4582208c62525d5103e2088663081d2e4e1ce803900e11c1638286b3171b01bc00381fe9713012c8864b8785120a1c0674b8580ae42c233fc6230cfe09dc99e407f809201fa5bfc6270b5a1a025bcd11f0d092dd608b91b896db015c1b14ad995b2041c0bc4b6b85ee0bd40674b678d160bd4340826b254d2d962c8859b18b12d7e25d874696a301340414b4d818e16ca5a4c0e7015d2cd625b84ec964f0f6403e4b238a0e07ac2944b1783222c1e07d91d695332a646044af585322bd257ec9a513420d1c4d14af585be0b2a568c2dd15a12bce8e9866495df00fc6e94aed839a089a572c1a102752b7e0d1817e95a700a48aa4acda29a064455d80fb2342015c03e8acb865e00ba564c3d90a0a0cbc2964ac389ba136c7ee4ac184de08a2540ca8114c12aee01680291a322ad6903807c8d4f1a9c1534ab18c0e4d22557c273040d2a6e30d91ac95332f1416e8ba894bb11342248c669243248452e4a8d85be2d22544c03500e1277e4e589df05ba27ca35dca670d7626da082c1050bfd2a0656a8213166929ee0298d3a94e706a40b145b7818e16da533c2e105ce273241cc05b1071298e13a820694bf054c7004a5d976e0b9c5ae4a5b85be1ca439b82cc94ab11c423c8aec94a302a494542cf8c0e0b3a141c4710505293e1528d20925f015c0924925975a0b9c5a8492185c20b7c5a549138e661fca45ec4b3272522ee07e80ff0bfd22de25a9108910b29549c8486b85be493242fce1923a11f46067809f12dd1ef616f899c8f0b11d44d2460f88ea27922d0c47513790bc656082e715a50bbe17782f08a2f168423985168b4324bc2408c1e8a2f11dc49240278036009c032806b06d20f0a245c01b004e01940358369078d0aae15581e109661a4c276816709e610ec24581e10d260bcc52f831f0be23914340448b82de135a180c1e527e10aae15589190a2e180c0f085a102de0c049a28aba8603180c32184f90f7a217c18085670c1e122c27c86430c061f4484e84b708ae13ac21b8784860329441808a4e90bf298c5398aaf0c2a29723decaa314f629a4180c5670601168615589190a2e07840b785a115de122c42f87bd10d62bd425b843709d51ef6a0689190f7921ae4908ae490bf323c54c45a18c861682180c2e10601201e15d81608f7b159c5a6451988fe120c489451783c21a2c259928f09da14643de84c90a2e11d423f8a9b15d91ef623a847f1511146623a847f1835145e23a847f18250aae48c82ab0a3205bc56684f9043e180c3de8afd156a145c14b8ab117511ef610f8603163a2ac459c47859bda299a38ac34b10e514660f082ab0677059c0b78b1685570784155833b0d162a84259847315190cee15581e11646217c0f08519262d0aae48c860306760aac59a8ba527921cbc0b78c8d0ca10aae0f08785086e1c5434584b30c9a1ef414a85e902de2c9c332880703ca101c22684ed032212dc085849726ce0aaa3dec1e10c861e1421b88bd0e2a1a2c0b78167158a201c56f844d096e296a3c2caf103c11c5657e8b108677078498b8b23067622ec28cc16715e615ec17c85ad22050cee0f0868b262e157459184b30c9a4e4c48c86030c8613e43de871506760a540b78a811592112c27684f3096e101c0c8810b092e14643c2834b0f5e188456147158c86180c435805b0e2a22123dec4f90c86078498b855d1646246430188b706760a540b78a810f7a2c1a19dc609159605bc0b5833b03c12d4e1e493b122ad2d360f291bc90bf016c42f4b37846a3ea2566cba5180a32941708acc95c3031c0628304959b2ae459a8ba5280e301252dca5b092d297e0f0869305e60c7c0b384b305b20994111802515c1248659b8a5f12422b32597c26906092cae320864318f92bee1a68afa956b2fbc5568b8b1922501a28bc603156a11343e390a321fa186428b8abc95fb05bc57e4ab588922ad257ecc8d154231ec5c08c67089a2bf2593cc8d0c062c7459a8acf089a13e48ca4b0f83ca262a577cbe318fa2a7c5878b7f05024f9a564c4f90c86180c5648aef089218848a092b2964710dc57847bd95ba2b1c140844d0c421a8c3de85be953713e43218b61089a2a6a590c79726e12c7e30d82e1163d201e5568b1d1716309c0f282970696201a58fc28125c92c6e3b2876e962b189458a4b178d1e135c9064b158d1e2c4e2b986368cd71864261844d247e19aa584c68f251d2c1634791e496030b8488a4af78fe219b2565c1e10d1618243118acb05f22bda57ec4f91537180c54d4afb8696303a55ac60317162ad49fe4af782ce0784579cac515e31a2c575c4b309e52b8617982d90d160c7c1328baf09e52b7e17c82d904e21a12546d28f1519)) (q (ReplayFast.packedGroup 6 0x31401b808919f233d48988f0f07224cf435986f30fde02ec1308f0b1e32152c2a892f11dfa051c2368f150cfa359c26a830909b206f2978c13d020b040c08247ef8fde4bc2898c0f11e2600dc2a38f1707524cf429886ad22b644c49cacf03254f154c78c5131838a097c0ff4d85a26201ca103c0f11e264eac06880ed1d2203c47898eff272a3c0c0638d851e1e4a9c1034d859dfe03b47488147032a01740788f1301a20e442368d851e2a46349b38f0b1bd23c629d5c41908363c446308f0ea72b02240a3819504be1fbc97e841d1e123c2c78a8f1927170c4c6b35387827e051c9b9c1371df94dc60a98076a6bf03bc78980ed1e0e0edc9af4d1d80ca34729b7c18102ed4dae0cb825d0ec54d9e044826122f14d7e2dd8f169947095c12c825b1e0a3c0c6518f18a6b300dc99e5357806e453a9a6c195269704f477e5349805a4362009c01303f94d161df8084a68716ec783533d81be01ca998c1971dfd332e6658080a6470ec492344e78112139a982d2251e094bde0ca92f1a44e3bf28efd2331e09431e7868eb587ea50f2007c003001e431a6b8c5bb1e251286250845497873bf492091de97830564784453f8bc60c2c0cb8d708a7714fc29d4bb3875e3eba5d8c09f03212e8e16f89d296b32d645e182dd17452e7e5cf8c0105ba2f025a3cb4716ae0b9c5d94b4785c20b7c5a24a9996b20b8416f8b4682973ad40a58f849243248454c4b5596aa0b9c5d84f51829605440a98f50a313036c8c452eb998e0c2c6684f5b9eb63b62970d2e11efa0f9c78952e187d60f8c78852db9aae11a46d752b399aa43ec66f4e638c16398a958d3230aa64a9e01682c6a54301641b4526781a6499a94ec04f024d43ee029860b21f54a6e02b8126a1f70cbc87d4e678c16007c73352998c120b0c69852898c124a2494aca1908ea28da944c60924ff11c423d8a20a07b286c23a8a3e9aeb11a42318d749adf40f46b752719bce14cc73752658c120aec71c509d80a642725a1c1a305b123c60d2849d02f506be0d788f083670b7c1708b42835f49940d981af127149964f481ad128123c648388fd036223c25ddc10702ed01fe077807e97072e0c5dd82dd17cd498e4cf93e113d5496e0769247809a0202922c01f005a0d9a8fcc05723f148fe08b93bd220d2ade2ca8ab6a47b0eb429350a98b22321e08b910690df12cc36d40e581ca321a3a6c74d264112561e8859510de1252779d0d9162a0b1a4a8c60312a13b062d490a89d2f16749224e958a663bca749ce951d823a4c1168e969d8308bc1198ec09d9b3c042888f0c9d7f0b9c66946cf8ec21b3a74ace951d7e08d476651a38b4a468a152c02d00560a92910c5a50a4d2a462ca86430c0e11341e88a910f66161a285c6490c4e142a36dc6490db5484620b841306820f348f051f7a3ee087439f51f782ea00ba8f5c2d70bfd479614e810d055147561a68bc6a38f33b48e38e808fab479c3ea51c5a38a2c4288ac391073a44528e9c1171269445688a8e6ca38f0e447364b298ace158c59451c5869a2c0a8dec0df01ba386a8ddd2050aad08060e182009b3b01646ce8366a35b4ffc51842a78bb60a9a8d2c071231e06fa8d0c98b0c164fa28cac31f057545f630586090b014586305804b03ea07340f8865f23622a14128515588b62882559c5991565451e0758442a283450428951159cb6016484e510b84b638a2884c1c321ff096c0ff50fb87f60da284bc3c70792425c86fc40322a543761d683b31cb5429627b92749727037c5c948738b2621ca84fc1ab09d931be4bb811718dd42763058d3492a725cc0898952a12f03ac07383c8a113198432c907d887a13ca5f1c04317c540f623484651cd112662ca83d109313f7630d864105ce1fb27ebc66d22fa4c12623cc4726493eb616e9087061a083c9e14fa98c8613e436e4f5985ba191c8564dd9853237627a9c5a70a510a6e14d82a89e8f137c0dd4f4580ba037412c8db499af0c2c12e8cd69e3b072c8a842118422080a368c0f7032a1b425a4c4ab27c513ee3318250868b011c5a44017956a0cbc03e4009846a005c004870123021be45db81e90b3213ec1a292749ce716942974c038abe2ed630b90f696b3300c5da82e716b1394601c832707ce4bc4715c0d300e51b3e0cb80e30d9d389e13882288d57190c2c88e270f5a161c83e85c90d55389e3fa87cd0b8e19b270cc68d16d61a0a3a6c74d2539384e86c8e01804202026fac1a907b637b6015813c9ba7374c51f855f1489378e51f93f71361374e2b385631475366e025941e9b0b00dc0384d7183761c8637987209ab7054c7ac4d3b8066024a68cc1d122a1330e0ec8220994b12949664ca383a6150c1034c9d892205e2108c21105093246194841f06ed323e0198070991703142214c89835204ea643c1c5045a0e0a527c02d0056293a642d11709e5320e0e181fe99033ffc157903c98fb1d6436141ef809607d40f78c7b8b4e149a638c68f09e531b60718d7098d7140c2b7852884db074c136836e98d33a2402580c722ad319e07691d498c701240924c61866a0b1a62fc3b50101316e1c78e2a98b3017c03082b498af09d48ba4ab398ae17345594c57a5ee18b2628c27524b107de02c8e6703ed313616d87bf2535311e1f185bc8bbf177c29b4c45833e0ba438d4c39a49a45f49094c378aa6) (q (ReplayFast.packedGroup 6 0x33c12b827504e209dc7818f051e160724531853103fe464c38f914b1e0216ec7668dc694c73c649a68f070e0a3c5c6b888b381de42d2382ca631e321c1478783b711663eba382c70527592f061db85470701298e2ae80851e311c1600793c3178204da1fbc41b070e35da118c2c7005a298c78c42239dfa066c5e1408597ee3c5c2a08f0f0a6202140778e9107ee3c1c1188f0304b63bfc9e6842519e633dc0a9870500ee304c35a82230e46320c78a83090616359c7854bf7810a03bc74883f71e0e3c5c7848eff279a10946798cf70e0a054c03b86b50e462fdc1d98f0f27c23c2c6f493ca97ef27fc2bf88ff056e057c4f089a1025626e418582970552187c67d4231818e2fda042cf171e120fdc78380851d223bfc9e684252786054c38280770d6a1c8c1188d49019d320e9ef8284846333cc67b827704e23c2c78285e3046249f2123c197048d02166d083bf004202147d793ab1df92ece09f813724811c161d083951e1a3c3c2a8c32d17650fde78b8cf919ea03c4135911f07ee110c1bb8f090a9703c48408ea50b520a3a1fbc5431e064d0c7488531070a0ee478680391e1242dc77f8f0b01b6328c13186ad24a6456c6418f0086ef110c2588446848f0c2c0de422388463c3c1d993d2816f016c78a8eff1d22051c095815f09ba241a02dceff1d22051c111805b1e0e0ddc0358f0f083e3c4405b80bf00d23c0c78480cb018633e467a82af210a3c0414782471eaa42f41fb844484474f0c11184e784d62eba02dc147016e02f400793c300d23c0c83a805b1e1601dc6b386b306121bcc2a884d90a95088e77f8e911e0e1c1478190e51d22139c0a38222a1cb3bfc74887051e0637a42a993aa8e0b051c05b80bd017e003c9e190751e16359c184854b09b215446f486f30a621c122a5c67d09a9139e13a82771e0641d4785439b894a0f7a007c00f1e1e04049d6437da44a458c34692bc86ef4f7478541099bd23c52007c1011dfa2e842a58f0302023bf408482af1e1643e41bb853106fa43949e18f09001e3c1c18987dd1e264f9c2739304801f0e6c748837d06ee14c487c802b279a43641c2800f24154396134826f1e0e3c149e684e6873704240808efd00520e6c8728f0a86fb44cc1be8f0aa26704240808efd005243961578f031a3b1fbc1b7437d86fa3a441cdc02327860e6c36fc0cf04ee3c621cdd35f07350df60808efd277a0df405b802b27f50df6036810902023bf4356915b0dbe3c4c20e8f191e2a152c78182af06fa3c2c784938b01e51b7e01581011dfa436403693c30766119478a86df087a13540af93170dc3241c238847b12591b7e356915b06ee4e541bec3770a6204240808efd00464f0c157875f23be3c2a1bbc02b058d042601590d902020e141be90e50d660ddc74881091e061b7c7839241279a01da2a5c54b1e311b7e0148267247104261bb8e9106fa439435986df22660e1487c93f91a3a3c1c05b810886ef0df43708775070a0ed41d88eff1e263c3427092e106ee3c1c9a68f189a3b0e1487c8d1d00e54fe65ef8d1d800e07f21bec1011dfa0df45d0c1951dfd0df60808efd01ea04c40a48efe82134fe40808efd21f203d40158023278633e467a80cf0fba34740688f131d223bfc0a3819502622e8487280030d6601c40838109070a0ea41be8f16a47348e478c53fb80ee0e1486c53f189220f7a9eed0b71e1143e612b802906de43e22a5c02b0a9543e6781826304be3c2c78282d51e06096c78393c304ae098c7858023019e097c782802921f20a2417e52538d5e42dc1d983b91e163c3c7868263064a4f7478281c924a603d49f893f984d63c629f8d3dd1e0a42dc78586b30de61ab438593c321024354184822b1dfe085c0a98197058a4dbc0da53dd84ca4f721bbc7611e1a0e1427093e727e23c3c031841b064a11a41bb8efd08c63c642988f15225237a47828f0b0112065c185936b0dda06f409f8c88a7e316ec78b8f1927d3150463052e1a7ce109478892e1083210d29a6d3c304d634729a1c0f12786019478c8e0184d6033a651c0db17cb054c038439ba1b200841cd8f171b4222ce01087e11e0e328c77f80e1066a3c44045832d1e1a00ac9e18f13081e4b8420c84e1073210d4459876d269a1d8a1cdd0d9066a3c441968f0d0646380478992e108323c4c1cd93e71dfe138421a87710eaa2f947808a852685380686c80ef1c014f9e0718efea7c70e0478753d388464f4c787408582b202129e9c4211e324f8c78853c3a7a64f0a9f1c3351f5d4f862f193df8b3a49f29e9c1a527a54f7611d90d4a7b3036c77f53d783b208a29e9c4651e294f360708efe8407037410153cb88c63c529e1c1a11df94ef60a38efe84473a44785830b04ba036c7448f01042208ac1168f0503a6088a9d8c26d01123c129d7c0df17f54eb62348efca75711a4787454b8aa60b1a103cf1904b23c1c2a58206a5e34bc49c3c53118ad4d5e0d3813ca5e302d49788f07237e4d5c78052f184b24a9e1368f04a2630ca41bb50b5876a380485a4ecd876a3c4a3f7c2751e3115469c381bc8a97150c78b80c5018e152c74880ef1a3a4d0c789454b838a077c2a98f0f0a863c5c29880d1006e0e5c039914f0d5e3c442a586f91e0e08b40f48ecd0b760cbc78983f507b5152e0788f130a96106c9538f0e8a973bfc0788f1301a2) (ReplayFast.packedGroup 6 0x437e1d49358a18f03c422350b58d264832528c4b114a1332e0768cca851703c4145509b8cfa469a647c0d3191d38ae0198e2a979b1a3c5e65085834244aa83ac0eb21bd41a699f8580971301945c4502b8c8a4c62529c59314a512fe2c884be90af167442b4fd58c0a4eda7d7c62526b51ec630387b09eab03748a74f1989624a3a614c4a7274d027604e9354984330a425e8c209e2f07c40fa81cd09f53c56252945e9e2701548864b1b88420f8c26f8fb116361fa203fc15b00fd004e8b29193002643aa69dc22f1a753c460d1923284e309c48b64eed9dda0e541c783891dd13bb678883a107323bb2788d069074e3b92787c4b10b4a10dc1ac840c9e1b0efc1de92fa9e1709cc8ba4f099e0a0782783c73305611d3625e874c9e0b16a49ed4f038a1a15e2780c6010f513afe25e8ebe9dff18949b492d91d0a4c0a77ec3cb1b160f22766c0c509a91d360d8874c8f27166c3c947c18d2612cc90b87c08db712c436d4c15a48618b25e3c5a9257d2c862ce87c69263182c97748b98ae632e2380c1e511711a6e7ea8fa1028e3b7a14ec4ad0b4a0f5c1ab84148013070c0308235007a021c380800923021be434d8585176e079c14e859b021a441a11cc091213608e2493c59916422f1a141c9310b79078e14181e3182a12044934ead80ae0d9a748c2a5066d39e69e792129ce73f047c781471d8d3986290857a92370f4448d85869c0313dc4174d7b8c2a35de30091ca9ae311c44c54b018c822c0263ec03f069e31f404a4d5b8c0e1f34328879b0e5e0a9c28a4671a23619c2183c67d035609dc26b816f060d35260ca81b68e2b164c38a4cf78a86315a67ac3591ce5283667a8cf71419347619b90d899f709cc7214cf9805200b493491a306cd33de92e8cf5068e27f267ad02b24b933ce20b84ad07be103a66bc693257d329e3138682993f35ec3414c3387422fac8c78ca2985f1f1c2e9851297ef03ec0bc4bb3809e4eea5d8c04f01592e8619b837e810b327c0424a518bc217ac67a40838096020a424c607215920be1a68eac8ff700ac010811e8fdf10dc86747c18d260c72382c5990abe13dc2de87c10a25052e6ad814a8d3f169c29646998e5e167432842b3856611943a3449f86820f3445b4423835613521cec5a903c108f63228605249108c62d48a50840f060c66b419d8cba06420cdc0e31cf102166198c2e80d303a411e924a80b70fec92f400f83363c0c34c8efd001e01a402d91bf1e02081c953405b83363c0c34c8efd0e0a3a4477f8147001e02fc03480d11e0e03cc12c805b1e323c14787808514ea4bc42988f11225e431a0cdcf090d321c1400782631e16096c7838313016f057c15c405b801e09647828f1904b6329c781400f801e1c140ce806901e6016c788819b1e1e1a6477e8bbd087a02dc78c405b8d323bf4382842100b5067600780bd0d323bf403480d10e0a3a440788f131dfe3c6420e819d028e3c547818f0927164bf4785419d83363c3c78c85530461066e34c8efd0e0a106c2118f1300b7016c78c400f8d323bf43828e91277a1a6477e8ba103360674781800f00d203443828e9100ba1fbc730400f80d2003c9e1808901163c1478881d305aa493c911817f093e2ec20cec6991dfa1c1474893bd0d323bf403480d10e0a3a446798cf7073a3c1c34f8309033a1acc35a86f30e463bfc1428195231216748f1419d80d203443828e9100de067400187fa8d3f066c34c8efd0d3e2e843fdc06901a21c14748805d0ec645e473086ad2326001c03b81ff070a0dc429893e2873b066c78483130d3e1a6477e80691dfe06540788f1301a21c14748805d0ec61ab41ce469f81124c120cdc6991dfa01a406887051d223c2c0cd8eff028e1a7c97e8f028d3f1c14748869f0fdf00dc78081cb1a391b7e063836e8d3f1a6477e8f0b03361c14748805d00d2034434f800f27862ecc730469f8d323bf478593b11e060abc417439d874e4dc2111c3851779042601c839d267901a603487ef1e06096c9e687051d221a641118f0b02123c3c03593c30dbd1a6600793c302790426084819da5ee3bfa084c00f278604f40848f1300d21fbc781825b0e0a3a449e68efd033a14c478c808517ee108c02d419d9e323bf40848f1300d21fbc78187051d22021429983971092304c34f805b80b63c52084c0690fde3c0c12d87051d224f349e1839108363c6434c8531033a3c1413880cf00ce3bf408487fb00ba1d8c8bc8bfb0d5a464c0038077025a07f2084c19b02123c2a0cec7ef1e061c14748806904b6106c9e683910d3214c478c8cf91e1609dc67d81091cee3bf2084c19d021133ee3f78f030392022420d87051d220e44034825b279a017400793c30ec645e4356919300ee07f409f812d26e533e63f78f030392022420d87051d220e44034825b279a017400793c326621d8c8bc86ad232601dc0fe813f055e4dca3f7c7ef27864b0a034c0691e0d0dde2218377088e33d62d492ba990709b48df82528dfb070c01b933d03d21bf435a420184022f0e01b8d8480d33c245e18069019647f2034c7051d2201a4781806727b23bf400793c31e16066c5d992fc97872f0c78c4bf7872e1a62382c7051e1e003c9e1846926952f0e9e18e0094c701348ab47058e0a3c5c78c934d1e0e298c0778d7094c73c649a68f070e0a3c5c77f80652786)))) (q (q (ReplayFast.packedGroup 6 0x132626493009aef184c6bb40b181d202c200dc01b2621341600d8f1290fb006c43e4cf980363c423e0c01b0f81336600d8cf88a13006c2844c2580363092273c01b09cd31a600d91f69863006c8c84c1d8036386239fc01b0e7d2e1e00d8b8696d7006c5b54baf8036514a565c01b15950bbe00d82ee958b006c56247d180361f425d2c01b272d2bee00d9450950f006c8d1435d80360d724f8c01b241d239e00d92328db3006c36c4853803638ba411c01b1045213e00d8bae819f006c06748478036424a017c01b005d21164fb89fd0b3226e450089a1089218847d448439a0a280241ec3d112a120ee5e382aa9073322c95748358b5243a2186c30d041e09ec94f482d8036189c70c482985ba3a5a412c5a90152094a405c877100b0d34400c3d123c11ffe2cc82ce8eef0d346614489891219045024717895a2f1a244ca8700d60c5e4fd847113ed06fe1a68704823f307457d8c3080d712ac03541058546047a064c4ab09d9030e188848911cd01ae264925c80cf1694867406585aa05ea013c0f12409008e08281368037006c0618023056e211a011d2f5100a200200dc02300364ba2011c01b10023a8415f801b909e20a400d884500ce0194416815f0c2a0a5c08587fe8037006c061914d100a0c5c01181bf108612cc49887168037006c01380c9109e01ac0328cd9258a20e4414882d078e10dc14b883b0b361dda3ffc56720191dde1a088290216483441e41bf890e20f2064c2bf224a2002013c55d00ce0194013815f109e20a408580c91059009e97680c3004b0afc0dc401b905220b4427883900d6019c0328615052e06fc3e987270eee0f0c1a0801b06b220f441d859b241a20d408587fe8037202c30a81bf0fa61c9c00d8025108a07d49e488250ffa009a405c615037e1f4c393880b17a220f20dfc06b00ca18b42ae83c883731a4c19040b3837e02cc0dc40c38186211e4008477107920d608993388187030c41c448b98d23e92064c29722c5030e41e80c3004620b4064883500ce0194245855d22de18242b985750c6a02dc085914d050220a44238825108a4a0c76084f70e5620ec3cd882e8ffb02a42d482548917030c011914d00d601941e4916f25da10dc24587fd1083169c45e40cb8b2e2e92061c023105a032406580c300ce019414882bb10520a5c9768b15175a2c240af89f11076042c429859b0992441c32288408047019c0328023003646ae093815ea2df0aec06449f1819601ac03386670b6a27c25e7c59f09ee2f3a064c0c9107920260cc81b6819311d406492f500ce01940b18808a24b019c0328023003604947554fa38c4a18e2064c8391a16214c4168835224a15cc06580c9060a16d41709040990332047d15131a2de3b52892c63d25d941ee2cc8567182b185460a47d789ee1f5a7eac4f70abe144a661c60326ed17de2ff82d7198509be13785f68bbb3f5415485d70bba4dd283cc575235615d4831c6370bda14aa830c507039614a282ac049010140e68d689a888ab12ac22a4fb99c723ede7db856720c13ede81b8a029f6b0ec485c4fb3865a3ace1d890d886df072c025836f0dbd025e20c83e5086a476c04b46e19d661b82634c46508d2418a1b7d22d18d20dba5edc44d17b531a6634922c8d9f1b3c2684f9788b6010c1a94c69809631a27c4c68b16fd0dbe1b781cb009607d428181ee98d3072c8924131832a052409846cf89ae1a2c340436f98d2072c1de836f04ea46fc3678f89076216ec4f8cf9708d240e2307c60f13e13e9e4cb828113e13e2663483b1222e072c1b782751f7211a483c4c698396012c0328f888d9f445c83d86cf18d23eda7c4c101251d31a688b8c6920a91b3e74292a7070a0ec483d8fb320ba48b429881cb06de095c890841b00c631a47c48fb51f4e022c3679130a54f072c02581f5065e0d641ed4fb39f6631a4827507b8762072c1b7827508d241ea947c35d03e9497e02581f498d3056463440ff81fe432a24ac4fd0929497634584eca4a7432c94d852ca49f01440fa52498c82191c5e24013855e178c12e80130e3d08660e4825f043119d633a84d4a48701cc7158035001d4906303811707fd48f60d182d31775258e1c88c1292bb03142234493892625744b152399322262c1a5898687d30fa41f18586a44b0bcc16c46df8dbe0202037c03501b605340375217811209648bc520d9faa0aa2905c6630cb613ca903c089010e3cba8fec68d05e60c7a695cd2b2499478e23184651f45477e0d290910056481a8e5c0a90b5251228c4c59b0fbd459668e855a90e7180c43951638c2a40322b8c57126053a76281869e967f052474e4b118b2226ba55fc59124f921f6591887c92d30ecc91e4955957e255408b8b3e880b0164202449392ba124a390c0e1050a1c840de495d92ba2c444b44d55a1e64a6a588c2e712ad2b5e0698d5492a70e14039491f81de4d1247ac8f512a604440878b1091eb24b447a8117123d2b465688ad692bb0b7c16e895ca26718143038adca257181430389a4a23716642c8911a973f4d1c372426184c609847fa4b47968e2e7a88dcc931942121c63945f78be217a42fb85fd27ad44360819356997b0b9c65e50f985ce1d1a473c59d11cd30ce01c8c328b1316442c44c038b32300a7a2c0891e8943ae06e80768557143415547b18c821ec2872c41f25f1) (ReplayFast.packedGroup 6 0x4e626bbc6430b2635da7a3c947022e287a79dc4b709d53bfe8d88254988711d46218a1e9c5f46c476347998f32475261dc47b18751fbe2d2938306b23c3c21b87ef18c21a941e14d7ba36243c412a4d3b8f761a0a5edc44917b533662c887a898ef0d7434f4c7380aa07ca62dc5991479310e2c88643021a35ea61fc253273e0952617d2d1256e0642613d2fb159608c25f6c09f019d2e6e07186d0953f034c54f4b8f8d163cea41dc4b510752de60698d3a92e30e144b848e581c6239243ec0e310f92a1e1688a8696ef1a4c5754065834601925b4c5991fa92b362598c708a0b195c56642d18a0a4c42137c2d104dd0ace30c82b29657190c9394af98c0630ba56ec5931f512b662c88c269547033456c4a9f807e2fb2534c56f1dfd246e2ca891a94af00dc358499d803e33624bac0e126d5066e0cc819a8a7f038429f497187524452108c0dd042125b630393d491cb106c62d487d83323d1a416c64725011ec62cc859117351e1623d896c8c5717bc71746018042029c02b94488b073484964456b89e61b822b1c2fb05f2033a295c0fb226d043608685a088b3190c4e3410d9f0a15ac2b18459021a48ca22cc59114864e0c608410d821a1164322864326b205bc515445988b204342ae86010f0a436c14b850305524f1c08581df08a24c0c7a9934288b304342b18a430c864bd497b82970c2a15743008651285e1cbc0858459278e428c0ef84f51ea614a49a1852a8907196c1274293848a0a4a227c1631f9e4d5a0e3c44f131504363c2810d25ea158c4a28a43138a0a5c32190a8821b120c2b59383246604343008c11038e160c328872f278e077c90585708b07191432192f100d628aa0e3c56b09064e0c60886010aba24d44de89c70c86470c0e345018d2613ca241c567143628f44a189c32322045c22fc643285d08e63498f1882e31a341798ca6821b15ac5c7845f021a11d44a7410d88be48cc2b1810d08ea2c32086c9af0c8615ac0868171152a18044168f850906077c23a8af914ae2b74140823888bf158c22f850108ea25c2280c56b021a48cc22f862b02e22a543008f8500d6120c0ef93c70e5e1944322864312e9117e97c856b021a48cc0b88a95084a3e14035848303be117c23a88e488bf18043e387e5248243f43b593c708bd120e28186270aba15c42288663075a49742aa84cd0b5a211a22fc9c714d22da45bb809107a246620e3d241267e48fa08ac47b13510436241856b021a10dc639410d8f0a158c0b88a95090610942ae86130b42043423a893c821b043423a8b2a821b0a5c30087df0ca21f1ca178c87211e1cc43d5872f022a04349e381df0a02071c63b8c3f08be2a7a280caa3188631e422fd33d2549071ea15866d23160ba414b8c5908be11943d882b5038e14042c1462b88ea2562241c62b243205c42b389190c024bc4328872f26324d6a0b8c56b090648cc21e86931f12182c2d381710c922dac41690bd16f20c7a0b8c56b1f1248cc2d38483086e10f4608911b0ac6169c2b586010aba26b44d9899b0a0621f47ee899d05de05c288dd2f10b4215ac300865125f21cbc9dc85709f1315ac9198437090618ac88d8dd3105b10f45b5882d099a3e24423511ba0d618ac97892190ace286c4a191f713852e3e21b8b8f18e74e0c9624b8f8c56159c88d8c730c5618045c787c721fa4c6490c535b88ea2dea5c7cb8f090e2dea639c64318e5120e24192f89fa348546484483890615ac31582bb0aba3e1428185a710fa149c88b8fcf82ca03e40b14f858ace11d450d4b599fa23f3c2368f8482e300ac00e873f043605c40674a9995322d629acc6470c86276a649c47527a131ce639848719254d569d98eb5078d4d36630941a93bf1aec4ef534b80aa00ba5ecc34d17b14bc632092f0a68f1f7c3f887ab286d4b0e961824ea3ef0a5c64347498fbe423c99082e109ba34ba264c6930c4e0bcc26494410d0206943a4456b8ad647da9a2c60b0b4a1b6a9a1d20b14f644da99fc1df267b0d042285339949e0d8a545c5910b3a2a2a87ac7250e6243d2998c40106c14c6650d8bd112854c461ab9220a60b2e1c18f52d98a064b641969426a60312cc95d52fd8b4e4aea62ac5910b36315297cc56308ea2872241c4750906240a974c02d25d14bde2b189aca5eb158c50e52f18c86292a974c02b004244642d392e8a58b158c9628a32a5df031c22252ed969a111a277c4ab099613ba974c55d06ba30c429352e187620dbc96c496d88ea25b2962c48714394b0e9e28250a58312e464c52bd89f21262953c4ab0cc902be00e80aea51f05840b18049273949d60298190a46711d423d8a18a41f0f641ad80a7289148360d284d4a40b093c9278250a3ef11d44fb51e18356033a8edc68b1e7646fe42384f2a35b133442351a38b5a033a3f6c6410fd946462c88a3ca2df190c51e46d182821b428b2cb3519a5458e25884f2a29b130c61051258d260c7a849c4b119151f063e090b4a0a709440e8924ea08b11f447f500d83b2089a7d2c60324e93cee26684ec9e734b0424d4f378b621a02789c6270a1217fa788cf111e260f941f18f369e2741141f58f389e233cec82983e7208d3a8626685b10d091f4626682f50fa117ce2f9824e9a3b0a9468e4e2f8bf217f48b24e1993ee11d4501474989e205e41518748909f42d457884cd109d)) (q (ReplayFast.packedGroup 6 0x46129e5c60b0c921a3436653c9a71a14029e1c68f0c714ef631294309227086c10e88d5158a309a158c61b0562244c3a353698a0615bc31294271d1209d486c9368a4df181c9374e3795c238da9a6d34d13d54eee39e8af492e707b40f5802e8f0b1e144b94c95992a3102751c25b1d453c0e1f58351870e1af43aa9177064a0fdc1a885311e0500260e1800921fd4ee60c880fb18c5391e129825504ca41ba09dc3bd16a104e609d8139018a391a970d2e1252d4ede32d828d23ba27c412953b58ade3d4a67dccf719f54ec60f0822488530dfc2144aed83c22bb2549c59915250f362c885bd079a161a9d6c1df1059347668e90d8a133182c84c43ff8c0e0ffa9d5c54107014ea65e889f69ea3321c4fb4ea988320f8c3f44e9f85a648ba5e9c03900e22e4c06d8fc2967f2f4c0e841459ea22cfc0a2814f1d512cfe7a88b3f1d3d0cde19b82c6a3c711dc23e8a188917478c2454cfba20633ec9a0491f923e31c29d3c26d25ae093291fc01d247d4e7e13482d8a7174e2c4f54acb8c062b2a9cec0ef09e52e8648b8eed0c662e8284cc5a521314e5e1349102972f1a243119397172d4e667858c5722054e5e2668ba2a72b16ec82b538d8cba0c829a6c281132123f6840929e91ef23dc14088fc97472e8c9a052ad8b4e30fa25cc4b913f14966591802f03da2a1a283c5a70a0e07ac29650cf8c2e12dc87b4f0f8c1219243448ec087e71da435483f3046a170a70ed383086e3c3c2d28359269a433a2efc4fd0bbd217e70e885ea03312dc95642338466406288ed11d24b209d48814af3896a169457946cd896a1b32585c59d0b222652565c6050c0e2c2a209cacb08252b6608b8a20924f2a8408b894c893f249c24f8ad8a71727941a589e0a6f326bc0f28994a6ef24041a68902a6eb196c19043cd884a0f3419f4bcf8c062f3a9b9c619098633c23cec6030b321e72598c55f16614296320927c8f3b18749b945d5977a476420a451389ee180c28990a50f3a17549bc5373897a33c29b2c65d063930ee23a8c3a9f3b07943018f9ca6a7087443d533f8f421fc499f447f88fe2112889d1132435029625a80a526a54ad68f38e2a9f3b1f1c95a8f9ca6c736f418c511381f624ba682c8391a093d1e9cd892f289135de0e69150955703bc889484f8bd64d8a08ec11d15551f463e88287109d20e601693648fa342d4892806b23fa1f423ecc1a5107102be057817e8c2b159c6bb89af138e18547a387d89ad71d3c6b54d738c0635ca159c725211e1cc41595371869a11729b5d35924f94d7e32087c695ff166457f535b88ea288a99fd36d08c64cb299ec2970c82441a57fc59b15fd465e0778442869314341a444ef8d2613ba32bc6530cae192432584cf09e610dc1ee919700f91d263208748954b191455250958c8a4252623c59b188d450630191409d7f186475f520f8042483a2fbd1b30bed4b861de92e0a667191c66149638836258a98dc5991ab51e663e389c713761e644de5319852e0a644da53158b3e4faa988c56713210d261a48844812f036404b5275823a49d297cc52d077a14a20b2c12702c902be057896ea4a722ec9294ac9959201f297bc3b909d12dc62c88b70a5eb133406747d58faa2b5a390c25d06161c8296fc1a5019d1c6638c898c9fbb1a4c7ee52c5a102129c1184c5b8b22316a61bc543186d4a9e5d283c89d433a8495b5233999e07e412840919292284c04889969e271924789507da5ae0c7a149c21316550146028829296ff13f41e88ad885eb1a3417a8b7e923713f448d48e189f2238264ac47118952ffe9da8c74979f0d345e74979992a25e40d88bfe9d4341f48ab4a37a46628dc2388a2092ef04f40af497392ee11c44b942f78d1a033417b8ea0853f0a7c94851cb896a472a260c59d09814a062c89332a4e716445955135867a1052549ca930f8d2e8e33f85b0823f2e8c08f4d638c06358a79bd0a1226a1a025cbc2fd1e6d05ee0bd81a316ab0694341453989ee14e20d9cb9703662d52072c0e50b7d469e1a6938d105d41fe8b6830585b22d0c1825077970611d44904401880216aa838c47312e52fe61dc84f2975729cc9b04b4f969e0b9c1708baa969f2cf416f8b4e977f192c96f4b97977e2fe416e8b969e0f186c3368f070fe533c63208cf098a74fd46299071071e41b2629c399071241da580c59b16012e8e83f8c5318e92e0e5c1892597462492629c3470696314a83fc34906963102607d07f181d45362cd859918a53f7632592a69f3b180c9d44ef78c2e0a0a00bc6570c96195403e801722993ba63249125234e08524aec95d02fd245e48b83ab073e0e94774442988523e747ee4917922e0e841cc8ef6922f3bac1d390708a33146448b523f80560d9a8fbc433085a282a615cfd91dd6051c7d54c0f981e10bc61551c3a3863b1a7d1c6911f453b2e804853320a13a5674a8ecaa3ab00841bf51c39ffe0e448014485890a28728cfcfdf1e5608cc7fa5191889e0c728a6c41707b92e3606e825b050a1c7c8c691931719446e56285aa919b08ec4664c21a29a308425c8c2ca22b00d4019800ea153036c0de50a3a33e0c6a7eec4292629245e24089168e1b1c7438383870e193bbe777931a9fab11b48284fa994260f445164f89825a26f238ac6030e29310e32584af12612dc62cd8b708b43310c2d04f85886e) (q (ReplayFast.packedGroup 6 0x3ffc20d80d1018e44bc29885b12011019621c9003200a019426f8fc0817701b445b80c5231a1b32032c0651ffe01be231900480cb401446a8065200201bc79580e912ea3fda037d00511aa019480088b701761af48c689751fee03b47e08ec7191e01bc0a68f628177401446a806520020cd405d8ec701da3fdc7e082591fea0f6c1f08bb722763f7c7b180fb039a4d2a05dc0bb116e03447e085051ec605340c18df1191d141603290010872400c20e88b701a237346e7806f0d6e1dd421a83e121de318480484a70a9101be03688b7018a01bc64740658872400c20e88b7018a23f43b8876f231a1d948c080651fee03a40768f2b1f823b1c1f2913b0a0a323a037c13f19c239ca032c8b70872400c12e82591ff63fd40378f2b00ca3ff47158fb31d8d01967d88aef09220604032406f916e039c7638fc121d601bc09f8e7323fe3d8a47ec8b70872400c068843507ca0f8c7958ffd01d223f47fb48d58872400c80288d51e56039c0748ec71fee280c2dd89752012401c80085511d523ff2501cec71f8210e480188b701a2280c09f8ae51ce5280e02e87710eda46340cd800300e125d621c90030b7640249f4900691ab401446a891388ca3e3a46ac8d51f8123f62dd90090aa2401a46ac0870872400c802841d116e031c46a819b00ba000476380ed1fee23f48008097045608d41178fdf22da3fd247ec05d1d8e2ef403d813891ab22dc21c900301a21ab43b6843507d60f947fe9001177a0ec4763803317c922de21c8835a0060e141cc838f1ffa47647ff482380be3e3a36acf630d9f1fac80046958a4a367221cc0eb01de3cac76386cf15ae40240778ec7087211ee1d083ab072a3ff480385511ffd10e67e086950d661bcc35791810d9e03bc7638fc101d63cac0788ff701a210e47b1818317962e9c0da8b791fbe08ac1858ff5039a488c7fd44398d5e460480480ef1d8e03ac795803301e23fdc06880c508f610e47ff8463200a1fac049858516f208ac36a47eb830203ec7c546d59fbe09c47fa4439977a03bc1d9843926a911ee357918101de3b1c0758f2b01e23fdc80086d51ffe11ec1d68ffd07ce44fc7288bb7045608bc2868fdf18e63fd223dd0010daa11ec7ff46d58d5a1d6c80480ef1d8e01740758f2b010e3f040788ff7083e32444ba84630a623fec6f4900488f7400435986f30d5e460436780ef1d8e3f040758f2b01e23fdc23d84d921520a0489f854f97de3ff223dd00907024eac2a7863b13f611ec50146cf81de152e7638fc1018a152a366cc8f0a9704fc2a54695832a3e3c07780c522f5141609f85051ce518a69138f8e8c3f3f04763854b9ce60534282cce11ec5127e3019202879b1a2431193411c861a021becd4d1a9619921bbc4f901524844212849e86af18243448f0885bb187c17092e4853b182c366423185ba0c32087c93d134a043c481422989620f320b4c8e700361b3a094c3a71b0d009e98e80178c1602a4094921b01f6009c7828ec118862bcc56f8abb019a005c11488fc804f486c07d8129015206041158231104a4a7c0f681eb12e6309c8ee82d109ce29dc8eb813f004e431c1c2857505760dda013c1290ca608c494f882523ba07b490d80fb03d6309c0138169186225cc1ab88b701520a7427390ed0ab60b447c288410afd08c60b48653243603ec054860b046225cc1ab829d116e0cf416b9385245d08c690d80fb02521ff411888d518621a7c1ab802f043a18a2118c7fd04ca05a432981290c1605bc96293d682d3194c90d80fb0252182c2f785f10bda2f24282854b0ffa2a1c34f82650c5e0d641ab802f043a074c34a816904620e6c3f5857f1e2614ec1be85a1027a248415d89c9207e32042368f98846312d4118882309511a56282921b01f617b45e4854b0d3e0d5c017821d0ffa04a4314d1dd02fd152e282921b01f602a44b98357053a22dc2a5938502fd152e90d80fb12e60b4431780a9053a07ac28285ed179217c42f781290c16086c0b38913014a1a54789857e8a0b17b45e485f1243603ec09480a9104a4a7c0f5897323ba309c14e9081273e05fa1bbcedf0fce3cf2094c505243603ec8eb8505243603ec4b98ba50a4a4bec25a85a70c16152c15b857502521a441bb90a28a9702a4282921b01f625cc14e8ba50a4a22dc61492fb14ee147425a860b106a169c6ee93830b5e18a41438b870342058c36a854a8c53486c07d84b5106a4a7c4ae86290bfe0b5c1524ddd916e486c07d92fb06ee4a7c4ae930105792576326938521210dde144875d06ed14165d284b50c1602a42d388250ffa486c07d8ddd023a30c4296835906ae35ec282802f26023a9410e8f4702fe25749c2928a9e8f05a49b04ddda43603ec05484b50b4e444c7a3850702de4ab25d2c2d124b203ec90d4a5382160a0a2eec21d05550b2e303864723121cd4165430da436042c8dc87250e4e1cd43a2830d1bb90a0e30285dc814b16a45d280a5184d039633687f50d52294c2cc8fd701ca0a0a9e9c6070c862cac2ed9106a7a319049f651a5946211c450d4fd581b636527dcd05b1faa3e82628c0db23492cc62a18c508faf16047dc43378c920cda308cb311659158630887d70ac1133e24884cea79f249c53053cd83e2378c6df475d8c9200ac9e6875d21214f3601086d50c9219348d8808101de448c00b517fa2fe) (ReplayFast.packedGroup 6 0x1abc8c0809524760f84282412d81f204b43dd9004825b400c000812d030211947c780c11d8e3f040cc8a5e825b3f0448981992006038c20e84db02ee3ff40378385000e00040608ec700ba09f421a83e122a63cac0438033191e091c3568309025a066a13ec0e3000e08866a8877082ef400c003800102ee401426d841d1f8211947c780c11d8e2e4c61986b703021dd40a087e882ef3f040bb8f8f0352388a0bbd00309c2038c037838502ee050407d81a5264e1d940bc41bb8db240220bbc1952006001c0c08c6d0dde4604577815583123caa0a4c163120d050600083e107d62ec4795412d84ae09fc1488ff6820f0a5c87a928280df0af40008d0b00de078c82a8a7309a901be8028d0b1f8201bc7fe80070002118c7ff8bbd20020c9c21081071d8e00e41d080db00e2308435684910e9e2c6c1ea900307c21102083c1e302aa244a037c1071ffe01bc15e8d0b020e3ffc2348f8f03521352083c0571b9a373c69a8107253642e428188bb0c4a0af2083c0571a6a0cb41b18017020e2b4c02b8d35025a140c85c412d80ae34d419683630b4a37346e788bb0a5215141bf410780ae0cb40178107133a154480441078002101480392471d8e0eac18b4105881e0cfc35240bb89c23f0204cc0010889001e0038fc080472fbc7ff4007827e00040038ec700463e3c0a08ceb1ec501961f58c7c8047008c0a78f628047001c76380010181001e036814d1ec61b147394001818a000479580e70176000479580e71d8e03a47fb8007200a3f040cc84392006137c0118065116e034406281051fea026411587211d3e3fea082c05d0332107490b918d0419026603285fb0be217f40638dcd0bed000600390051f82066421c900309be107445b80d1010e041421a876f0eda1dcc8c086f3020e21f40db8095027e000401e803303363f7c76381f91fee09f404c4107820e3d8c01180c503022fda082c43920060fac0828ffc820f10e48018007200a3f0426f841d116e034401d8183025a3ff4082892b01290416011843920060f841f292cd2001025e8f390e68047124404b81810872400c0039005083a01940628107247a05dc7fd82d7033e3fd40118f2b01ce03a47638ff71f823d1426f830b0de642a405dc13f0c3d008e0328097030248f47fd8107018a05dc16b8ff5000e40140cf84392006107406880231fee03b47e08ec700ba02ec9b3402380ca025c0c08107018a05dc16b8ff5011248f47fd8261000e40140cf8439200603440a48ec71f82137c011830b030606f47b1813f009204120a4c4392006001c802841d116e00cc9d740979f82019404b8ffb221a3e3c0038465200904b61f5892b15dd025e0039005033210e480184df00ca03440628023036e21f409f830b1fee03b47398103026d008e0039005033210e480184df083a1bb43c684c70cce2d348044007800e3ff445b84390046152c7638bd30d5a1d3c0a48065200603140838179264e1b3a011c1491f8201940738f2b0046060c7b181070092049a011c14900ca48f421c900301ce3cac0038ffd15de1afc37980ed1fee05240328fc1140617ec2f888b701a203146e68dcf1ff60c6404b830b00f606d40118f8f025a255a0a4c181000e3ff40328fc1140617ec2f885fd116e10e480180d1018e37340a48ec70a9601745e98e55231a3cac0748335013e02847fb85f725963fd48008419242d05260c080071ffa01947e08a030bf617c421c900301a203146e68dcf01da039c7fb8f2b007e0fac57785490d7e1bcc80483071ff60c2c12e81bb036a04fc215802310461bfa04bcff71f823fec18c8964800f235476380e71e5603b47fb80651f82280c45b84392006034406284e1029206043f590010a922eec20c8097058a0b5c000800714da3fd20a4c14911aa3b1c0738f2b00ca3f045018439200631b437a8775044225d4196832f1ffe40041f288e4844310e480181491f8201945018c6d0dde460427088d51d8e039c79580ed1fee034470b809504420f9419790009407065c0ca8ffb221a3e3a4bac0e71e5601942f885fd1b9a373c01e803b1fbe3d8c07e8b8882933f0403285fb0be203146e68dcf027e05240118f8e91ab01942f8806d0a9623547c7816308d23ffc19690d9075e18ec47ec5a1121d1fae0c187ea91ab019406281030279088603280c7045608d41178fdf1fea073c02c8afb04411b3e24886ce8a9301942fd85f10bfa031c6e6822b045e1522367cfb1200115262fb8ff4848f13840a991fb1945019680485491d8e3f040a988b7041a10e480186cf1e5615247638fc102a613840748ff700ca034435986f32136091c7fd46d588324002367cfc10a923b1c0198065116e10e480184e119461abc35b91810eea1b547fe88d5116e10e480180d1018a44ec04a84351ec6106436746d58a923b1c01988b719461adc3ba86af230210e480184e100ca03141f58aef1d5244ec36a47eb8fd63d8a3b2d001092210646b58fb08a9310e480185491ffe03b47fb85bb2012401c1db93aa8a93039c79580650872400c2a48ffd0eca23561f083e50a091d9621c90031f82039c79580c511ca1dbc8c0913b1ec611a47c7815519c11b362488bf68a933f040738f2b0872400c06883eb007e23943b8876f0eaa46042348be3012a3e3c7b18181024114166529000866b039c76384392006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe148ec8ffd073e0252005c00b106a4024005847b1d8e036488b8ffc81b34024005838507120e7c7ff8095a756401a005d009012a3fec0cb900500764004045803f1ec600040058ec7006a036c09081188017402404a8ffb200a0004070800b01b204861308101834a006a02fc7590dad002e01d9001007e3d8c02f800b00c63e3c7ff812120063ecc7fe845b07c60402090c0631ffe00fc7b18bef076a3ff422d88b481c3401407180e120063fdc0d284e681b3401480480951ff6065c01d9001011600fc7b18007000245e48f887630eaa460437681211e56011c06c8181015a0f840d280cf04d63fdc18581bd09b21384040900319620eec7ff8be31ff903660cb803b2002022c8f891810ec61bb40908f2b22f21d540038d9500de31b426c8ff72006431c81083bb200e03647fe4121832e00fc7b18007030600545d3806f036a08ac7fb83090515046602e86a11945040601d9001064e00fc7b18043000e0d3c3a887570e9e0dec1ea8119092206049bf40df87ce382a06cc03b20020c9c01f8f6308b6010c7cb834f0a220f840288fde818301741d080db0d42030204ad005000206ea00ac03f1ec6060c00a403b812a401401d8181264e00ac1cd403b81b2400c01d8f2b012a401425292cf1ffa00fc7b1845b0086037c7c78fc109c22e6a06fc095200a04043dd40d980763cac06f900507f2036206fc4a5227900ee01f8f630002023401d8fc101aa060c04a8015200a12940d290b3019e3ff422d80df1f1e1b4426c8f1481bf12945f480df226e4bba06cc46327663ffa04ac4650c5101962318ffe802b00fc7b1801501ee18a200ac015200600fc7b1803b000e0194197812d012a3b1c15e87e707c208ac09080d900b207dc1b185250791048601f8f630076001c8018065025a025476382bd07c24eca06cc22b011a0004090924b233d025600a8001264602541f08015287a019204ad0031ffe036401f8f6300760254361877511ca3f02096c38f04463ffa032c0152006036401f8f630076001c000900107ca025435e86d302320194763812d070a491a096c03f1ec600ec801900107ca036404a86c30eea1064238843480cb0e9c15e4015a0063ff41cc90031ffa001c01f8f6315de1af436980d908b6363c00a806482433b1c7ef8007166e3fda06fcf9526fd0266003826b04ee3fdc7fd806f81c2349a027cb931b623aa201fc629007e02647ff8dcd1b9e4334804403f80de04ac04c8fff007e013c00084eb01be058c09140df8092317a037c12b00be02647ff806f1ffa00fc00081a5264e2fdc06790010922095c04581231f82058c0ca804901020ed4801841901c629fa060c0391945026601f80991e5611a40f98f8e8133091c06f804f0132400c21b806f011a12c47fe8389018210542d2884481bf01bc7fe8389007e001c0008bb11e56037c80083e708d23e3c0908ec7191e1ab4231874f200a43940d486cc81bf091c060c03f08c62fa4802409980de3ff4000841b01320302037c03f00de3ffc02b812701f2091a060c0c11d8d01be196806f1d663b1a037c06f17de400a037c06f1e5603ec02780df07c20f9480090ef201210940008551200e16ec7fb826b019e13bc8ee40df800e0e9c64786b70eea034c01f804f09b210d420e8419200a4c9c800406f807e001c83a9003025a3b1c06f83a7044201ba096c05700020ec4040406f807e41d480180011762013c26c80df074e01ba05dc007070a0ec476380df0291026601f804f09b2001c0a08b931b621fa201fc03f02a901be1f083fb0daa10d201fc04f0302136401f8ffd00de3b1c7e08099200602ec1c291d9238502ee0698007191e066c35990050de6202204ccfc100de3b1c01f8ffd009e034c0c084d9000e00045f78fff072a323c35786b323021bcc0db8beb032e40147fd8cf910a63fd45bc8ff680df00fc7fe80011f6609fa01fc3070c5200fc0c0804f09b2001c23484651ffe40147e08d490dde460404a83e107ce4b2c800404f800e00040378385017604b47fe804f02ee060404c83e107f23cac01f82bd031e3b1a183c0d51f810af664780d31c91026604c80ba822b04545924177809e02ec000817707f22ec20bbc1771d8e000403780bb031f0ed413f40c18182091a0bbc06f1e5602ec0bb806f070a001c05d8001088a0f84933822b0f9505de1c28f2b000e323c357918100023f7c22283e124ce2edc115919f24963fda027c1770342013c795817703e6000405d8177018204b40278f2b2462063c7638ffd1b9a373c0c08fc10cca30cc8028675201107ce07c929c809f013c803800102ee0304096806f078e3b1c7fe9001064e02ec1c2800701a60f9c93392f3045614342888fdf00aa07cc7fa822f1fee40240d0826b0fb9013e000817701823b1c0968ffd20020c9c05d806f070a001c1d98fff083e013c7958c8f07ce1ab4231874f200a0f540d490d0809f0624027427d84ae033a027c04f1b8605de05d806f1f1e05dc1d984691ffd05de7c780bb00de11a47ff83b502ee058c3fd86e119720b1a0bbcec7200204b47fe800703022a7c0aa412d817601bc1d6827d00de02ec1d68fff077647e42318bab200902ee80180bb02ee3ff40378001025a0ec413fc0c104fb3ffc123c4691f1d05261f083fb200210641108434825b001c09681488337038c0038033191e) (ReplayFast.packedGroup 6 0x9ec0b044dd8d2218e42f68fa321924bfc2759191077e044453b84dc8a8b12dc26184ed09562c6223ec47711f1058662a8670822343c4190410f8222042c23e818102c2043a23ec47d022224f223ec11102161f040b08a1908fa240a088c545022604440858d0b02c224422a2c1111a1626ca088c5490a9e1f040858933022215122a7c549022e044c3e08691219215740648317096212ac9b2938d127e0b6c13d84c3182219c22a4c5490a9711c44d445498216044c2a2c161019114a623889408a3328643ce851916f5058691381608a3315d423c8b608a0b1b6418f44ffa16a195c98044efa372275a270c943126e4ccc4a244df93de251c0d88a3487f30fe44e044dd8a5a15ea263c26b272d12e62b182d88913262414089e2854f19446b1872f054d11ee5658cf088d744b489844518c4a2c4a21ac10d0c5910ae3218cd88843043c08881131265052e0a580c99206032423a890e81931084064890926ee10ac439890c8857032448484211202167c301855d262e244432087a90fe2240c8f787a50fbe10d4215840e8883190421cc7a90fe24e4221ac64111f203244848625121623ec27b896d0abe4db4235932c8843108447e442b8aba306a20ec4b31261032647e80c9122219dc20e40c981922404210c40f1612107601f84731205032620786410d1e166c481860508e600fc3d48b150fe2242c9b684b709860324482441b8c8a49f220cc473007d103e483847112050fe64db81b112690cfe2f3833e83ef1a3c0fb40658c3a019215ec033057901be0cb806e87db192c4ae43e3856e4f221ead2e10ae10f3e91693a6866b1a4c19a439ba5d220e21c6c50327690dee34991be86ef0124750437382b649b219fc5f50c550cee2ca83ec846f167411b4339870a146219ac0c526090c5e34782d18c7a31c42768bab077e3684947801d0f750a7615b87c0807f0c5c01f89cf1342181c1688e1909121a3c259829d140a192431188451262261c19a8b05137220a44f0433585a2386414e8a05108a1a3c32484b31262261c2ce89a1007e273c303848911fe49ac4d0811313ed0a7614e833511fd0a761688e19159a2eb425b89b9007e273c70c92270f9e4a3c39e82b70ff24c844f0403f85a2386401f833b062d00fe4dc8a011c3218241688689053a27d44d08845007e27fc27e833900d62a444fc4339908a268470c803f13fe280427e8621052e18241688689053a27d430389fb03c2310c4fb89f9108612e42249094866b11dc4fb429d8c9a20ec14e89fc860f192c3ae8b2685a30c1c50282d113c224ec4dc89a113ee2f4439282eda11e4e42168ce1905a20adc8f485ef0be2182465a85ed218a26844dc82970d220bb449d84890632261c2ce8f5086331a7c2d38d7b23210b4670c89b913420a5c348893b091223fc94290fd208a27ec168898713ee321c2cc859b13fa27d4013909885a3268430382d0860f27dc183847113f50c1e4d0806b13f2113449d89b92752211470c803f13fe26e4244872512da13f450042ed927626840ef89f7091249042c88a0085a31224590403f8ade189401f8c6b0b4a27d42818f53130e198c2288341151626e424489a10c0e306c4fd842f285e4a8c952810b011a064449d403f8ade4da4168803f22310a8e30387c7050643f41a085a3055909fe150920484fb2e4464c82e117e509864a8927d07c63e9212bc4f123d5091e2ce885e84470a044f9422196d21e5c3df8795211e1664926870526da1f2462285be83ef1a2434881b283e716e488341bb99da06de736838d1cb506d606992352485066e47a861511e5063ea178b9482ef19143d4415589622f1a0a4c26d2242093a0a0c68f0c46327c84984ec825b25541564121822e0a0a08cc6490d0644342ff40e181c244641bf40e385b20a8c5a440e186fe42ec19c852c81bf3b2c82e40d9933626040f289c28183095424180a7043a00ba05ec4b50b520dda05dc6050c0e2b1a04cc4a72119025630592fc80cb0dcc27f8536809f2ca430840438f864c1a01fc5a71eee31ac534805905d900ee2c8927680470a044cf401b8b420a347d381f11bc60aec7f240158bae2292005c0c704d646ea003c2d5158100067e080071ffa00048ec80991ffd001e000801b002a3cac005900309be00ec8008007009e38ba000c00b0036400c26f80e300764004210803f1ec60e140008ffd00860c9c1f184350ee21d545f0400181323ffc1c2801b002a3cac005900309be066401f8f6300020ec47638095017606048a9401b80363ff401d9001001602f401d90010116006c7fe800b0842066401180c100ca3b1a05ec08b0842066401180c11d8e489c06c409988c6002a032c3b500c9008e12b800b000211947c781a1019d006e005801b1f1e11b4011401b8036445c76381a100ba00ec800800b0842066404580070002137413e8fd4812b00d4651918f0d91006e01f8f630302060c83a8f2a801700ec800800b083e10647ff90030a9e401401d90010016107c7ff84192006402404a803f1ec6037c763803519461acc37986af0ea61ab438580bd0002116c193834f07c20f9c1e78f2b034a006c06784e71fea02647fb818124524f147ef40dfa00a00ec800800b083e3ffc20c9003076a47647fe80d9035237b486c40d9807e3d8c22d803b2002001c7c7816101ee4b4406f8f2a812b)) (q (ReplayFast.packedGroup 6 0x2940638c07104a30940fa920f088d02960b580070b9e175c3048f09014a4bec6138057033902960b580a506ae193430886091e120e741fa80cf1556431c94f8e6b05ae472c19e813d0c621a6c9b080c88c23022c04380891e62086c2d98f4c8baf173c1ee8007010e173c04580891e620b540b3891d000e021c04580891e6239ac7a645cf82de173c78780171596175c2e780170c2219c604488eb11361ffc4d74611811602248c145d781160224476933711dd173e30485cf0d12175a2e7c5cf0c22022446088e913ae28642cd8641236e18146cc462da2e621fa315c89522e621a22e7c089114222542cd82cf10d1001e0038689015218ac2e786110116021c8cd85e70ece440498446118b9e05bc308462b8116022445588e311d2461c3d687f527222242308c08b010e02248cd87670e6a179c44d88af236e23ba2e7c08b0112228446288c3230e173c3dc88bf0e7a05bc8db8896800f0634304800707db4b8c33240b98c56001c308407da70a33fa003c08b010e022432580071a020fb468740079576192c05480b9000e0f7403e40b9a272022c0448d5f1bee02e48ef8dfa8c571a3c0458087011218448d98d011bee45c48ef92ae8c53022c043808910c622b447582370e26461a30fc8590c36296a30ed1730e721856337823687db1b1c1f64611a5c622f22fdd1670f0246122fbc08b210517d607288508bcf022c0438089233646a48c345d7a5c62efa277c4ef1351063e0c789a88b4725ac5eb81b11895111e22392fa8ac7414c127454fa40209522a4cb8726e914d6883829913b914669a981e08a2f016402583c289ff4a045b28017282d12066988d330cc911be07282be86f73c0c87343778396493a15bcc8909d90ad625f812281cb039415b80c923c6039415b80c906ee1084091912b090211dc01f8f89137a269458a92830c420a5c50e872521fa423c39882b5220a0b6c1bd8a23162a28749b684b7179a46d4503437b937a03247c4806b2742285c226877d0c4212dc644846f1a3614d44b6437781ca0adc06486910c12120423b803f23c63e2458484b3216a2ddc27f8b1515ca12dc2128a1d0a324e6c1bb82c70a2e11842a48b170a560694497837b20f20f1c50d863318062d9c5114549940e438c0b68a1f092a285a28cc0e5056e2b9489b8ccf0289145e7c381531d5d137630e8621138912fe66793b8891b123401f43e38b36429218cc82f0bb24dc2102c7c52172245a0b0cf0b20f9043e6678d7d04a903960878d0b13661a4486482050aea043c0b088f91356039418c936d0fea1aa40878691219215742cc8c030b7e109413d83e308fb26a418dc47113490c6608784b7097a13744d44205807e043c23989a482c3043c23b89a482234b548eb410f81ca043c0b08341063211f425f84b7040a058434890c9022215d425e84c31462145c51341118d2243247d181612172044409d8319040a0394087855d25061cac39286a9211e493416d831b084a3bbc01f431b8636170a25fc0e5040a4db43f887270632043c94143198d22432418c8575097e270a28bc4ab25ed12fe34880e5040a43240b083410aba16645b487950f2e423c3df924d0b7e0b6c18dc27b06350c6608780e502c204447d190b9063226e43e081231ed90c66348820501ca432428b89b88223058434890c902220c6425f451788e6146225fc161097e08141a080e50c82330c4e144bf82c21a4486481110d22432425f81610633149434890c90aea18e42f6844f26c20c649b144bf82c212fc1a080e5021e469423ecb6926a21e7a102c1611a16081425f847c840b039434890c90a2e15d4685820502c20d042a487c108fb11f451c45498192252c5209285250e2da228bc5171a16152428b847908e628622a4cc2d08e2307a28bc1611a16145c25fc691219213740888baa840b342c4e541619a1608144e58691219212fc2ba8160897f08144e186070b321a44864855d0c72183432087ed0f523132102c69121923e8c10281610af5081634890c90aea081426c810f1a1646942cc942f0c8211f62388a22840b039408786912192157431c8d0b040a15d423e8a39097e28c223ec7c1052e11f432084bf1286286c643891914a241aa25fc641090b1664a17447d9446290422484f7234e1c0450a8a511331081634886390bda17c42f790c90c1243140b0c10f0d2218e42f68fa302c2081454280ed0d3e020472280491ee10816348832082c300fc1c0820481cb3e8c23e8a33090a1a448648fa301ca15d42388c1881cb11f40b086071f46342c5198a47138a28ec07285991d7d039634890c90c7218347d1847d1466342c52384bd138a15742f8830913b2290c47080e5243e12fa242cfa309091516219803e81cb291c52180e5147511f67d18691219218e423e859b0b3a16642a28549189e15d42398c0c8a933e8c348863914a2152423b89148a8b30f45288a9c88fb0584087869121923e8c685847d0aea153c32085450a9e4cf42398b628a9f31e42398c3488fb3e8c685847d148d1526258831688fb19040b0810f1f4611f42a2d42f16f911f60b0810f0d2243242ae86391f4615143e0894508fa3e745078a51132515160b0810f1f4650bc5cc447d8c0e4efa0b0c1611f462c320b0c54b0d223e8c6858b3308fa15141688d0b1f462ccc34890c90aba4d949c684b105b6) (ReplayFast.packedGroup 6 0x360018220800f181432840038006001c21a86130005001e3e9884b0c8616447808003800617d441b40038006209c0438089000e1854373400782e6021c41f91851055000e001800d000e17d40458087002221d4434880f135221c422581b11e7100460088003001a17d402d88c71432228c2fb878122d1016e043918500b61b9444690fd17a1016e04580870bf5004600180070235000e04580030dca1b8c87e910100220034003881910ea231c08b92831119000e0068007010e000c40c8875230a231a001c007101a022c0018011889a126a001c83f2202191400192e310a218240438605230a1b6c8c4886c80070034003808b010e000c46e882111a6459c3c586eb0309000e008800300b6003450c88d70116021c8b3878b0dd646144d44003801a4c2c045808900be1edc3c4807d00060294006808b01124cdc46c4003801a016c428868f2616017c3db878900fa1dac3dc86eb0f5a001c98e85f5013a229c0019099117d0276006930b00be1edc3c4807d0f56022c24d85cb0b221f7a02fc00d0116022402f918700fb022c8e088da80bf022c044910100be461c24f88ea80bf4404428868f000e4c748c59099118601f4468405b800e022c044805b0f0e1eb48c3881c80b70034003881901164702008c00d000e17d400888131042206402d8810802317d4006808b010e004446e88b10362113479c4011801a022c00891690dc644048ce8875118e045c9be888c802300342fa808b010e21a4453919d0f161bac04e400d801a004443f801100d605b44d440118bea021c0b981870022228c8c28117173d00460b9805f25c621440088689030e029c304916903621b9437490fd0e962f4418782db2742226424e92be80bf0044035818702e6021c0c6872d0dd2017a0c6c06b17a22862008c18702e600342fa88b1031a0044474418da2d21b9487e8bd111a5061e0068187002223a423888d280232144003931d0021061e035889108e222220b9c0071019029e0068007014e2084035811b903611c440b40a7814e021c0b9806b1352046c50c4173801a021c46981730e761ba40c2d18510fd05ce006862c814f029c8b486e30e6a45cc0b6c47110e1029e00385f5010e029c409411ba2fe45ca05cc6030c7d029e43491730e761ba404ed1851145017e8c28a18801b003402f808b0112461c3dc873d013a17d4315409d811602248c387ad0fea1ee439e91b72722220202fc5f5001a001c0438089103a226c45791b70e761ba498789ae801b2144003931d013a029c05c800d11c6004625592e3272500363208007011602248c387b90f6e1eb4375876b0fea4e44443880d00071644008800d0006022c043808907e247bc8cc836b266e061c0c2842d035a0d4c02f811a817319040b685910bce02e440a416d903a230c8b4915922d502e6045808922d21b9c37587ad044d029e04e85f5115e22842fa80070b2a214498e808b010e02248c385e70f6e22ac3b5868f095646644988425115a186427484f92031027632085f50116022404e88af0b22461c3d6836b10d1027642884ad000e4c742d49393013a17e422980b911c612f430c80a68173022c04491870f56164432086ab266e1f7c16d860518d22f24467409d8172027425b8851095a001c98e85a92726001c053c08b011205b49559186813b21442568007263a16a49c984a902e6029c05c809d02db20744719169263e1b8a05cc0890b8e173430d92731125029e2568007263a21442d493930116029c33486ab103a238c0d8910f22d1029e256817309522144003931d0b524e4c04e84bd11c502761eb84ad0b52022c0448591230e4d3c26987ab05b61efc63480a701720d6c04e8417019e109410d93c10b8102e64288007263a16a49c980a70cce190404380b9082e0d7c56587de8173109497685c106163c9a052c591205501f63029188800f21442fa80b9000d016e170808b233a1e0c5af400780b6001c0f0405b80b60294003808b010e022417f816d00fa216c44f888105c2406c79f8281205a09948f6407d800e02940b680870112063403e886682db225445888ab11061f3c39e87f91979016e02d84b702da076c44a88830f9e1cdc87c41db800e016c25b816d03b608dc41841db8112187c42d416d800e02940b6405b814a001c0b6808900b6076c052818d112a0bfc44082e12039063600380a503b60224152861914b6063211bc2df046d0a96044885d10b6187c433423781120b3439c866f010e08da113c58d0b9219420edc0a5000e0a920b6c087011222c4433889f00fb187443f405b800e182404391b321424ec403e80cd02da129c8068625027a318402d8f4f1e9211b4790405b800e4ec411381db018e2bb404580892626016c2968629266e19c2152c2a5097a2152152c08b011222ac47489d710c2238c8db859724f2162a0c6c8690b3a0b3a0bfc8cb054a0f7a052c0a51e2a4e8433f81a305f9029600380a50d121924304818d07d9029634486230116021c0448f371e61001e0038087011605fc05285cf210a3c7c19e84651e9505fe19e80a50b9e001c22383d9253e47740bf43d98112021c8428f1b1e6643bc236920682ff05fc01580fb24360f62223c0a50b9e01f219ec1a50b9e1342052c1670bae0d5c05282d5165e4a7a052d35302d6001c2e785d706ae184400b84b5073a))) (q (q (ReplayFast.packedGroup 6 0x1b40a181b6851f0eac1d08e5a850f00e401b8dac837706ec0a1c2870286336a143c38b072e3352133d09d0819069e024917c833701240a6c60b0c123eda07dc03f0cc2182c32f8e8119da0e1c72d8361247e26740268412809301240cd932904da07ec0a680fb0cc218240d383bf0a0228da0d3c5e10bd21964304844f0d020b642d089b1139229344ee829705ce3c1a0cdc04903360534330860b0bca1784304928923b614042d990688343324c5ff419b829a0124330860b0bca1784304826704d641a428c414d829a099c304860b0cbe006c1058c82829b053429c8290829b09ac2f085e523ba03ec024860b0c1215e42ad83b705764d8207dc661033612fc30482bf019203ec0a6419b8246198432c86090cbe066c15f84808337182c304819a81f7068424f40498b4203ec14391dd0c12243c1f28659051e111c024831d034e127a223c609057d05366c6814d19990a1e07d83e5088e033c1438514888f03ec14783e58c12198432c80f10ad509a615f8da881f703ec1f28268857b15646e9426984d2168407d85e10cb213442698287170e0af42238ce68a33140494444d181f618243058dd319ce178413485a1051e0a1c32c8b87088f16cc5b58b5487cb03b407883c881f716842a4813f0cc2196407d828f050e033c94481a509d90af630585e10cb2182488f8dd3088e1342147c60b0bca17843048dbd051e134c0058dd281f70e143058609018a03b407880e9051214646f184d31b6e32fc6bf8cfd1ba60de407d93b30a660f946d940fb99fa323c35791810cbe0f8467982bd2276060469180fb253515261348539a1124a22299c609142509a68ee860b0bca178432c8609019e09a4135800b0d02374c26845198c162e1c0f8449f893e35920a6c6610cb2197c0a68147090233846b245158bc217a432c860904d2099413582d90d02248472744d38c1618249e644d18b5e3a3224fcccd028e363224bc6091ba511de6f18d2285ef12cc17b42b385c20a5c15982a884c710ac4d7419f8c2e4d7c3f68d7324fa33c43d187bf033e14e42df826306d50bde3269392854b21ac9dd87f884c313e413040518c0e1102013c0270d26310c20e912500a2089a14fc0d7046a0a12065ca1f0196038e2d08a48819721dc2cc85a119361a24304860301961cac39790fd0f36194457c86450ba6191c1a681ad0a2a4de44ed87171421032e4d780cb022e251a065c9af2506271a057c44d092d021e6c08018809f188c2d080cb0c4e15e428c862308ee127c0438627009e0bdc31185a101960a7c52284d300d6323452e85190be208e4071843d015e48944f891fc81c7021c027849f0c4e0bdc345850115d613ac26886630cf619e407182a4815f2914345806b087a211c5b589c912da1c945e880af050e0c7a057c0af12911346345862709d63bf433d807b13e20c7a23bc5a108ee243a24fc5a1019621142398518853f188c114c5a11361013e2d080cb010e01ac3118c8d14ba189c522868b156218342f0928104522b3c5968b1d135e2b9c02784c114c2127c25885a9257e0a7a24fd1c510022c0a114c5a125022914269806b191a08a436e8b9c845316849408a4509a601ac6468229052e4a42114c55f00d6168464689c717162d7426085331986127c6b98a7116e60d043d587bf0451032e0659345010d032e065808700d6188c64685190d1619245b284d1138e26bc55c8297083a321c4bd44d18c46021c0358a5d0c4e2914558860d136213f40358c8d09a201ac5c5853316e5032e31189b1010e01ac3118c8d0c4e291455880cb138e2e2c299934516e514ce53787ab2311032e14b86230c4e2914043806b14ba2ac40658a488a5f0dc42ef45198c46029a269c4f709fa328214fc29f15a9134614b87af0f663ea4992449d98763252210d1f7007d103e210840e8937192499c446da3622a1427d444f8626113a0b2cfcf02c90cd6690913482e30bd41798171066a4bd2229cb870512133460e417f8c9205fa223cb6b0d0110d69e38cc516790fc674a8efa86b715bc3128c1a80df065c12e806f0de60d6a1f6ca8524b614ba013c4b1004e02521efc08316a214b21ecc60b24a5000e0018d9487af000c7c8438f80062fea1b5c0030e350d7e001869686b7000c6da4353800645e200cc00300310cf6001869c864319f4211415d9d560574487422384462662166c9a91bb2275a152c6810d0a23c4427429381ca15e211bcc0117b22f9a113c5a7004e2b22110c57506b248842f6863a835b199c0d6421b834606949d041f9899a13aa0edc16d08e6285a0d6ca1702da15a438a8a2a831b03943fb40158c9e00520c3c597052505b62d0816c830b166c504416d945e05b451641738a322eba0b6c9a7007e1a2498b867708a2157450b8a27137e28a42cc82970e0226340b68bcf190e2824787893e82db190c515411b845e08d47f1410f870a3612052c38f007d02761c4803e8117153c92f404981ca0324052808b051207e404e8a6322ae012490c810f1ebe3dac288903c821f044c053c5a11441022e052832126ea043c34680ef169a022a052c0c9199e3f4c05280c50512152419082510d1a39ac82e40a5a2ae01240a78f6e813b0a240fc8a6325b9022e9ca902881133d4c63b857e810f188c51b407d95b226c202fd0590a66413202dc6930fb225ba008c0a9226d) (ReplayFast.packedGroup 6 0x375a06bc12b0a6202ac30481a701ae0e140888cbf1b7e36bc1dc813508c636ec10386ad0eb632446d984691aae28dc21b8df4840f01246d280dd0c1201c409f82688223044406b8ced0772335409581a719b60124212860b0bca178432c81bd0ab6118c674846908ce4a2465b8437087a06a4835831f1976468c87b92eb046d06f62a18cee8223035c1c281a70092182c32c8609006e04447088e4101ba01cc35a8723063e081c6c9411181ae06f41dc81111c9906f601b812b034e035c1c2853100920f1c0de8e0d01ba01cc356915b221237542a18e5e837b0c940de8287806e0e142988049050e1ab43ad915b032e37242a18e28850f0e140248ca31b1106f61928037070a14c4212860b0bc2196430480dd00e61ab43ad915b08c611a42339289086e10f483590f7032e06f42a1868104e34d6c52641bd809217942f086590ab637446f08d590352468c18f8d83061627ca0cbc1c325a5035e0d380ab007e06f401f80ab0092182c11f8cc719a2336c12e8063071233541b083f508060f8466f8caf083e00f406b82350dfe065c65d423f807e012430586090cbe0e841ca8e531c220d8420183e104aa342411a87d5027e0ce20deccbf072a36ba0d3c0ab034e182c30483b30b01069e676828f075a43749448dbf006e012471280dd070a01cc35a87230d661dfc37986610cb2197c26c8437034e0df422d81510b42123a0d3c10b006e01247128e4d0cb20c7c0d38d9e82874ad45db40d3809203740698d02825701240db8e2519da02ac6df80dd1c9a04ac09a860b0cb218246cf831f028606f435a8723040f178c115801a837b01cc1c283808287012471280dd028601cc35a87231d1a452c8948dfc836f182c3048578834f054c06e860b0c1209740cb830b0d6206f44f2829f0302136424381a712f2168c22b850f234d069e71f8d070d62178c0c0822b22b904d61438cd5008a32fa095c60b0c1242ec09583b90aed04ae0558dbf1c9a39b4088cced006e0124712825d0cc2182c32c865f1b3e065c088841f1cf643ec19783f51a2a4b24103837c822333b40248e2501ba0e541c740ab834e02aa07dd2711d1902ae07d838b0156042c0af8110815704ac30586091ba6044409f812b0aba06dc07d80490bca178409a83790586155c11f815704e2331c6b08d891b92036c0558e09075611947104271822203ec0db812b026a0de4161823f02ae17942f0855d0aae09c465b84130756119467444139976330465b80490cb21824668831f25d60abc1f2c9e508ea2d721d5c6610cb209dc0d591bf064109c608880fb036e0e14095813506f20b0c11f81570bca17842ae85570a6204fc0ef860b01ba43ac35686b522b61c8c73882711aee0374024865f04a237146ae80eb015637bc36c84651bf109c611580490cc21964304865f041e09643af8251050a32a46c180eb061616e46e886d909da0ffc08a423f8bca17842ae85570a6204fc0248cb31a5a34dc69291430d5a1abc8ad91810ebe34a413880491a5a08ac11f800f0faa44fc1f083db1a790b0e30585531e3a353a09ac55d026906ee3058496829f14c46e9411183760b0c0888cb3029e32ea088c60b02210b0e30581110376054c0a88d1e8377182447e412b836e0e1407d80490cc2196432f812b076643746768e25007206ec1be8bdf0d6a1c8c58380491c4a182c78e8de504b60374161830921160a12161c0491c4a055c6bc860b1e3a379406e813f015639342328e871ace3a320ddc1bb0216099e913815e837706dc09583b319da054486e845b03be182c3048929121e2acc47c412b836e099c09583c6829348140f841358bca17846738e850ab104ae07d860b0c1215e409a82bf01f60524095815e8293182c96a81f1009219842f285e10cb2182432f8f1d22a2432c2ad854f039a4a7c075844509da1b648ca41358c12182c07d85790a6207c411592d5009219842f285e10cb2197c09a81111e3a454486581bb027e156c6ac854f039a4a7c6b08d53171a03ac22284ed06161b646b441358c12182c07d85790a6207c411580490cb2197c09a8d2d05760afc184813f063e2e340a48d24826b182430580fb25aa012432c83ab05860f9409a831e87cb18246b6845b02a2168449643ab81f6057c1c5c60b25aa012432c860905764d5c18f42678c16336c96a8469196e118c3dd8ce88377182c0ab8110836f00fc8be81bb0c1620e486c41a780b20124305865f03e220e48a283690806153a07dc1df0092182c30488391c0a333407d8e390b0215e41d983850a6238cc0d380011826107c71a8a37086e0f6a0d3cb311c7503ee0248e050b7218243059219195a03ea0cdca3f14420d3450940fb8c120434042d3ef139101260cd80490c1618242c08049010a06dc6658cec810b06dc02485e50bc202140d3942719da00848614085810a06dc024860b0bc218241c0857d1cda33b48d88a8501f6139c86391dd1b7a114c85f4085836e012401f860b0c12099c2be808519da03b492d80811cb600841bf83891cd9099e0d38266870f16846f14267836e0124305860919ce099c7db8cec84cf03b470941b7836e0124133917d051f00fc5f7828e84cf01240db8bbd0cc2197c1c382670ba90e1e0d3804900da00fc3058361122d0c762c08e80836f01248be8049007e06dc1ca8e6c836f01241d5803e8287)) (q (ReplayFast.packedGroup 6 0x157401c805d009224640888cc71b4a37248de8201182a378a088c53101b632fc6d18dc112c615046d740db8c1618241c340d7807201740248ce31bbe035c70d40d3815614c401c805d0092182c3048111206e034c2dd8ce31bbe035e6db91bd17864422069c6090c1601246d28de30ace036a055c03900ba182c30485791ba633b46f28e8d225218243058dd30af201248de8dfd0156072406981df0b42291451f92130f3e1cbc30489b1009238949328309198a0e0a069c0490c16182432f81a71b7d00e6024860b0c12197c0fd80390af2374c53a80ab01a636fc1278de3132615844c840d38092182c32f81cb029102ae305822b03e201247128dbf045a37f201cc0ab01a600e406b412b80ba182c30483850b02471a06bc0d70a8604462d084d281af182430581f11b82378c23a91a11349034e05585470aa63a3201cc0ab007206f46764039815600e473685431cdd00e606980ab0a620174024865f0072150c74091c7007e0f1406b82551b7e43ec01b8bdf022239ea01cc0d30a62017430585e50bc218242aa8581070a04ac7418e5f00720fdc3b086b717bd04ae024865f01ae095487d812b1b6e39d401b8fd117bd04ae6e08e7d006e2f7c088d215224d034e024805d015638942a38e111c36044468180d31b4a01740248e1b198e38441c8803f078643ec70a8329050d04460248e251c36034c6d2860b0c12197c04681b681a70124305860901ae398c1bb81f11c1a00c4681822b06f502ae02480ab198e017470d83a9007e15747148553079102ae2ae853100ba02ac2dd8e830aa639941cb803f078a034c06bc0591cc5034e02491bd0c16182432f8db7006e453c73a90fb1a22095411a93111bc502ae02e85bb19c5017605580d700ba034c09580da81a7035c02e80ab0092034c6d28e0d01f7144406dc60b0c1240f2069c0d7029a01740558135070a182c30480dd00e61ab48ad80d31ba614c451b84370b4228fc5108a13069a36b48848dd481a705341c280ab00ba04d406e80d700e61ad43c781110a6230dc6e08e5f0a2201be086856c80bb05341d68049032e050c02e81a301b6362202ec0ab01a6035c2ae814d075a425c0c080eb0c16064c5a08143032e03ec0dd838500ba00dc5ef814f0d661bcc96f8e6917d6364a02ec0dd030203ac02e83ad03760e146d7841f029e00d4691892f027e35fc875806f0d6636ac37991e117d636ea069c1930286065c05580d7029a0eb406981a3038a36bc67e8033029d071632f804904aa182c5a083850c1200dc5ef86af2302053c68482350b0a060494d85a1279e34e20a7c60b0c12053c7aa41a38156035c024860b0c1238446d28037029e453a0c9c143032e02ac06b814d075a03ec0dd83850aba0124305860907c210dc20192a701a6064c0d18e111b4a00dc8a781a18abe06820d1c0d3034636bc67e841f00660e3c7aa825d0a62118c6e08dab1bd236ea0d1c03717be1abc8c08bb71a123d5429885b11a2d050e0cb814d070a02ac02481a307c20fd42018db31c2a050c68641a3832e02ac06b814d075a03ec0dd83850aba01240d180eb212e43ec0c08db31c2a00dc5ef86b30de6111406784d903261b246cb41a3832e02ac0a68385034602ac2d0865f009209543058609038a378c67e41c58b42182404841a381a601240c081a31b66385468690d323ce16120d1c6610c160cbc9648190832f02ac06b814d075a03ec0dd86610c16065c66f832f21f60fd49648191034506ee2ae85e50bc209d42aa81ba832f065c06b8049198e05341d6855d0cc219640e280eb212e29ec22280cf030208ac26c8cbb09da14fc0d58cd0838b065c0a683ad19b602ac65f8049198e0e1406b860b0c1232bc0d181810b0a1af48bb814f1921068e65f8049198e32bc11a865f04aa182c5a08609253616849e78cb2832f05341d68cdb015632fc0248cc701f60e141f08403195e2edc35e917719224e1c677414d829a035a095ccbf0a223352088c1bb01ad03ee06b855d0c1617942f086090579035e103812b01ae02ac07d81a3047e0ee409a81c5070a09cc356875b22b609a41c28049022238446e48e0d064a065a088d1090222118c6f083ab1bcd0716055812b01ae081c07d81a3047e0ee409a81c503a638f20e2c1c50d5a0e14139cca300922f7c6c441c58092197c1278273077209a40e28df308c637e40d58847064237fa134cdaf08c636ec1d58dc0838b017402481c504d23844706832506be11a407a93571ac109a61c2860b0c12037412c822d00e61ad439182850612006a11fc385009238946df83c71cda037401b80730d5a1d6c6488eb51cf5068e07d820702560e14055804907660eb47128dbf026a037403986ad22b644246f292b11d1903ee103812b070a035c05580490cc2196432f853101f60ecc1d690dd1c4a04d406e80730d5e1d4c63082c71cf60084191823f06fa116c1a783e107ce345407591cd0346239c127423f9cf64e6c66e813f03022a7c0c48d14846f36fc024860b0c12197c0dbc255070d03ee09581b7078e14c406b8661251210dc7338aaf01f636446f4925c836f14c40db4207825633b41d98cdb01ae182c2f285e10c12081c834827708c64a24674843d23c1081e0558cbf0092182c304865f04da069e1278386825702ac30586090b0233b46df828f047d04460248e112212) (q (ReplayFast.packedGroup 6 0x75a0a4c03103b1050e018824a826b00c4866412b806243a2094c03103a1049601890bc824700c43324111806217fa084c3ff285e0362080c1b3059903ee2568052802300c425986930b5201cc0088ec101523f743008abb03ea30fa02ec0e50571014e02980e513ce269c4df805d035a28bc06dc59900a101764df81db144e0b84320860700a601740288e970b1e22142cd81df18d6036c00b8a0881b70c24554871905b9035e2b2803e81a70a5c17086a6817f0bac174836a817b186c2cf926f05ce2bda04bc6170fd9020e216803e80bb26fc04b81db134e014405e805d0b321674553405d810602f405f868f00ba104438c859d14d629f455482dd03b502fe2d0859d155902f62d08083017a1a3c51640bd810602f40398184817b01744f38053017a166451340bd8822269c51489d5054a076a055c34b007d025e02e89e68107289402e808308e22792041c93f137e014c4d381b101061c9c5e8860708563192041c7450f220c3c16d82e1145e05b49d0843309c501ce018815480bb0394029c5a1145901269468724806b02f415540318cc21964029803500ba0124018860b0c120efc1da8ce71ba639b42348d78806b017401886610cb200d41df805389e64a2201ac0310272012402e80310c1617942f0860902b238e49448dd322be00d2024c0530062197c041860b03e2012c8a280490a9e0f4c039805d012e0edc6ba8d6e812f025c039803100a6197c041860b03e2012c8a280490a9e0f4c6bc84651d0d025e01880830c1601742f080730cb21984276836f0b421794304855d01560ed42ac81a1148901ce01880530cbe020c30581f1009645140e6923302b601cc02e4083812e01742d080310c12020c05f83b70762455472d40bf812e042c2d08609017e23d43708031199e44da05fc5a100ba014c01880490cc2182c32c86090cbe056403d92db1bc64a24127810109d9020e069809700ba1684029803101060eec05f8159027102fe96d80bf1ca611a46b6408381a6157402e83c10062198432c808281a7025c02e85a100620ed41d880d3009202fc6d285bb1b6d034e0248e0d0b76395a05fc60b0c12116c2888c74812f01740188097077e02ae01a9288812f00c43308097056a197c02480ab04aa1684305860908ed02ae04b8ccf0061025e2d080530062198430586590c12197c0ad8d2306fa28fc2888d3701073214944405d8062012432f80831dfe0172041d1610061017601891b10062014c02e815b007e168433086090322020c04b80db1afe33f40c19070812f01246918d2d046a003a041c03f0c1211cc550405d8b42014c01880490cc2182c304865f01064b44617825511ea017423b4073806201ec0298159009219643048505100d0176018815b0245014e94480350062182c2f285e10c12014c1df83b51c720af40188053077e38e41dd8e3106de03ec6d440538c1618243eb4039873200fa01ac6610cb213ca018c03900ba01243058609015614c40298097198e37ac6e491bd0ebe456c3568031070a40dc2c08e248063012430590d300e601dc6d28031006a04fc96a81251a59025e3048053015614c401c805d0092182c32f811103e24b541159205003e070405f91bd012e377c12d90ff2326456c38f86ad050a0c240698385206e0c7204bc049237a197c30581f1240a070400f822b25aa14c433086590b76035c04b8309021201cc03b8035027e0494692837d1a9e258c2a08d3882131ab435a915b0e4643fc14282591b89025e06b803f0c1216ec32f80490c1607c490281c1003e094441c92d50a62034c356915b21fe0004160809681af182c30483850b0225c2069c07300ee00d409f8125253102fe029865f0092182c08881f1240a07041288609015614c401c805d19c633042dd90ff19da33bc38485810a821d841c28134812f0e146f28531012e37545c986ad0eb60fdc6eb85411bcd025e305840521f64a846eb8ddb0152449c09387611a4a1adc544405380a647d402e81cd228a016402a80310c1607c411580ab0072182404b80bf19c632bc66a85bb21ce0fac6768cef06a2150466d40bf8cbe198420b860b0c1202fc6888e571a8628341c281b500fb168403e40bf8a6216ec05f8e5b1baa397c4b185411ca502fe29881090d5a1abc3ad918107ee439c68a8d170a82342204bc0491c36331c6818e0d012e0422029c0ab0a6200e402e80490c1617942f086090cbe044470d8cc71b4a372401b81c301ae15640698e25045609547db903721be1bf41bc86ad0ace14448ad8a211c1a07fc02980bf06d20f84238812881af01240888da5007237240e18cc700ba46f46558e1b0c1202ac298860b0aba160406b83850456434c10086fd0d5a1abc2cc875b22b61be40ff9251221641ec14b8541144238441fb87db0c42112419591408223182401c80ab0a620174024860b0cbe04440958ce3198216ec8848ced19de1c242c080d70a821d841c28255026b336c64883f7256504ae055860900720444298805d0092182c32f91bd0256377c2dd8de51bce160406b8541070a09546eb90d30d5a1d6c89383f71bb643ec6ea412b8156182408880370a620174305910922b61ab45ef8385206e04ac2c08e81046e042484e8e5a822314c401c805d197e368c6db89630b7636bc6df85411b81035e05585310c1618242c0838501ae) (ReplayFast.packedGroup 6 0x445c5fc8ebc82df01e475b41418d2608e41c2813f096608ac0c08309000a1f9c0aa809502de3c8c0a1824904863eec7e481411f8905be0c0822b070a04fc3f384b324ea2fe41b48f25107209241218fbf1f963f1c0a0c259042104961158fd91dd61f9c6288f43006e050c7f7407980f205641da8da11f5611a483641198e0e397403c8da081c32e1c89240af82de014a04dc6070fbd01fe2d484b102a901ae0d1836680bb50bc4de402b8c461a3c0728d0b00ba01ac0158331066602bc88b807f0966139494d8119016d01fe98b805d015e063488b806b0c92188c0d1802b171e04f40af83b925360bdc290933080d701ac02e868f00fe026c0fc916306c601340bd409b80fe017498b86230c92026c26680e1027a4b1c081923f0a360442070c05d031a445c03f815f1d5a4d145b6409b80ba445c03f8d0b01ca188c3479111028213b417d84b121e62db4142407f9a164c5c02e806b077207e41de8acd161209a2035c05d065a3bca02ecd0b00d60172011c1e5004501ae03f93170d1e0384228806b076607e456682c70056008409e91aa80d7038404d93170aea01fc0358185086e04920b4d263136e27ac4cf88a913d904964458185084a4c5c2ae80531596106a070c07f262e039404d803f02f203849d09103096e133414593ab08d604942bd934d0b5a026c035805302d22b144ca92bd13110496035805301c2039404d931702f2440c145803f275611342ae86450d1e104426e816912fe26044ca89930c0e0a5c29740e182f24c5c04d868f02fe049433e854109da15ec33180e0824b026c31186490d1e4d041c081fb099a104417c911b024905fe0bc8d0b216e00fc03f80e5013611ac23981c682d301fc235817f1a16039431181ab01d60ad492e81690362076c100822d072a3fb2100c395203d076e1d081b183b606c411683891da1076e761822d1d9d06ae23581ab03b63b0c11a8e9883b706c411a83891d3506c61c48ec483570e841ca8fed046a3d020bcc07f03f22b340c28ef3005609cc4bb407f9a164c5c05783bf1b4201fc8d8801d00d6086c5a4819102f102be04d80af0d1e458c27584b700d6014c4458acb089a2a92057c68f22c613ac25b806b0136014c3228411035602bc880912b231226220d5d3170aba03940298645225613045ed829e8343056c95b417fa62e026c311864915a644640f8852502fe081c0c281a108aa31c20bfc09b262e07c433b852315a601ac32481bb117a322c0bc40fd82be051447b409b8c921a3c04d80e51a16080407e82b5028503f604d8d0b262e05fc96a81b12682440c0d5806b0402192431180fd2242139409e81db235a0be44b780e5219602da0edd2d503b601540af8b1702f1076e0fa8129067e15ea0bfc20103624d042729317013601ac311868f0b4e14940a7817f036208049a084e50d1e169c0a78677220603946e584428363080404d931700d61a3c0d884e503b6104433b85a70a4a053c31185b1018e110c0bfc17f0829076e04d92d5107201ac3118649047e435c0ed423f8136342c0d884cd25aa04f407e80e5016d06c610080fd0136342c07286230d1e444433f84ed216e198c2a7823f22a206c421e8e77016d06c634784ed04024c5c6858623222242dc04d823f10724b5427d86490af609bc22a81b0847f1a3c2088ba28403080404d820710723bca103c68f082219dc1c0420181fa061404d8059262e14940fa806b0c46192410041859dda0f0c01f40fd81364c5c03586230c92012c53b8c7109d612cc10081f50cee14746e3846d047e031c0728e270799026e04d80fd01d203c40768289018a1a3c685931715e2458c9058253030a114410382c704d1081e685802b19ba0a120c2c17b0702476413b417b807e31c434791631dda43cc5a440fd8136131c07282908137026c13a8623049a03f492e816980d613340b440fd813609d4347939d262e1a3c07e817b084a0614208855d20d62b2c035828e830b05ec21e931701ca031c04d82750d1e15ec2d3814f172d05ee04d80f281fb026c21d80f28137342c072817b0cc6093c15a81f9057a05ec259806b26fe05ec33184b10966093c7f8828701ca342c15a809b016e342c0fc93171fe2188c324929d19ba03f41638269007e061410342bd819e239c49142b5896612c47f8862301d62ecc27291112682387c05b42878d1e2c542088361228e09de58a803f262e188c3248eed0a8214f42a39103067e09bc088417b8d1e49742668277018e05ec035862302d22094324841d050e109498b855d159641ac147429f93c627b424a89ee851f106c02942878d1e2bac0bdc06b0c46497426682770d1e2a8c0bd4285827a02da13bc0cf01d631c20bdc6230d1e01ac0bd42758cc60952139ccdd21b109a62ba80e507862d0409e929b016d09760358052806300c419a417f806205fa12bc031093509460188562849700c4748423f8062095a08cc031023108de0188336840f00c45d0420180622cfa0fdc0311a39076e0188d0483b300c42c141d780622e120e8c03110dd071601884c8837b00c498041bb80621b6a0dbc0311e1106d60188bc6836700c466b41b1806214ea0d6c0310a15069e0188d18834700c452741a18062366a0cbc0311d81064e0188b88830b00c48584183806222ea0b6c03127b5055601892ba829f00c495f414d8062))))) (q (q (q (ReplayFast.packedGroup 6 0x6f451b40698c1e027c2ce811f006209cc053860527a201a413840cf862613b2059c65b0062043204fc031024902361a682a6811300c40f04069806207440f040318112193404682f305f201a42d480a9096a065c33980af05aa0b4c94f803121024fc4945406980d2038c057903d107a0502046c08d011247f40b38b86811b01a481e80e30b2613e4046820f0c062caa046c069207a038c27c859301120b6405785f1011a4a7c04f865b04fd027e34184b7093208f412c408d85b217c40578069207a038c27c8089011a196c2d48683096e12640a0408d8112074416c85f10bfa02bc0b3816b00d2193404682bb041617cc83781a7033a34ec0ae408d84d643443434089815e19ac1384069815e01a4071801701c208a40cf83d10c0e190c3f287df0f121eaca14408587a208cc05993e480d3169c034812b05d6013c046944080d302142d3808900d20952044c5a7015e023404281fb013e059c06740698b4e0214057808d03f617cc10e81d10452038c070864d04f601a416b824f05b6075c0b585ed0c4e0222127c64310922f720ebc0170b4e1a0c343819d223e3a742b881d683f707440638c0705f2093c25c826b0be21a1a042c1df01c6190c11480e1010902362d3808d068212dc0e882290c0e038c00b849d0c860f4491b87b51431023604691fd034a2e1a046c0e303f60f4400b85a703a2190c11480e1050a0234144828707de1da415e4289a52e0c54149428583f6005c17d85a703a20aec788925721a107ee00b81408377112422e419f83720b3412c407f833e15e46e981fb00fe06ec2d78e8e83f70a4c81e801104520a2473c419fa07a0a146e98301052613dc0088141033e0974053844b234d067e0fd822b0c060a4c18482710c82067a180c011207a0a4c27b82851ba640f4092830104510afe0278680828b09dc0ed90771d2d041608281848207040c088410ba6ba02ba008c01101ca007603e8210802342d4085913716ee03940d28011057e10dc1a291cd003a04f40a2815f11f90afe89b8b7701d61f0407291b1057e110c0af8407227206f2153c603054d0cce4e2855f1385035e06b89c480eb0e1403a4071870a01c203bc38500ed01be1c2806e807f0e5401f4331872e00fa197c3a1007d0cae1d2803e86530e4c01f4325874600fa191c39f007d0c861d3803e863f0dc401f431d88f200fa189c49109ad0bee24883dc82fb12440be4053894e014a177c4cb00a505d60ba805285d712bc02941c58956014a005c0cd001505c60b881c4844f192c11342e980560d5a173c60315250b363029372846713f41e888c882ef19040bb9346831f063c14f89a8845f162490f866c845b50bc126411b845e046c797822d1e69046e08d8232858718643f642c1937a11c44e042bd95621f3215ac3c118a600fa102c205007d01ae324806a8497092c1bf41a385320a5c0d142aba57201e20c3c187024908be7f18f29045e3f9a0ddc5a903750a7e2d08c6e810b1684042415d8b42057214ec5a10a69063e2d0818e8527168452240918b420242147c5a115010a2e2d08926851316849fb42878b42303a142c5a1229909de2d0924884e716847d3421f8b42087a137c5a1103d09a62d0886484b31684620424d8b422dca121c5a1152d08fe2d08b02843716845eb42118b422522106c5a112d5081e2d0894c8407168457342018b422e020fdc5a1109907e62d08a8283cb168455e41db8b4230220dcc5a118b906ce2d08bc4836316845d441ab8b4231fa0d1c5a11695066e2d08bb882ff168444e417b8b422ce20bcc5a112cd05be2d0896082c316844ee41558b4225f20a0c5a1142504b62d08a60824b16844cb411f8b42272208cc5a112b504362d082ab284a28fa070c5a109fd02f613682091e1621ea059c4bb1431022e8d88a850115028e9e38cc5025902569e38cc514c901e6214803e80b7164450f40338952014a013c33d0e1d00961a3803e802312cc00880950b4e005c012803303661a4c621805b25a2009c38183131dd100963498011188612cc04a85a7004a15c49548226804b0044259809500662c5c1228ee8802300cc0088ccf0a56318c89b4011802203940198024802301e4008865721690046259815504920394008803315ca028c89b852b125e032408c8f5a814700cc237407981ca12cc0198c2f00f20afc25981b90e0609240aa407981ca004401984b30d2616841b087d90a5630bc0648fb70b02047c09b8c2a80670a7403c80a3002200cc23f811e8067028c03c801106c21a4c14e813f09661364115818106123edc2c08fd91cba02cc0aa86f10dde46348c080bd226e3d0c06a8093007a00cc7f783731dd502f672e91b1028609247758fef040640d2051c079007e1a4c25985a7012a005c62181b300b6027c05191b10eba0d8c22190d90e1901e625990b5024a0a742598501087a08e40708079021a1f4490c8a3f13ba284c4e480bd149903860b382ef01c101e685a84b300f2049632b809480f301e411c829d023316840cd4079870a04fc26c81810612050405986f1231a08340c0813f09b20c240a080b30de245dc85a87c10fa212cc2808239070a1a4c0b0811900f2049404a8293076614c47728c911dce12941ee4161870a1a4c25991171d6a2fe41d68ef11dea324429881610b5e0fc20a0c7c109661404349814102de) (ReplayFast.packedGroup 6 0x576072899e82ab03943de82f0828b04344a74141838a13a2045c0030116342c45c85af20ad01d601b80748117000c07281410c4a4ef431c865b028a46c40458e47000605049de81450c4a18e432d808b1fd64f0c18e90388117022c0f841458006050465c8edd007e412c19790470aa2415a0a0c155028a050476e41458006342c0a2815523aa02020aad04b000600fc76e809d1a16411c92381458b6e415a0a0c32f2172411a096c02d02572bec10e82d8823f288c08a8471147104569788003022a285408f8a4102562c545238777144504ae20c8a22823f000c08a8a150d1e1044523859b1446272c26e844925e2292c27e86dd136504665848002822b000c5118b090831044e2cd859916dd043606d810d01ca279450c874d137904364de89a50006288c08693170aba15d42b98a1b0c0e188450e84f7143e2b7421587a108c214da086c0db02170c7450c40db800600ac51189a5137a036c00180e513ca0b8430386410d1e286c1ad8a1d249a0b74152908f038e274c8c48073140d036e07289e501b626f2072c0e50005042628d83d88207246408440e3897602ba070c0df037902d63d3874122b61adc0ff80b512a50336a23843e8167181c32180b302ed02c64f2847113d1029e8ba8209019a257a048cfa108ca416a047c08f013a0cbc771408f9dc200fc82f408980060bdc0b6843e80ff3b4c197902280fb250c4f58a31138629049be89aa80d3000c07281af16b1011600186370c4a0812018c43f0309009e9638102803b05d4017401b819a1352008c7cd0f8e1e6c3bc8318800708a4053800308e24a52001c0110006007400d807d00fe08e420c819a802309c43208003002207eca17811e803b006c32381fb0532007200dc6070006006c324807d0d1a4f2c0cb903d01c613e40c3801b00fa01a40b0401b81c2006c0018011146d006e13b81fb0539006684f80ce800f190430284490c321a8a001c229014e000c55881fb01c6190c01886510e5e01f42388419000e02243458f18800f07ec01880e30c86000c20c8471031e01f404887ef0035000e30781fb0062029c00182290c0a038c32186510e7a1cbc003801916ea06ca00cc6050c8619443978117055a1f343d686eb004e0b7c171817f190e04848f2829b27a6176c0228587064e0064388922b2309009e30287ed0ba2321a003c15515ea05ba001c0310422029c30280e3023210ac3df81fb004e09cc2e085bf0656157400180070281009e08c801a800f046401880e30c8607ec70e8cf503be490408a4003814e02c40b081fb0062001c30280e308561fc404f860f01c607ec01880070c0a4d7c3bc90fd01620b9417182290232112432181fb006247bc3d6860508561d1401384710c86181442b8431084e0c440478117022609bc001408f88ba0aa42ed83e8804f00c432181fb04d2081c145933507fe11748f2829b27a6023c9158343004d02ce14a8c86816307ec01880070c0a4d7c87e80b102f22dd410140b181c610ac3f882df013f1864336400781c6190c0aa80070e5e06c45e8817a80d302cc034403181620b1403480b30062038c321809f0452181c086812b03724624880810a825701a405980e3013e04b458f812b049904b607180690166086c095d21d015d04360d589e5163e0802058c1fb04520584058810d023e068c83b812b0c0e01440a281e48257181c0fc82c901c5043605890770452181c0fd810d07ca076c092c61b0fd90436058907702c208a408682cb061a0932086c1fb0462014416581b88163183c114860703f6058432387df0e6a038c058811f10060492058c22900fa08c408f409b822e06ea048c1190d1601ca044c29f09dd01fe03e84b10d16053c0b885a500fd01f693f807c803b0074883407d80fa4a540718089207a050441e825c81131a2c018810d0c921074044823f03a24e3a044c25d0062038c086808905262ac411485030b4e191c3e693ad0ed214b42b8834101060cea044c25d07a200c4323810d264a1eb43e685cb123501f694a80e300fa0224121825d0c0e113455b408980fa038c0188213021a0b3a03ec25d01c608fc1e88031058a0a3c0968ab1235d00c601881610282043403e91fd011202c41148091023e0574322825d252a49542178d1281130bcc8fe868d0112087c88f82be80fb01f4086812b00d2022432d80e304ba0f4432182290c1e181c04d90ad089a429c3d582db096e4c94653829282570a3403e810d0576381c70186510e5e08a4095811e843f0bd40b890d516ed01f613d91fd04e500c60b0810d01c6087c321803104ba063c11486070ca21cbc116807d00621e12116c22908e24a0c100421f845200c40718643045a0f4410f422d806208a4303810d0c861f343d6821f0b0e176455b421f821a0744116420d9d76029475c420ba40a072c24141bd89864b0208cc22901c606f408c81fb8b22038a08cc21f023106f64f281ab040216440284119806218143ef87ab0f521fc41148119022e441c0de80e283af0d04141411982aa0464028817883a3096408b820c837b176c14a85d1052e08bc0d8419f9d4e3e041988f7a833b00a415081cd168632720b3c3211db5046e749803f0235042e08580e282bb2ac4328872f02570074941410d8b360502070c0691562038c059858f015e05041e886432712029a034c64d00d2)) (q (ReplayFast.packedGroup 6 0x3740058005006e070c00989530d5e1be4007855d0aea008407285990046070c01b81e7250649ec395402181ca07a4115934c801f002c00280dd006e254c356915b221214c40368efc800b0394001800b01ba01b4004808b000a1364347802b162a04540a2864100b60ae409f81571e3201dc35686b322b61bcc77e8575001e41ac7c68fbd24823522002c00b0012001408f81710023039405888850581003e12d827b00aa454441c92d503e2049c0e0801125f607f483593ee800b000c002806d0116188c98b86cb0aea15cc0109151001e073c11b8184804336e47c68fbd025e46942cc93ef05ce26b2009c0dd006e043c751400b8006037413d80090016004c02b8021005200b446f929b027e2b3403b86b30de6013498b811f0c8205c403881d300c6114432d848320c2040a031c0030012002c0098057004200a494d88df027e2b3406e80770d661bcc016804d262e01c408f8171030201bc031407183023f847e18a5717d6402c211901280df047c32080bd263207ca031d0151fe63f6c7858a5720c9013600180e5068209ec2ae85750ae60da43fe934d038e24640b482810a26264a010c0030012004c0108573075e08240459011009a055c2348f928043000c004801300ae002c06e806d011600847f0803712a61ab435991490de6013409f8157262e0f247c98fc3023e0cb40ca817100b600bc07a8131020e11c4854404d819224bc07c8f93028e3f0a010c2090006002402b800500da18941e4832d0a9a060c017401380da0f2c001800b002601b40048573030a08248078fe10042013466e82c6809b3f0c09f818114ae30cc80590131bd2405a010c0c902a63f0a009c00300da002446f83cb0ae600a400f8127030a04fc00580dd00ee1abc8c08bf1030200247f0858503123cb2005c00300da002c0098839079606142b982c68027000c03685750795002e004808b04f6001403683410016003c80a839b002216e480b801306ba04d41e44013800603940f586770446071c1418170802301548a881f125aa0da40e6929f024d003e00186330c6a3f342ba81a7039e05bc07f400b8006072c78e851f245a18940c1835c8013000c01080030026002400585730aea022c3198d4710724b540378f6500c63a9c1db81931ef6118c7bf84a11efa003c35c870b00e1003e001804d1ed2022c0098009001615cc0378f6500c63a9c1db8f7b077a3de4008822b227e003c1e984691ead01c6001804d1ed200240058573002601bc7b2825b0aea018c753804b03ea0704008822b039a3d9c10b82c501160edc7bd88391a8e4b54319819308c6128c7bf406fa23a000a031c04d1ed2037400980110456002c004855d1a823514037807100c63d9a038c0030aea20e42b981cd03ea0b1c28b406f82a201da031c6ad0e162afc10c404d8006039400980110456002400585730aea477411d824524c23d9c0078f650392097c02684c725aa3d7483780d51d4e44540a880710d5a1abc3859181042e024c162936e809b000c004800b0ae6018a009c00300263da4004800b0ae60134031d0bf1f05013607280031ed2131c8378ea702a2099c0644013809a000c004800b1ec2004411585731a8a004c75380dd006e254c35686af22b61be403193991ec9018e01b81c31d46494424281e88027000c072800900160044115857301160edc7bd80631eca3e0c15c813f02b201ec7ab8f5d00263dcc36c84631efd018e9cc8002809b000c010c009001615cc2d78f82802303940018009001615cc2ba855d1a8235141468f69269a07c47b092630b32071c1408011132625fc6b8898927fe00ac5e690cf023d002e001800b262e047a005c00301ca05c402d86671f0200246a2808b0042306c58a85ed05722b340058f690b7201341518332809b039414b82b3190e24e2005c0e51f020024045800b23ba4b5c1998b2f1dfa3d947b98159055e3d5a010c0e500423dfc25e817113d200f615989c08043039433386191f02350425b801b1d9a0a447b485b919e10026045806f1f0202047bd803f1d4e008409d81591eae3d740ca90c101a246c400790f11ed2018c1a08d411a8a01347b2825b0d2a3d8401e8235038600241ba83530df61c140f4404d80064304063804d0dbe45d42b79244810301bc7c080210aa23e0a010c06f1f023de404e8f7b065e3a9c0108081018e3e0c2a085b0804302d47b4806f1f023de41978ea72362003c04e8f7b17823d946a08d450042012c7b090af001102d67bc806f1f020cbc753809d1ef63ac43f0406f80de0ca47bd406fa3b20c8c7bc400b800603947c081790c4a140c005806f0aae09ac8378ea7064a4b647bc406f81ca002c0bc850318ce0a340cf91d918f5002e072800302f2140c31285310a1a3e0414685a71ea6002c1ea88cd239e3a9c7b3911500de3a247b2406f839202d4037417982f63bf40bc417b81ca41bc1358f8282f303940bc83ed0b4e0a320bccf811d4e067c19290b91ef105de072859b0b222f5202dc05b1432000c566810c80b703940b889e50c0e26f402d8748821b043449e4175821a25620b8c31b028905be29281d9215607c20a8c15302a23d720a2c9a91336000c0b7868f0822058456681450c0a186c0b68aff1e76334a0b7c9ad01ca267c0018acd028a266c302816d1602268a0b6c0030d1e458a0b0c99b05c2) (q (ReplayFast.packedGroup 6 0x841bf84d50052031409e80c701ba016e10e848a808b0544016802106fe011406280c701ba00b4010837f087649a402e4045a2c649a40c240318af60086010804500b64d2400180310b5206ec04992450292096c23881c680b7016c0ea8029003e1424063802d00d5016e01080310b52011404981f1004200c42d480c7020a089402281bb016e024c014801f0a12077402d8547011e03cc2058184811f031c0758401023607640474105804200c40dd80b70caa00a400f8509027e00b457d82d90222074c082843b073a13c40d1819516990416331920b01e60e741fe840b21b20412018c0b700420114049802d003e00c409585aa80630114049802d003e0d949a480b7011e00c410e40b7816e06e4018c045012600b400f836500064d2401840b7844606e411d8021027e196c02a80c5016d008601690d9008a024c922818501e203ac2a78021029a06e404781630439046e1368e890235058e2fe8029003e14240638b4d033e09b4101414d830a00842fe8045018a031c0a98003037a10fc02d81b7016f00a400f8127016304f405b405b812607c4014801f0a1208cc11790a103b9008605880452692007c01681ad15f6024c2ae805b12322b2c010842526d505260a4809d065e3b5a0a4ced5007e40c202dc0b1037a00a4062813d016e04fc00f86490252052402d812682130c8410640b18052007c284813f018e00b40dc8ab5029a01ae2d981a280bb0874047405b818a031c5f6825280af058c0a54045827e064c014801f0a12031c01690d90b661552010d2450309002621f919702a201e409f8158800b0024045800503421c7402d8cdd00ae01ac0108045028e017486c818480d7015c02d8009000a05448b18d550161017666e81091d59015e905805680b700140fe805b0832286202dc0050639015e2c78005011600240d0865b008a069c04981ab00ae047c02d81d702e1015e2c78005011600240d0865b008a069c04981ab028e157402b81850a8205fc02e82db141a08a453c85a92471017672c824700b9015e02b923f00d6049a123ce5908e250bc4e0406b86c208ec03541ab800a29544d441a7800a022c00481a10cb601140d381ab048e26920d5c1a7000a022c00481a10cb601140d582478af639842d3807508e2096c81941ab8b1e00144de942f1cc239620d3c005011600240d0865b008a062c2ae858f141a169c03a8afd034e00944c581c7048d069e4dd845f1421062e2d2857a8163022c00480050342061405881fd02a2011466e837f012605c2058c005011600240d08021008a02c40b8c08b034206142bd854120e6022c0d0818a8163022c0d081850e3a09740b880b083170cbc77c41718316048a058ccdd06fd00f62388abf1469001600281510043054c01e40058042001408f80b102e2157403681ab225613ac8b184b720d62ed40378441138905c60d58efc8163001401ec11f02e201f4058803c81cb166c50540b1823e11c402d4005800600140108ce5034e46941608599285e11f2010c021001101f607280b08057039403e40038056000a0b4c0e502d103f607280fc82030394080425f85ee000a00ac015000508861108002838f03940e3425d8822000a12dc0e5111d096607284de84ab03941fc424f81ca1222126cc1b0005091618b800284870b4400141f783ee000a11fc0e504f902de07280b6847b0394597423b85d2000a11cc38d000508de07293b6846b4f0c00142338006039467d423181ca4d32117c0e5079a000a116d369000508a6072938a844703946e5421f9e1e000a10ec0e513bd086e07291dc8433039483f4217a77a000a109c91f000508468318002840f0394899420381ca0c12100c0e5169d07fe405800283fb2b3400141fb9082000a0fcd079000507ce07286ba83d7039424941e794d2000a0f2c0e5168d076e0728a9883b303944c141d181ca41ba0d7c0e5035d073e0729262839703945c141c998d6000a0e0cc71000506f668580028377039460241b981ca2b820d9c0e514cd06c6072892483572c5400141a78cee000a0c6c18d0005068e7d78002833f4e94001419b9eee000a0cad3a10005064e98b8002831f2eb40014189a392000a0c3c0e5210105fe881800282f718f400141799972000a0b7d0c90005056631b800282af18d400141538d12000a0a8c68f0005051e3198002828b18bc001413f8c4a000a09dc0e5136d04d60728bfc826303945ad412f81ca27aa08ac0e51065043e07289e4820f03944f1410381ca2b6a07cc0e5127103d607282fe81bb039417e40d581ca2b8a068c0e515d102f60728bf4816b03944f740938ade000a040c573000501de0728b5680eb0394146407181ca27a2037c0e513d901b62ba800280c718ec00140558c72000a026c0e5130900de0728b3a804703944e640218116004e072932a8017039415c40058006001403683c907960cb498b811f02e2002c7798002801f039471b400b81ca0b0415980b0800b001400580030ae6003c7fc911f202d003e001857325ae33dc81d400b800615cc2ba855d000a002c0078f9b0f7e170a007c9ad1356166452c921280170394045800b0df21abc1818074801703940e180370aba001400581e904560a34123400b8386166401b855d000a002c2cc85c50f7e1c9c301940323a1002e07281e704560a3442f40058006) (ReplayFast.packedGroup 6 0x44565801d086e222c2ae8425214a01fa000c01d0042000403680110aba109403f891915964292000c1bd003e0db4231801b00024834016809d003a017c01790268037007c2318469013a06f48ba80a700363e7a00fc021005a027400e807f00620264110801e8063018c2f6816f0cb6008404e8011003a01fc4b4801e80430084022402d803a01d2010c01102f60084272802d0426322402b4021803a01d404e8021007e0c7c017c993050201ba010c09d07024134010807e805b00442728244802302740458011005a020c00e807500a601140bd81512362029401c802f1cfe40948b1824e805f007403a8067049e408a016c08b002201140b68a0d06c202941c09042800b371c88c8ad300960014017401180fe0074008817b00da1864016891908f500b60a884b709860502008c02d00fe06f4018806d02de018c1e4865b0bda4be40ef836f0b5e037c00889ac8063007400f807e805b007403f8d8b058e44640fc801f959605a48d282c10b3201443a489a8803b489c02b8089013a06f400e821b217e03b411e89f1003e00b416c85f105420154031823700da497a00fd227003a06f410d81d10492007c04e90bf0121007e0de801b0626054411a81c5109d00760448031023200c40a88089003e0efc00e804704ea13ca023c15101ce011c57580ac8063022400f8031076e016a018c089003e16a41df83bd076e06f491380311f72133c07d8f15081900c604e81bd0b5d007e00e808900fe05bc031817b0cb617b497c91a50b320b0403e805108f9007604e801f037a01a40b7806302f6196c32e85ef0be217b400e88b3222e03bc0f781cd0a9e028494f8c2300f248342d780f5006200cc070903e803b01a40b780630be217bc32e865b02f6012c044809d037a01ac02e801d06b207d40e6854f253e0fec2d7807901ea00c48204079839a0b640ce84230065017604e806902de01ac7da817b00c617c404481bd16a604e42db81b91d9a122c02e8ac300f1007604e806900d63ed40bd808b0096077c044801f037a01ec050820f039a07d41aa801d0202136c0de85af01be3154047401d82f602740de801d0b5e305c2678fb8814305ec04c80630be205bc32d809d003e01fc0de92c30b5e037c62a8463011e0b643f180ae811f01fc30c81bd006203d47168cd280d7018c2f6816f0cb6027415a852710720b1a034c04b011202740de806d076e0ef40fa81cd00d2196c3298151028a094402d8f0d01fe16bc050904880d3012c044806d03ea07341de83bf076e01a40358aeb011e198c25892c2811f02241df804b076e0ef4279806b811201b40fa92d5011e016c25a80fb00d605f2050cf7108b60432047c0550bd6050c02d85a9082d01a6044804b00da4b541df83b7037a0314073807b027a3c5c58b84f309aa01a2044c09d037a023c8d88089008a05440bd80550af617b42d383df0486071413a8dc714ee031418984ea81130224542925b00aa05bc2f6869f0af5023e04e808e80a71094029401f814209b4058801f027e085c02a83770905007e1048f0b18ae007c096802d837a00b2058c21b2411028613683cf027e085c02a865b1906082a04ec13f02f2020402a8151008900fe052809d007e022c81191171da5016e0de80450142026405880b700b6135423481a91f4102de2d7905a8163118c04cc045014206f404c808b25de3b22050c08102f102668128045037a16ec8279051010216ba029c0530409023e0de83810b5e414401f8ede811303b454291b1046d01fe0de811e80f33e7c234904c804312dc26181c50041017616d81f7047e0b6453a80de80b7006c2da405380a6029473f816680a700e41908ed8806305bc0de803103ed013e08f8c110585010e08789bd13a6071c7ac402982aa2b4406840058052001406280ef0086011620c810a80872d240e0403188e2072a016c21d208100860a884ec800b010c010857b008600c4016802106fe0314014801f186200140c2804f008a14b4331818b087e000c02980cf015d014e00f8029018a049c014826700b50116010803100860014016837f030a013c283801f0052148c044812700a600c401480c5169213b402280430c9a13c4094814726c20adc07e807e80a70084002802d06fe061402185230062013c044843f00d6033402e805280d7067407d405d818a051c9b081e280a700b49f8803100a650ea027c507018a196c32e8151028a0334a1d81e10131001600f802900860114018802d24d2149429080050876013c0ab80c103c20594064848d0219013e01480c5009e016e09b800b0295013e014801f006249a4002843b036e049c0628976800b49a4022802d00420dfc062802901e601ac94e8409038225dc027840f0009013e0d78108808b010c018802d00420dfc07880e9030a4914292852127e601d2021c021005a01e493480290086007c0188b230326031c543802d15f60862018c0210062064c891802d06fe0314014813d008a135402d4043804200b49228078806300b406280c701ba2ad4014801f00ba0634018895f02be049c001843f02a6065c2ae804313ae26a43238607131e1304038404388e215744c589a513a6071c2ce80428063017406281bd005202c4018802d00420dfc02e8029003e013c0358126809f0614027825680d7005c050807501e50176022802d018a)))) (q (q (ReplayFast.packedGroup 6 0x157409d84c11301001e22c8006803303e40cb8106801f003c4e24007800e266a009d0e1135a003e04080aa800f44ac000855d000e047c00189c1001e01b42a28abf138d001e000855d000e003e98d89c2800f199c0038009002216444e340098002024c036801703f616bc10a8306800f0004036912b0aba006400b842107c626ea000c0390c82001c0ef801b0026000400885990b3a00244e1801f1301002601c8641000e077c00d80010022166400988850052007c09740018012000400d8039000e009c00740298c0e013434c93c6801f002400081e1003626f40048013000200e400381df0c82007c00789c320d602344dd40138012000400d8039000e077c00c8027138227144de86170025009e0ef861b110a043c0098070803319040088591016a271c12c80d280230434303865107fe1cbc9e38010802702bc25d937b1891002600d86070072001c0ef864100121944416872f278e26d2004c01b0072001c0ef85990b22002401488850269002601380130b36006400d800703be005c00484348053166401380190026006c0898077061a2d12013c019003600e400381df0c82009c2ce80950e4a423c04f40278c0e1944416872f278e025474b8036803307cc01c4013807207cc00381df0036028c01c86410002181c39786510b221c94847866d0ba2186c09882550d4d0026392908f013e00e2000c001096207142598039001205d45b882cc801300e400d8001001212c4303800703be190417093c702ee436a004c0010962071400d8607007201145b893a280030024126860d0be217ac2f781510036181c01c800703be064c000801900e6053c498858f04824b5441c801316860b6c64e83db151e00ca00cc24d0c1a00640134001849a17ac0a88143027e00a40cb883903224a8400082aa804f05440518725211e2cd43944019849a17b432081b10032028c0f5872d0e5e49043bd80b90136163c9c081e48033093409f81db036217ac0a8802903fa065c0f28425037e0802004c00703be006400d800901461cbc0a8824d0bd607c484c86070072190454a86508013064c00c80f5000e093409f9119004e47cc03a922d02a212cc0fe818f005e0bbc2d78279158a46fc1b18008805f063c259815103260694067401982a2064c0178031096600640574031800e093416d801b03be036c01893c700220ab2018c60d009200e2017c007049a04fc88c802723e61cfa013c04b00b20aaa009c24d0bda17c409f883905b2073400981ef0555006e89580390c32006c01189ae803f001c00585a70336079c196801f004d00a612685eb03f5009e0f685a70336079c1968363004e25ca00fd383045900763fe8825023a05ac13281870bba309a003c01d000e00e43208d730fe2027a003c029003e00e400e8007225600bc30d94230b721fb2017d12b00720074015c9c7138a164404b401f8052007c56580390c82270c62d84388053081c01c801d027602d430d80238b221fb200ec0390c82006c00e810f03e604ec05a82970b22321c07c82cd015d007e09f93030cb6056200ec00700720b8400e850d066604fc12682c0803b00e41708007003619040f9802b005e271c2c8801f01ae0074281823903c20044151401f805e07cc17081f906820b3409080af1269006e0b08038800f007c003824d0bda04fc01c89a5133605744d682dd0f92006c3f88f530f2e26ac5b48e01015604644d1401f800e093409f80390c0e007c0118029005613dc2cc86410f524cfa017c10f05c226f2015c12f05c2270a014c9c505c201ba011c023003e002c003824d0bd604fc0a88193005201cc0cb80f5006200ac7ba8cdd005e046475682aa8057045c22d84e08053001c01184b1003e181c126860d02a200e448c91648047181c0c9804e803f181c0038151032606242d2804f000e054410883410312163c12685ed1ea600e401182e1003e05d40908934803f00e4170801f1379008e08783410b1e048407c801f8682163c5299342800f00e4015801f004600a43038297006a3d4c00b804505c205dc08784f50c82001c3ef40458c0e186c60887ec806b007c0148023045600e462d8051016a186c14b860726be1ccc62c864100a21ea43f88abf007633c405f866c80532c440148045159600e4092801e80530114565801f0056064c01c864100520b8406a932f135e00d41308102808b26a40118039003e186c015819304722c442d78e8b0fda33c40718028804700e400f861b0056064c01181e1162203d40148e4b0fd9008e5858607003e00ac01c805103c2013405a92930045007e01c8641003e011403a80d91fd208c42cc8d5b1335011601c801f017600ac32087b124ee09ec3fe8044803f02ec0158039003e005c5b8804593824c3435487931375007e0f0813b032603d403a80bb0072007c01d8a8d205d00ae01f8193007227044a08a191352045c3208bd1285e1c942c785990b22423c01581c9017a1f2464b403f88e2043201dc641007500e60c9811e801f002c41c81930b52486c054811d22a205cc007854e804f140c12e8653027e060c1ea815f0266009a018c19301ea072c2d790668027016499d400180260002017c15b000100b60ab80008043051c000401f8502260200ec55d01ae04fc126401b850225fa005c00b000100468e9899a80030084000817b00da) (ReplayFast.packedGroup 5 0x604a178643019500260088007a2560014000802d0aba047c3208007021e04ec14b861b0012073c026806d0b3a321c07c87ed03e65094083802501060fcc8f74009823e04ec30d8297021e190400281df000200240978599190e1fb407c810f005a15740f9864d016a006440280ae801304ec14b810f0c8200b42ae806d0126169c037800905b607cc113814f016a164464380f90032097c04282ea8013186c087866d0fe21c9c5e880f9002e041c2cd80831ded001e08f912b000a00040038009001600344e18093005500364de811f0c8244ac2ae85990fda173430b800f1f49002e895830b023e157401d89c6801300040028007023e1904895855d0012271430b8d2b018607cc36089810016270c03689c7157e164467884250a8a12dc27589c0801726f408f8641005a15742cc8bcf1376065c0da8935138e02cc07d4009800200140058007137a047c320912b03be15740408093138603642cc80ab024224d469781f3003a1e62003c11f22560b84003830f05da1d0a003c2e1052e19042ae8e9700a2166400380091e0e0664a1184c507ad00261708879249a01840e187f10fe61c9c39987a325062a6c02080f700ca021a003c59905c20a5c97387470562302c3f887f300c2070c39387a32506010407b81e9010e1bdc8ad806521fd00160038005023e00244428007000a047c00482e10c8200042ae89a5001a26ac61c8012801b44ac0038005023e00241708001012626b492682630fe100260ae810f000a047c3208007052e002400a8c868013043c3028007000a047c30d80090c9a06cc01180b48013001408f8641000e00a411580f9022a043c000802d0aba006c00c8009025e0d3498a800d0f7e01bc04080830b790026000802d032e0014036801f0012108200fc02d0aba024c498806f003e02d200dc15d0c9e166c00c8028800b001400840158b2202d2008c10f000611c403840058006001c0008005003626a400a8011004f164451a4015800626a410f80e50029004600880218c8628d200dc0050036087c01f401b807e001400380010036009c00280030c92001c000802d0042268c21a89d1002a1c94393858f20d61cd43a281231f5a01b404990870a4a10fc125820f08da0612013c59b002a0c6a00dc005000e1924000802d0aba304400a89a5134610bc4d7801b1356024c49889ad003f2dfc175401b83fe02ba00ad3ef0c9200b432285d30c860054175893114790016001912b000201d40028d71131d00162ae84c10502369c69f81f11c1e01b419780051991001e00380030581001e08f80070002157400d81c7225600ec50f401b823e001c00086050c82)) (q (ReplayFast.packedGroup 3 0x1d40018005000215740088471161e071c5038a1b085e01b4007401180ea0014000855d2072282c12d806d0106003e21f885e8017000c000855d001601b40068011084200f4321800e8023002c2d38001005a0044322935901f6053a008c21f0002000c005800d0ca21cbc23889c117a22502006c06d0aba28640068545157e287a005c649000200b4005810d1436065c503800d0f521f7c3df87ab143e15744398c470692020450e400d8c86287a005c00d0002002c0018649005a14a40cb84711415003600080030aba00341a68873001f11c451a400d80064692005c1170016270c8b7942e8017000c1608003022e) (q (ReplayFast.packedGroup 2 0x26940008003023d000600289a5000e26ac000800901021062004c9ad02c2185c2cc912b0fd9001e0008005134a01b420c40038006152a002c00518b600048958007000600140068471004d001600480072256000400580052256003c001912b0aba11c44c780210981003e086823b0085001689580070016) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32286 : (runProg 6 (evenMask 217) (s32286,get4 s32286 0) p32286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h44 h46 h55 h56 h64 h77 h80 h84 h90 h91 h94 h103 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have good : Claims4 f s32286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3978 u20 20) u84 84),(R Z7591 u28 28),(R u1 Z3 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1962,Z5642,Z1962,Z1962⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6492 u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4315 u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u56 Z1197 56),(R Z5243 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u44 (R u43 Z2251 43) 44),(R Z5819 u117 117),(R u44 (R u43 Z2251 43) 44),(R u44 (R u43 Z2251 43) 44)⟩,⟨Z3259,Z6682,Z3259,Z3259⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4757 u20 20) u84 84),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1602 u91 91),(R (R Z5369 u90 90) u117 117),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u57 Z2524 57),Z6056,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩,⟨⟨Z652,(R (R (R Z5058 u20 20) u84 84) u91 91),Z652,Z652⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5471 u91 91) u106 106),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6296 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3733,Z7165,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4119,Z7668,(R u65 Z23 65)⟩,⟨(R Z1070 u69 69),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),Z5680,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6522,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z288,Z4427,Z288,Z288⟩,⟨(R u121 Z1279 121),(R Z5275 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,(R Z5858 u117 117),Z2332,Z2332⟩,⟨Z3324,(R Z6738 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z488 u106 106),(R Z4839 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5398 u90 90),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2598,(R Z6112 u80 80),Z2598,Z2598⟩,⟨Z3548,(R Z6916 u55 55),Z3548,Z3548⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u44 Z1833 44),(R (R Z5499 u91 91) u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 Z2790 62),(R (R Z6348 u55 55) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3786,(R (R Z7256 u28 28) u55 55),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4158 u20 20) u84 84),(R (R Z7740 u28 28) u55 55),(R u1 Z43 1)⟩,⟨Z1109,(R (R Z5182 u20 20) u84 84),Z1109,Z1109⟩,⟨(R Z2078 u103 103),(R Z5715 u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6574,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4527,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5314 u90 90) u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2411,Z5978,Z2411,Z2411⟩,⟨Z3378,Z6795,Z3378,Z3378⟩⟩,⟨⟨Z547,(R (R Z4914 u20 20) u84 84),Z547,Z547⟩,⟨Z1712,(R Z5423 u91 91),Z1712,Z1712⟩,⟨Z2645,Z6149,Z2645,Z2645⟩,⟨Z3613,Z7009,Z3613,Z3613⟩⟩,⟨⟨Z811,(R (R (R Z5095 u20 20) u84 84) u91 91),Z811,Z811⟩,⟨(R Z1865 u108 108),Z5576,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z6398 u55 55),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,⟨Z3828,(R (R Z7413 u28 28) u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,Z7777,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5206 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 (R u43 Z2191 43) 44),(R Z5762 u106 106),(R u44 (R u43 Z2191 43) 44),(R u44 (R u43 Z2191 43) 44)⟩,⟨(R u126 Z3205 126),(R Z6628 u55 55),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4658 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1560,(R Z5345 u90 90),Z1560,Z1560⟩,⟨(R u44 Z2472 44),Z6008,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3430,Z6848,Z3430,Z3430⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4977,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1759 u106 106),(R (R Z5444 u91 91) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2668,Z6190,Z2668,Z2668⟩,⟨Z3651,Z7090,Z3651,Z3651⟩⟩,⟨⟨Z869,(R (R Z5115 u20 20) u84 84),Z869,Z869⟩,⟨Z1924,(R Z5612 u106 106),Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z6438,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3874,Z7496,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4042,(R (R Z7596 u28 28) u55 55),(R u1 Z7 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5140 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1968,Z5652,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6498,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4331 u91 91) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R Z5248 u106 106),Z1222,Z1222⟩,⟨(R u44 Z2255 44),(R Z5828 u117 117),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u126 Z3291 126),(R Z6708 u55 55),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4762 u20 20) u84 84),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1606,(R (R Z5375 u90 90) u106 106),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6074,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3506,(R Z6891 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u77 Z683 77),(R (R Z5062 u20 20) u84 84),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u44 Z1820 44),(R (R Z5484 u91 91) u117 117),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2741 u55 55),(R Z6306 u80 80),(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3739,(R Z7200 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z7696 u28 28) u55 55),(R u65 Z31 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5167 u20 20) u84 84),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u56 Z2036 56),Z5686,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6530 u55 55),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z293,Z4442,Z293,Z293⟩,⟨(R (R Z1311 u28 28) u30 30),Z5287,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2342,Z5903,Z2342,Z2342⟩,⟨Z3335,(R Z6749 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4862 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u1 Z1672 1),(R Z5403 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2608,Z6122,Z2608,Z2608⟩,⟨Z3566,Z6952,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1837,(R Z5508 u91 91),Z1837,Z1837⟩,⟨(R u126 Z2818 126),(R Z6362 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3795,Z7265,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4171 u20 20) u84 84),(R (R Z7747 u28 28) u55 55),(R u65 Z63 65)⟩,⟨Z1118,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5734 u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6592,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4561 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1469 u30 30),(R (R Z5319 u90 90) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2430,Z5987,Z2430,Z2430⟩,⟨Z3385,Z6811,Z3385,Z3385⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4919 u20 20) u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1724,(R (R Z5427 u91 91) u117 117),Z1724,Z1724⟩,⟨Z2651,Z6160,Z2651,Z2651⟩,⟨Z3617,(R Z7021 u55 55),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1869 u108 108),(R Z5588 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2935 57),Z6406,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3835,(R Z7436 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4263 u90 90),Z7798,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5212 u91 91) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 (R u43 Z2198 43) 44),(R Z5767 u106 106),(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,⟨Z3230,Z6642,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z363 71),Z4671,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1571,(R Z5351 u90 90),Z1571,Z1571⟩,⟨(R Z2501 u108 108),Z6018,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3456,Z6858,Z3456,Z3456⟩⟩,⟨⟨(R u77 Z629 77),Z4990,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R Z1763 u106 106),(R (R Z5454 u91 91) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2678 56),Z6198,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3675,Z7123,Z3675,Z3675⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5120 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1936,Z5625,Z1936,Z1936⟩,⟨(R u121 Z2953 121),(R Z6448 u55 55),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3878,Z7520,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4063 u91 91),Z7613,(R u1 Z14 1)⟩,⟨Z1027,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1027,Z1027⟩,⟨Z1973,Z5662,Z1973,Z1973⟩,⟨(R u57 Z3020 57),Z6506,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z267,(R Z4343 u91 91),Z267,Z267⟩,⟨(R (R Z1233 u84 84) u120 120),Z5261,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨(R u126 Z3303 126),Z6713,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z453,(R (R Z4767 u20 20) u84 84),Z453,Z453⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5380 u90 90) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6082,Z2576,Z2576⟩,⟨Z3524,Z6895,Z3524,Z3524⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5067 u20 20) u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1825,(R Z5489 u91 91),Z1825,Z1825⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6316 u80 80),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3759,Z7220,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4135 u20 20) u84 84),Z7705,Z35⟩,⟨Z1080,(R (R Z5172 u20 20) u84 84),Z1080,Z1080⟩,⟨(R u56 Z2046 56),Z5696,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3104,(R Z6538 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R Z297 u69 69),Z4467,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1363 u28 28),(R Z5294 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2388 126),Z5956,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3353,Z6759,Z3353,Z3353⟩⟩,⟨⟨Z514,Z4876,Z514,Z514⟩,⟨(R u65 Z1694 65),(R Z5410 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z6130 u28 28),Z2613,Z2613⟩,⟨Z3572,Z6976,Z3572,Z3572⟩⟩,⟨⟨Z774,(R (R (R Z5086 u20 20) u84 84) u90 90),Z774,Z774⟩,⟨Z1848,Z5514,Z1848,Z1848⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6376,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,⟨Z3803,Z7275,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4183 u20 20) u84 84),(R (R Z7753 u28 28) u55 55),(R u65 Z67 65)⟩,⟨(R Z1126 u94 94),(R Z5195 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2102 57),(R Z5739 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6600 u55 55),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4575 u106 106) u117 117),Z334,Z334⟩,⟨Z1484,(R (R Z5326 u90 90) u91 91),Z1484,Z1484⟩,⟨(R (R Z2449 u103 103) u107 107),Z5994,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3413,Z6822,Z3413,Z3413⟩⟩,⟨⟨(R u44 Z561 44),(R Z4946 u90 90),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1735,(R (R Z5433 u91 91) u106 106),Z1735,Z1735⟩,⟨Z2657,(R Z6168 u55 55),Z2657,Z2657⟩,⟨Z3632,(R Z7038 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5104 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z5600,Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6414,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3858,(R (R Z7450 u28 28) u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4275 u90 90) u106 106),Z7810,Z163⟩,⟨(R u71 Z1171 71),(R Z5220 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 (R u43 Z2243 43) 44),(R Z5774 u106 106),(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,⟨(R (R Z3235 u55 55) u64 64),(R Z6652 u55 55),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4733 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1582,(R Z5356 u90 90),Z1582,Z1582⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6028 u55 55),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3471,Z6867,Z3471,Z3471⟩⟩,⟨⟨(R u77 Z637 77),(R Z5016 u106 106),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u43 Z1773 43),(R (R Z5460 u91 91) u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2695,Z6208,Z2695,Z2695⟩,⟨Z3691,(R (R Z7136 u28 28) u55 55),Z3691,Z3691⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5125 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1949 u46 46),Z5631,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2957 121),Z6460,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3882,Z7547,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4091,Z7636,(R u1 Z18 1)⟩,⟨Z1046,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5667 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6513,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z271,(R Z4383 u106 106),Z271,Z271⟩,⟨(R u57 Z1242 57),(R Z5269 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2319 u13 13) u46 46),Z5846,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3318,Z6723,Z3318,Z3318⟩⟩,⟨⟨Z462,(R Z4791 u90 90),Z462,Z462⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5392 u90 90),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2586,(R Z6100 u55 55),Z2586,Z2586⟩,⟨Z3534,(R Z6900 u55 55),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5072 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1829 44),(R Z5494 u91 91),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6328 u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3778,(R Z7248 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4142 u20 20) u84 84),(R Z7717 u55 55),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),(R (R Z5177 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2069,(R Z5709 u106 106),Z2069,Z2069⟩,⟨(R Z3120 u108 108),(R Z6562 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z309 7),Z4486,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5308 u117 117),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u43 Z2402 43),Z5964,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3372,(R Z6786 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4908 u20 20) u84 84),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u65 Z1701 65),(R Z5417 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u55 55),Z6142,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3594,(R Z6995 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z781,(R (R (R Z5090 u20 20) u84 84) u91 91),Z781,Z781⟩,⟨Z1856,(R Z5549 u106 106),Z1856,Z1856⟩,⟨(R u56 Z2891 56),Z6383,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3809,(R Z7286 u55 55),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4195 u91 91),(R Z7766 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R Z5200 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2140 44),(R Z5748 u117 117),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 Z3200 126),Z6611,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4627,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1495 u94 94),(R Z5340 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,Z6001,Z2454,Z2454⟩,⟨Z3422,(R Z6840 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z580,(R (R Z4956 u91 91) u106 106),Z580,Z580⟩,⟨Z1750,(R Z5438 u91 91),Z1750,Z1750⟩,⟨Z2663,Z6182,Z2663,Z2663⟩,⟨Z3641,(R (R Z7072 u28 28) u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5110 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5607,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),Z6424,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3864,(R Z7466 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z182,(R Z4294 u90 90),(R Z7826 u55 55),Z182⟩,⟨Z1177,Z5235,Z1177,Z1177⟩,⟨(R u44 (R u43 Z2247 43) 44),(R Z5782 u106 106),(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,⟨Z3254,Z6664,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1594,(R (R Z5363 u90 90) u106 106),Z1594,Z1594⟩,⟨(R u57 Z2512 57),Z6032,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,(R Z6877 u55 55),Z3489,Z3489⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5045,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1794,(R (R Z5466 u91 91) u106 106),Z1794,Z1794⟩,⟨(R (R Z2714 u84 84) u120 120),Z6226,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3710,Z7147,Z3710,Z3710⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5130 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1954,Z5637,Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z6482,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3886,Z7583,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4002,(R Z7592 u28 28),(R u1 Z4 1)⟩,⟨(R Z942 u20 20),(R (R Z5136 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1963,Z5646,Z1963,Z1963⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6493 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4319 u91 91),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u56 Z1198 56),Z5245,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u44 (R u43 Z2252 43) 44),Z5822,(R u44 (R u43 Z2252 43) 44),(R u44 (R u43 Z2252 43) 44)⟩,⟨Z3260,(R Z6686 u55 55),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1603,(R Z5371 u90 90),Z1603,Z1603⟩,⟨(R u121 Z2535 121),Z6058,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,Z6888,Z3501,Z3501⟩⟩,⟨⟨Z663,(R (R Z5059 u20 20) u84 84),Z663,Z663⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5472 u91 91) u106 106),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2729,(R Z6298 u80 80),Z2729,Z2729⟩,⟨Z3735,(R Z7166 u55 55),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4121 u20 20) u84 84),(R Z7689 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5156 u20 20) u84 84) u106 106),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z5681,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),Z6524,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z290,(R Z4431 u106 106),Z290,Z290⟩,⟨(R u121 Z1280 121),(R Z5276 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u77 Z2334 77),(R Z5865 u117 117),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3325,Z6740,Z3325,Z3325⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4842,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1659,(R (R Z5399 u90 90) u117 117),Z1659,Z1659⟩,⟨Z2599,Z6114,Z2599,Z2599⟩,⟨Z3550,(R Z6938 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1834,(R Z5502 u91 91),Z1834,Z1834⟩,⟨(R u62 Z2792 62),Z6350,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3787,Z7258,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4162 u20 20) u84 84),(R Z7741 u28 28),(R u1 Z44 1)⟩,⟨Z1112,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1112,Z1112⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5716 u106 106),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6576,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4539 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5315 u90 90) u91 91),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u43 Z2413 43),Z5980,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3380,Z6798,Z3380,Z3380⟩⟩,⟨⟨Z548,(R (R Z4915 u20 20) u84 84),Z548,Z548⟩,⟨Z1717,(R Z5424 u91 91),Z1717,Z1717⟩,⟨Z2646,Z6150,Z2646,Z2646⟩,⟨Z3614,Z7014,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1866 u108 108),Z5580,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),(R Z6400 u55 55),(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩,⟨Z3829,(R Z7418 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4231,Z7779,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5207 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 (R u43 Z2194 43) 44),(R Z5763 u106 106),(R u44 (R u43 Z2194 43) 44),(R u44 (R u43 Z2194 43) 44)⟩,⟨(R u126 Z3207 126),Z6632,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4659 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1562,(R Z5346 u90 90),Z1562,Z1562⟩,⟨(R (R Z2478 u46 46) u64 64),Z6010,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3451,Z6849,Z3451,Z3451⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4978,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1760 u106 106),(R Z5449 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2671 56),Z6192,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3661,(R Z7097 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z881,(R (R Z5116 u20 20) u84 84),Z881,Z881⟩,⟨Z1925,(R (R Z5613 u106 106) u117 117),Z1925,Z1925⟩,⟨(R u121 Z2950 121),Z6440,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3875,Z7505,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4050 u20 20) u84 84),Z7600,(R u1 Z9 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5141 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1969,Z5655,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6500,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4338 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5254 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2256 44),Z5831,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3293 126),(R Z6709 u55 55),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z440,(R (R Z4763 u20 20) u84 84),Z440,Z440⟩,⟨Z1614,(R (R Z5376 u90 90) u106 106),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z6076,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3517,Z6892,Z3517,Z3517⟩⟩,⟨⟨(R u77 Z685 77),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u77 Z685 77),(R u77 Z685 77)⟩,⟨Z1821,(R Z5486 u91 91),Z1821,Z1821⟩,⟨(R Z2743 u55 55),(R Z6308 u80 80),(R Z2743 u55 55),(R Z2743 u55 55)⟩,⟨Z3741,Z7208,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7698,(R u65 Z32 65)⟩,⟨Z1076,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1076,Z1076⟩,⟨(R u56 Z2038 56),Z5691,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3071,(R Z6532 u55 55),Z3071,Z3071⟩⟩,⟨⟨(R Z294 u69 69),Z4443,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1312 u28 28),(R Z5288 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2377 126),Z5911,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R Z6754 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z493,(R (R Z4864 u106 106) u117 117),Z493,Z493⟩,⟨(R u1 Z1675 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2610,Z6124,Z2610,Z2610⟩,⟨Z3568,(R Z6961 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1838 44),Z5510,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6366,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3799,Z7270,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨Z1121,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z5736,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6593,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4562 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R Z5320 u90 90) u91 91),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨Z2431,Z5988,Z2431,Z2431⟩,⟨Z3386,(R Z6817 u55 55),Z3386,Z3386⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4920 u20 20) u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1726,(R Z5429 u91 91),Z1726,Z1726⟩,⟨Z2652,Z6162,Z2652,Z2652⟩,⟨Z3618,Z7024,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u108 108),Z5590,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2936 57),Z6408,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3837,(R Z7442 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4266 u90 90),Z7800,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5214 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2200 43),(R Z5768 u106 106),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R (R Z3232 u55 55) u64 64),Z6644,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4679 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1572,(R Z5352 u90 90),Z1572,Z1572⟩,⟨(R (R Z2502 u80 80) u108 108),Z6020,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3458,Z6861,Z3458,Z3458⟩⟩,⟨⟨(R u77 Z631 77),Z5010,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R Z1764 u106 106),(R Z5456 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2683 56),Z6200,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3677,(R Z7129 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z897,(R (R Z5121 u20 20) u84 84),Z897,Z897⟩,⟨Z1937,Z5627,Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z6450,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3879,(R Z7526 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4071,Z7624,(R u1 Z15 1)⟩,⟨Z1032,(R (R Z5146 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1974,(R Z5664 u106 106),Z1974,Z1974⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6509,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z268,(R (R Z4355 u91 91) u117 117),Z268,Z268⟩,⟨(R (R Z1234 u84 84) u120 120),Z5262,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2306,(R Z5839 u117 117),Z2306,Z2306⟩,⟨(R u126 Z3306 126),Z6717,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z456,Z4772,Z456,Z456⟩,⟨Z1637,(R (R Z5381 u90 90) u106 106),Z1637,Z1637⟩,⟨Z2581,Z6083,Z2581,Z2581⟩,⟨Z3527,Z6896,Z3527,Z3527⟩⟩,⟨⟨Z705,(R (R Z5068 u20 20) u84 84),Z705,Z705⟩,⟨(R u44 Z1826 44),(R (R Z5490 u91 91) u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u62 Z2777 62),(R Z6322 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3763,Z7222,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4137 u20 20) u84 84),Z7707,(R u1 Z36 1)⟩,⟨Z1082,(R (R Z5173 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u56 Z2047 56),Z5700,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3106,(R Z6542 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z304 7),Z4469,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1364 u28 28),Z5297,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),Z5958,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,Z6761,Z3355,Z3355⟩⟩,⟨⟨Z520,(R (R (R Z4905 u20 20) u84 84) u90 90),Z520,Z520⟩,⟨(R u65 Z1695 65),(R Z5411 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R Z6132 u28 28),Z2623,Z2623⟩,⟨Z3575,Z6979,Z3575,Z3575⟩⟩,⟨⟨Z777,(R (R (R Z5087 u20 20) u84 84) u90 90),Z777,Z777⟩,⟨Z1850,Z5515,Z1850,Z1850⟩,⟨(R (R (R Z2875 u103 103) u117 117) u120 120),Z6378,(R (R (R Z2875 u103 103) u117 117) u120 120),(R (R (R Z2875 u103 103) u117 117) u120 120)⟩,⟨Z3805,Z7276,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4186 u20 20) u84 84),(R Z7754 u28 28),(R u65 Z68 65)⟩,⟨(R Z1127 u94 94),(R Z5196 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),Z5741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),Z6602,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4587 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u77 Z1485 77),(R Z5327 u90 90),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R Z2451 u103 103),Z5996,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3415,(R Z6829 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u44 Z564 44),(R Z4950 u90 90),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1736,(R Z5435 u91 91),Z1736,Z1736⟩,⟨Z2658,(R Z6174 u80 80),Z2658,Z2658⟩,⟨Z3633,(R Z7043 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z5601,Z1885,Z1885⟩,⟨(R u57 Z2942 57),Z6416,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3859,(R (R Z7451 u28 28) u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4282 u90 90),(R Z7811 u55 55),(R Z164 u20 20)⟩,⟨(R u71 Z1172 71),(R Z5221 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 (R u43 Z2244 43) 44),(R (R Z5775 u106 106) u117 117),(R u44 (R u43 Z2244 43) 44),(R u44 (R u43 Z2244 43) 44)⟩,⟨Z3244,Z6653,Z3244,Z3244⟩⟩,⟨⟨(R Z386 u80 80),Z4745,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1583,(R Z5357 u90 90),Z1583,Z1583⟩,⟨(R (R Z2506 u80 80) u108 108),Z6029,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3472,(R Z6868 u55 55),Z3472,Z3472⟩⟩,⟨⟨(R u77 Z641 77),(R Z5019 u106 106),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u43 Z1779 43),(R Z5462 u91 91),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2700,Z6212,Z2700,Z2700⟩,⟨Z3692,Z7140,Z3692,Z3692⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5126 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1950 u46 46),Z5633,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2958 121),Z6466,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3883,Z7559,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4095,Z7654,(R u65 Z19 65)⟩,⟨Z1051,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R (R Z5668 u106 106) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),Z6514,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z285,(R Z4407 u117 117),Z285,Z285⟩,⟨(R u57 Z1244 57),(R Z5270 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z5848 u117 117),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3319,Z6724,Z3319,Z3319⟩⟩,⟨⟨Z464,(R Z4793 u90 90),Z464,Z464⟩,⟨(R Z1654 u94 94),(R (R Z5393 u90 90) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2589,Z6103,Z2589,Z2589⟩,⟨Z3545,Z6905,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,(R (R Z5495 u91 91) u117 117),Z1830,Z1830⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6332 u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3780,(R Z7249 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4146 u20 20) u84 84),(R Z7726 u55 55),(R u1 Z40 1)⟩,⟨Z1103,(R (R Z5178 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2071,(R Z5710 u106 106),Z2071,Z2071⟩,⟨(R Z3121 u108 108),(R (R Z6566 u28 28) u55 55),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4498 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5309 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2404,(R Z5970 u80 80),Z2404,Z2404⟩,⟨Z3373,(R Z6788 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4909 u20 20) u84 84),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u65 Z1703 65),(R Z5418 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,Z6144,Z2640,Z2640⟩,⟨Z3595,(R Z6996 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z782,(R (R (R Z5091 u20 20) u84 84) u91 91),Z782,Z782⟩,⟨Z1857,(R Z5550 u106 106),Z1857,Z1857⟩,⟨(R u56 Z2897 56),Z6390,(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3823,(R Z7403 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,Z4199,(R (R Z7767 u28 28) u55 55),Z88⟩,⟨(R u7 Z1135 7),(R Z5201 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2151 44),(R Z5749 u117 117),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3201 126),Z6622,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4635 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,(R Z5341 u90 90),Z1553,Z1553⟩,⟨(R u44 Z2459 44),Z6002,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3425,(R Z6841 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z586,(R Z4964 u91 91),Z586,Z586⟩,⟨Z1751,(R (R Z5439 u91 91) u117 117),Z1751,Z1751⟩,⟨Z2665,Z6184,Z2665,Z2665⟩,⟨Z3642,(R Z7075 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5609 u106 106),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2946 57),Z6426,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3866,(R Z7481 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z185,(R Z4306 u90 90),(R Z7832 u55 55),Z185⟩,⟨Z1182,(R Z5237 u106 106),Z1182,Z1182⟩,⟨(R u44 (R u43 Z2248 43) 44),(R (R Z5784 u106 106) u117 117),(R u44 (R u43 Z2248 43) 44),(R u44 (R u43 Z2248 43) 44)⟩,⟨Z3256,Z6666,Z3256,Z3256⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1595,(R Z5365 u90 90),Z1595,Z1595⟩,⟨(R u57 Z2515 57),(R Z6044 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3491,(R Z6883 u55 55),Z3491,Z3491⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z5052 u117 117),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5467 u91 91) u106 106),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6228,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3713,Z7153,Z3713,Z3713⟩⟩,⟨⟨Z917,(R (R Z5131 u20 20) u84 84),Z917,Z917⟩,⟨Z1957,Z5638,Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z6484,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7588 u28 28),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4010 u106 106),(R Z7594 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5137 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1965,(R Z5648 u117 117),Z1965,Z1965⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6494 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4322 u91 91),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1203 u20 20),Z5246,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2253 44),(R Z5824 u117 117),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3261,(R Z6688 u55 55),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4760 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1604 u91 91),(R Z5372 u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2541 121),Z6068,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,Z6889,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R (R Z5060 u20 20) u84 84),(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨Z1818,(R Z5481 u91 91),Z1818,Z1818⟩,⟨Z2738,(R Z6300 u80 80),Z2738,Z2738⟩,⟨Z3737,(R (R Z7192 u28 28) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4122 u20 20) u84 84),(R Z7690 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5165 u20 20) u84 84),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2030,(R Z5683 u117 117),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6526,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z291,Z4437,Z291,Z291⟩,⟨(R (R Z1282 u90 90) u91 91),Z5285,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u77 Z2336 77),(R Z5871 u117 117),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3326,Z6741,Z3326,Z3326⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4848,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u1 Z1663 1),(R Z5401 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6118,Z2602,Z2602⟩,⟨Z3563,(R Z6944 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u44 Z1835 44),(R (R Z5504 u91 91) u117 117),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u126 Z2815 126),Z6358,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3789,Z7262,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4166 u20 20) u84 84),(R Z7742 u28 28),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z5185 u20 20) u84 84),Z1114,Z1114⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5728 u117 117),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6580,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4551,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1447,(R (R Z5316 u90 90) u91 91),Z1447,Z1447⟩,⟨(R u43 Z2418 43),Z5984,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3382,Z6799,Z3382,Z3382⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4916 u20 20) u84 84),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1718,(R Z5425 u91 91),Z1718,Z1718⟩,⟨Z2647,Z6151,Z2647,Z2647⟩,⟨Z3615,Z7017,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1867,Z5586,Z1867,Z1867⟩,⟨(R (R u56 Z2904 56) u64 64),Z6402,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z3830,(R Z7426 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4245,Z7789,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5208 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 (R u43 Z2196 43) 44),(R (R Z5764 u106 106) u117 117),(R u44 (R u43 Z2196 43) 44),(R u44 (R u43 Z2196 43) 44)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6634,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4666,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1563,(R (R Z5348 u90 90) u117 117),Z1563,Z1563⟩,⟨Z2482,Z6011,Z2482,Z2482⟩,⟨Z3454,Z6856,Z3454,Z3454⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4979,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1761,(R (R Z5450 u91 91) u117 117),Z1761,Z1761⟩,⟨(R u56 Z2672 56),(R Z6194 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3663,Z7102,Z3663,Z3663⟩⟩,⟨⟨Z882,(R (R (R Z5117 u20 20) u84 84) u106 106),Z882,Z882⟩,⟨Z1928,(R Z5615 u106 106),Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z6442,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3876,(R Z7512 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4051 u20 20) u84 84),Z7605,(R u1 Z12 1)⟩,⟨(R Z969 u91 91),(R (R Z5142 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1971,Z5658,Z1971,Z1971⟩,⟨Z3018,Z6502,Z3018,Z3018⟩⟩,⟨⟨Z247,(R Z4339 u91 91),Z247,Z247⟩,⟨(R (R Z1230 u84 84) u120 120),Z5256,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2257 44),(R Z5833 u117 117),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u126 Z3294 126),(R Z6710 u55 55),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z446,(R (R (R Z4764 u20 20) u84 84) u117 117),Z446,Z446⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5377 u90 90) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6078,Z2560,Z2560⟩,⟨Z3519,Z6893,Z3519,Z3519⟩⟩,⟨⟨(R u77 Z687 77),(R (R Z5065 u20 20) u84 84),(R u77 Z687 77),(R u77 Z687 77)⟩,⟨Z1822,(R Z5487 u91 91),Z1822,Z1822⟩,⟨Z2744,(R (R Z6310 u28 28) u80 80),Z2744,Z2744⟩,⟨Z3750,Z7210,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4130 u20 20) u84 84) u91 91),Z7699,(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5170 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u56 Z2042 56),Z5692,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6533 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z295 u69 69),Z4447,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5290,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),(R Z5915 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3351,Z6756,Z3351,Z3351⟩⟩,⟨⟨(R u43 Z503 43),(R Z4866 u106 106),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u65 Z1689 65),(R Z5406 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6126,Z2611,Z2611⟩,⟨Z3569,Z6966,Z3569,Z3569⟩⟩,⟨⟨Z770,(R (R (R Z5083 u20 20) u84 84) u90 90),Z770,Z770⟩,⟨Z1845,(R Z5511 u106 106),Z1845,Z1845⟩,⟨Z2869,Z6370,Z2869,Z2869⟩,⟨Z3800,Z7272,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4181 u20 20) u84 84),(R Z7751 u28 28),(R u65 Z65 65)⟩,⟨(R Z1123 u94 94),(R (R Z5192 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5737,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6594,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4563 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1471 u13 13) u30 30),(R (R (R Z5323 u90 90) u91 91) u117 117),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨Z2437,(R Z5990 u28 28),Z2437,Z2437⟩,⟨Z3388,Z6818,Z3388,Z3388⟩⟩,⟨⟨Z557,Z4935,Z557,Z557⟩,⟨Z1729,(R Z5431 u91 91),Z1729,Z1729⟩,⟨Z2655,Z6164,Z2655,Z2655⟩,⟨Z3619,(R Z7026 u55 55),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5102 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5594 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z6410 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3839,(R (R Z7445 u28 28) u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z141,(R Z4271 u90 90),Z7801,Z141⟩,⟨(R u71 Z1167 71),(R Z5215 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2207 43),(R (R Z5770 u106 106) u117 117),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R (R Z3233 u55 55) u64 64),Z6646,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4691,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1579,(R (R Z5353 u90 90) u106 106),Z1579,Z1579⟩,⟨(R (R Z2503 u80 80) u108 108),Z6022,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3469,Z6864,Z3469,Z3469⟩⟩,⟨⟨(R u77 Z632 77),(R Z5014 u106 106),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1765,(R Z5457 u91 91),Z1765,Z1765⟩,⟨(R Z2690 u20 20),Z6202,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3689,(R Z7130 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z909,(R (R Z5122 u20 20) u84 84),Z909,Z909⟩,⟨(R Z1945 u46 46),(R Z5628 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2955 121),Z6452,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3880,Z7539,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4079,Z7625,(R u1 Z16 1)⟩,⟨Z1038,(R (R Z5147 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1975,(R Z5665 u106 106),Z1975,Z1975⟩,⟨(R u57 Z3022 57),Z6510,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z269,Z4371,Z269,Z269⟩,⟨Z1235,(R Z5264 u117 117),Z1235,Z1235⟩,⟨(R Z2316 u46 46),Z5841,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3315 u120 120),Z6719,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z457,Z4779,Z457,Z457⟩,⟨Z1639,(R Z5390 u90 90),Z1639,Z1639⟩,⟨Z2582,Z6094,Z2582,Z2582⟩,⟨Z3528,Z6898,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u44 Z1827 44),(R Z5492 u91 91),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u62 Z2780 62),(R Z6324 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3775,Z7241,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4138 u20 20) u84 84),Z7710,(R u1 Z37 1)⟩,⟨Z1088,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1088,Z1088⟩,⟨Z2052,Z5701,Z2052,Z2052⟩,⟨Z3115,(R Z6546 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z305 7),(R Z4473 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1365 u28 28),(R Z5299 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2394 126),Z5960,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3357,(R (R Z6783 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1698 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z6136,Z2629,Z2629⟩,⟨Z3589,Z6985,Z3589,Z3589⟩⟩,⟨⟨Z779,(R (R (R Z5088 u20 20) u84 84) u91 91),Z779,Z779⟩,⟨Z1851,Z5516,Z1851,Z1851⟩,⟨(R (R Z2876 u103 103) u120 120),Z6380,(R (R Z2876 u103 103) u120 120),(R (R Z2876 u103 103) u120 120)⟩,⟨Z3806,Z7281,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4187 u20 20) u84 84),(R Z7761 u28 28),(R u65 Z69 65)⟩,⟨(R Z1128 u94 94),(R Z5197 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5743 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3197 126),Z6608,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4622,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u77 Z1487 77),(R Z5338 u90 90),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2452 u103 103) u107 107),Z5998,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3417,Z6831,Z3417,Z3417⟩⟩,⟨⟨Z574,(R Z4952 u91 91),Z574,Z574⟩,⟨Z1741,(R Z5436 u91 91),Z1741,Z1741⟩,⟨Z2660,(R Z6176 u80 80),Z2660,Z2660⟩,⟨Z3635,Z7046,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5107 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5604 u117 117),Z1893,Z1893⟩,⟨(R u57 Z2943 57),Z6418,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3861,(R (R (R Z7452 u28 28) u55 55) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4283 u90 90),Z7824,(R Z165 u20 20)⟩,⟨(R u71 Z1174 71),Z5222,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 (R u43 Z2245 43) 44),(R Z5777 u106 106),(R u44 (R u43 Z2245 43) 44),(R u44 (R u43 Z2245 43) 44)⟩,⟨Z3245,Z6654,Z3245,Z3245⟩⟩,⟨⟨Z387,Z4749,Z387,Z387⟩,⟨Z1588,(R (R Z5359 u90 90) u117 117),Z1588,Z1588⟩,⟨Z2507,Z6030,Z2507,Z2507⟩,⟨Z3475,Z6872,Z3475,Z3475⟩⟩,⟨⟨(R u77 Z644 77),(R Z5032 u117 117),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u43 Z1782 43),(R Z5463 u91 91),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2706,Z6222,Z2706,Z2706⟩,⟨Z3696,Z7143,Z3696,Z3696⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5127 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1951,(R Z5634 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2959 121),Z6468,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3884,(R Z7568 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4107 u117 117),Z7657,(R u65 Z21 65)⟩,⟨Z1054,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R Z5670 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6515,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z286,Z4413,Z286,Z286⟩,⟨(R u57 Z1245 57),(R Z5272 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u77 Z2325 77),(R Z5849 u117 117),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3321,Z6731,Z3321,Z3321⟩⟩,⟨⟨Z477,(R (R Z4795 u90 90) u117 117),Z477,Z477⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5395 u90 90),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2590,Z6104,Z2590,Z2590⟩,⟨Z3546,Z6910,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R Z5497 u91 91),Z1831,Z1831⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6340 u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3782,(R Z7250 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7734 u28 28),(R u1 Z41 1)⟩,⟨Z1105,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1105,Z1105⟩,⟨Z2074,(R Z5712 u106 106),Z2074,Z2074⟩,⟨(R Z3123 u108 108),(R (R Z6568 u28 28) u55 55),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z315 7),Z4506,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5312,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u43 Z2407 43),(R Z5972 u80 80),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3375,(R Z6791 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u65 Z1704 65),(R Z5420 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,Z6146,Z2642,Z2642⟩,⟨Z3596,(R (R Z7000 u28 28) u55 55),Z3596,Z3596⟩⟩,⟨⟨Z783,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z783,Z783⟩,⟨Z1860,Z5565,Z1860,Z1860⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z6392,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩,⟨Z3826,(R Z7406 u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4203,(R (R Z7768 u28 28) u55 55),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5202 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u46 46),Z5752,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3202 126),Z6624,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4647,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1554,(R (R Z5342 u90 90) u106 106),Z1554,Z1554⟩,⟨(R u44 Z2461 44),Z6004,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3427,(R Z6843 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z593 u80 80),(R Z4965 u91 91),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1754,(R Z5441 u91 91),Z1754,Z1754⟩,⟨Z2666,Z6186,Z2666,Z2666⟩,⟨Z3645,(R Z7077 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z859,(R (R Z5113 u20 20) u84 84),Z859,Z859⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5610 u106 106),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2947 57),Z6428,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3868,(R (R Z7482 u55 55) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4310 u90 90),(R Z7847 u55 55),(R Z188 u84 84)⟩,⟨Z1184,Z5239,Z1184,Z1184⟩,⟨(R u44 (R u43 Z2249 43) 44),(R (R Z5785 u106 106) u117 117),(R u44 (R u43 Z2249 43) 44),(R u44 (R u43 Z2249 43) 44)⟩,⟨Z3257,(R Z6670 u55 55),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4755 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1600 u91 91),(R Z5366 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2518 57),Z6046,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3495,Z6884,Z3495,Z3495⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5056,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R Z1814 u103 103),(R (R Z5468 u91 91) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2716 u84 84),(R Z6232 u55 55),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3716,Z7158,Z3716,Z3716⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5132 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1960,(R Z5639 u117 117),Z1960,Z1960⟩,⟨(R u121 Z2963 121),Z6486,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3923,(R Z7589 u28 28),Z3923,Z3923⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4022,(R Z7595 u28 28),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5138 u20 20) u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,(R Z5649 u117 117),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6495 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4327 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,Z5247,Z1210,Z1210⟩,⟨(R u44 Z2254 44),Z5827,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3263,Z6702,Z3263,Z3263⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4761 u20 20) u84 84),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1605 u91 91),(R (R Z5374 u90 90) u106 106),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2542 121),Z6070,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,Z6890,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R (R Z5061 u20 20) u84 84),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨Z1819,(R Z5483 u91 91),Z1819,Z1819⟩,⟨(R Z2740 u55 55),(R Z6304 u80 80),(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3738,(R Z7195 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4123 u20 20) u84 84),(R Z7694 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5166 u20 20) u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u56 Z2033 56),Z5685,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z3055 121),(R Z6529 u55 55),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z292,Z4439,Z292,Z292⟩,⟨(R (R Z1310 u28 28) u30 30),Z5286,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u77 Z2339 77),Z5874,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3333,Z6743,Z3333,Z3333⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4861 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1666 1),(R Z5402 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2607,Z6120,Z2607,Z2607⟩,⟨Z3564,(R (R Z6945 u55 55) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1836 44),(R (R Z5505 u91 91) u117 117),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u126 Z2816 126),Z6359,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3793,Z7263,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4170 u20 20) u84 84),(R Z7743 u28 28),(R u65 Z62 65)⟩,⟨Z1115,(R (R Z5186 u20 20) u84 84),Z1115,Z1115⟩,⟨(R (R Z2081 u103 103) u120 120),Z5731,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6584,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4559 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1458,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1458,Z1458⟩,⟨Z2425,Z5986,Z2425,Z2425⟩,⟨Z3384,(R Z6808 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z551,(R (R (R Z4917 u20 20) u84 84) u117 117),Z551,Z551⟩,⟨Z1723,(R Z5426 u91 91),Z1723,Z1723⟩,⟨Z2649,Z6152,Z2649,Z2649⟩,⟨Z3616,Z7019,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1868 u108 108),Z5587,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2933 57),Z6404,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3833,(R Z7432 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4251,(R Z7796 u55 55),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5210 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 (R u43 Z2197 43) 44),(R Z5766 u106 106),(R u44 (R u43 Z2197 43) 44),(R u44 (R u43 Z2197 43) 44)⟩,⟨Z3211,Z6636,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z361 71),Z4670,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1566,(R Z5350 u90 90),Z1566,Z1566⟩,⟨Z2488,Z6012,Z2488,Z2488⟩,⟨Z3455,Z6857,Z3455,Z3455⟩⟩,⟨⟨(R u77 Z628 77),Z4989,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R Z1762 u106 106),(R Z5453 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2677 56),(R Z6196 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3671,Z7113,Z3671,Z3671⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5119 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1931,(R Z5616 u106 106),Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R Z6446 u55 55),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3877,Z7515,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4059 u90 90),Z7607,(R u1 Z13 1)⟩,⟨Z1023,(R (R Z5143 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1972,Z5661,Z1972,Z1972⟩,⟨(R u57 Z3019 57),Z6503,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z265,(R Z4342 u91 91),Z265,Z265⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5258 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2268 44),(R Z5834 u117 117),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R u126 Z3302 126),(R Z6712 u55 55),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z452,(R (R Z4766 u20 20) u84 84),Z452,Z452⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z6080,Z2570,Z2570⟩,⟨Z3521,Z6894,Z3521,Z3521⟩⟩,⟨⟨Z696,(R (R Z5066 u20 20) u84 84),Z696,Z696⟩,⟨(R u44 Z1823 44),(R Z5488 u91 91),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2772,(R (R Z6312 u28 28) u80 80),Z2772,Z2772⟩,⟨Z3756,(R Z7217 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4131 u20 20) u84 84) u91 91),Z7703,(R (R u65 Z34 65) u69 69)⟩,⟨Z1079,(R (R Z5171 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u56 Z2044 56),Z5693,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3102,(R Z6536 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R Z296 u69 69),(R Z4455 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1358,Z5291,Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z5954,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,Z6757,Z3352,Z3352⟩⟩,⟨⟨(R u43 Z509 43),(R Z4867 u106 106),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u65 Z1692 65),(R Z5407 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2612,Z6128,Z2612,Z2612⟩,⟨Z3570,Z6975,Z3570,Z3570⟩⟩,⟨⟨Z771,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z771,Z771⟩,⟨Z1847,Z5513,Z1847,Z1847⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),Z6374,(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,⟨Z3801,Z7273,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4182 u20 20) u84 84),(R Z7752 u28 28),(R u65 Z66 65)⟩,⟨(R Z1124 u94 94),(R (R Z5193 u90 90) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2100 57),Z5738,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3181 62),(R Z6598 u55 55),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4567 u106 106),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R (R Z1472 u13 13) u30 30),(R (R Z5325 u90 90) u91 91),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z5992 u28 28),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3390,Z6821,Z3390,Z3390⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4942 u90 90) u106 106),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1734,(R Z5432 u91 91),Z1734,Z1734⟩,⟨Z2656,(R Z6166 u55 55),Z2656,Z2656⟩,⟨Z3620,(R Z7035 u55 55),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5103 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1874,(R Z5598 u106 106),Z1874,Z1874⟩,⟨(R u57 Z2940 57),(R Z6412 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3854,(R (R Z7446 u28 28) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4274 u90 90) u106 106),(R Z7802 u55 55),(R Z162 u20 20)⟩,⟨(R u71 Z1169 71),(R (R Z5218 u91 91) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2215 43),(R Z5772 u106 106),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R Z3234 u64 64),(R Z6650 u55 55),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4719 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1581,(R Z5355 u90 90),Z1581,Z1581⟩,⟨(R Z2504 u80 80),(R Z6026 u55 55),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3470,Z6866,Z3470,Z3470⟩⟩,⟨⟨(R u77 Z635 77),(R Z5015 u106 106),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1771,(R Z5458 u91 91),Z1771,Z1771⟩,⟨Z2694,Z6206,Z2694,Z2694⟩,⟨Z3690,(R Z7135 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1948 u46 46),Z5630,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2956 121),Z6458,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3881,Z7544,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4083 u106 106),(R Z7626 u55 55),(R u1 Z17 1)⟩,⟨Z1044,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1044,Z1044⟩,⟨Z1976,(R Z5666 u106 106),Z1976,Z1976⟩,⟨(R u57 Z3029 57),Z6512,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z270,Z4379,Z270,Z270⟩,⟨(R u57 Z1239 57),Z5266,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2318 u13 13) u46 46),(R Z5843 u117 117),(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3317,Z6720,Z3317,Z3317⟩⟩,⟨⟨Z459,Z4782,Z459,Z459⟩,⟨Z1650,(R Z5391 u90 90),Z1650,Z1650⟩,⟨Z2585,(R Z6098 u55 55),Z2585,Z2585⟩,⟨Z3531,Z6899,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5071 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1828,(R Z5493 u91 91),Z1828,Z1828⟩,⟨(R u62 Z2781 62),(R Z6326 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3776,(R Z7247 u55 55),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4139 u20 20) u84 84),Z7713,(R u1 Z38 1)⟩,⟨(R Z1100 u30 30),(R (R Z5176 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2067,(R Z5704 u117 117),Z2067,Z2067⟩,⟨(R Z3118 u108 108),(R Z6548 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4474 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1439,(R Z5303 u117 117),Z1439,Z1439⟩,⟨Z2401,Z5962,Z2401,Z2401⟩,⟨Z3359,(R Z6785 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4907 u20 20) u84 84),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1700 65),(R (R Z5414 u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u55 55),Z6138,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3591,(R Z6993 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z780,(R (R (R Z5089 u20 20) u84 84) u91 91),Z780,Z780⟩,⟨Z1854,Z5519,Z1854,Z1854⟩,⟨(R (R Z2877 u103 103) u117 117),Z6382,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3808,Z7285,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4190 u90 90),(R (R Z7762 u28 28) u55 55),(R u65 Z70 65)⟩,⟨Z1129,(R (R Z5198 u90 90) u106 106),Z1129,Z1129⟩,⟨(R u44 Z2138 44),Z5746,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u126 Z3198 126),Z6610,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4623,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u77 Z1490 77),(R Z5339 u90 90),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R (R Z2453 u103 103) u107 107),Z6000,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3420,Z6832,Z3420,Z3420⟩⟩,⟨⟨Z575,(R Z4953 u91 91),Z575,Z575⟩,⟨Z1744,(R Z5437 u91 91),Z1744,Z1744⟩,⟨Z2661,Z6178,Z2661,Z2661⟩,⟨Z3637,Z7048,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5108 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z5606,Z1902,Z1902⟩,⟨(R u57 Z2944 57),Z6422,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3862,(R Z7461 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4286 u90 90),Z7825,(R Z166 u20 20)⟩,⟨(R u71 Z1175 71),(R Z5231 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 (R u43 Z2246 43) 44),(R (R Z5779 u106 106) u117 117),(R u44 (R u43 Z2246 43) 44),(R u44 (R u43 Z2246 43) 44)⟩,⟨Z3246,Z6656,Z3246,Z3246⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4751 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1589,(R Z5362 u90 90),Z1589,Z1589⟩,⟨(R u57 Z2509 57),Z6031,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3488,Z6876,Z3488,Z3488⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5040,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1788,(R (R Z5465 u91 91) u106 106),Z1788,Z1788⟩,⟨(R Z2713 u120 120),Z6224,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3708,Z7145,Z3708,Z3708⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5128 u20 20) u84 84) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1952,Z5636,Z1952,Z1952⟩,⟨(R u121 Z2960 121),Z6472,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3885,(R Z7578 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4113,Z7660,(R u65 Z22 65)⟩,⟨Z1060,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1060,Z1060⟩,⟨(R u7 Z1990 7),(R Z5671 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z6516,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z287,Z4419,Z287,Z287⟩,⟨(R u57 Z1248 57),(R (R Z5273 u106 106) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u77 Z2330 77),Z5855,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3322,(R Z6733 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z487 u90 90),(R Z4797 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5396 u90 90),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2596,(R Z6110 u80 80),Z2596,Z2596⟩,⟨Z3547,Z6911,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1832 44),(R Z5498 u91 91),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 Z2789 62),(R Z6342 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3783,(R Z7254 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7738 u28 28),(R u1 Z42 1)⟩,⟨Z1108,(R (R Z5181 u20 20) u84 84),Z1108,Z1108⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5713 u106 106) u117 117),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3124,Z6570,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z316 7),Z4523,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5313 u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2409,Z5974,Z2409,Z2409⟩,⟨Z3376,Z6794,Z3376,Z3376⟩⟩,⟨⟨Z546,(R (R Z4913 u20 20) u84 84),Z546,Z546⟩,⟨Z1706,(R (R Z5421 u91 91) u106 106),Z1706,Z1706⟩,⟨Z2644,Z6148,Z2644,Z2644⟩,⟨Z3610,Z7003,Z3610,Z3610⟩⟩,⟨⟨Z784,(R (R (R Z5094 u20 20) u84 84) u91 91),Z784,Z784⟩,⟨Z1863,Z5571,Z1863,Z1863⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z6394,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,⟨Z3827,(R Z7409 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4206,Z7769,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 (R u43 Z2190 43) 44),(R Z5761 u106 106),(R u44 (R u43 Z2190 43) 44),(R u44 (R u43 Z2190 43) 44)⟩,⟨(R u126 Z3204 126),(R Z6626 u55 55),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4654,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1557,(R Z5344 u90 90),Z1557,Z1557⟩,⟨Z2463,Z6006,Z2463,Z2463⟩,⟨Z3428,(R (R Z6847 u28 28) u55 55),Z3428,Z3428⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4966,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1757,(R Z5443 u91 91),Z1757,Z1757⟩,⟨(R u56 Z2667 56),Z6188,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3649,(R Z7085 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z864,(R (R Z5114 u20 20) u84 84),Z864,Z864⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5611 u106 106),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2948 57),Z6430,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3873,(R Z7491 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z189,(R Z4311 u90 90),Z189,Z189⟩,⟨(R u56 Z1191 56),Z5242,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 (R u43 Z2250 43) 44),(R Z5788 u106 106),(R u44 (R u43 Z2250 43) 44),(R u44 (R u43 Z2250 43) 44)⟩,⟨Z3258,(R Z6672 u55 55),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4756 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1601 u91 91),(R Z5367 u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u57 Z2521 57),Z6052,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3498,(R Z6886 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R Z1815 u107 107),(R (R (R Z5469 u91 91) u106 106) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6294 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3729,Z7164,Z3729,Z3729⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5133 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1961,Z5641,Z1961,Z1961⟩,⟨(R u121 Z2964 121),(R Z6490 u55 55),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3974,(R Z7590 u28 28),Z3974,Z3974⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32286 ok32286)
