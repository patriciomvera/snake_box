import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29729 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837764092583575563) (lf 828753601236353050) (lf 155653)) (node (lf 126456052375686) (lf 136354475212896) (lf 126456052375686) (lf 126456052375686)) (node (lf 1062962225558880396) (lf 9371972933313251541088) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114783975) (lf 630578716770140168) (lf 17114783975) (lf 17114783975))) (node (node (lf 109960827576452) (lf 123154631229524) (lf 8191210149419573297200) (lf 109960827576452)) (node (lf 34638307581975) (lf 1116994970222805044) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087579) (lf 134700106776596) (lf 6376087579) (lf 6376087579)) (node (lf 3318163) (lf 7305649318299359805448) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 819740900128636956) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117023) (lf 8634112154473037873206) (lf 140200686117023) (lf 140200686117023)) (node (lf 9003074085041039229092) (lf 134703462531104) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 8781316788803793485836) (lf 3473723) (lf 3473723))) (node (node (lf 103914386186381) (lf 123157516910646) (lf 103914386186381) (lf 103914386186381)) (node (lf 98530627489893313900199942) (lf 9371981927318366765128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 134705744511018) (lf 15906676909) (lf 15906676909)) (node (lf 3375481) (lf 828753600833699860) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1138823) (lf 5637570571) (lf 972881979022753824) (lf 1138823)) (node (lf 1351106279510409228) (lf 1144008871808237612) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5839167571) (lf 1103473177297993736) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360888) (lf 666607514460258312) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81000834017446539126980612) (lf 123154631229530) (lf 999907981276201030) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 128649974677556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 630813) (lf 1103509461987557396) (lf 630813) (lf 630813)) (node (lf 3211535) (lf 891787497708011528) (lf 3211535) (lf 3211535))) (node (node (lf 3691241495) (lf 1026906483659014172) (lf 3691241495) (lf 3691241495)) (node (lf 106115691389105) (lf 1144016568389894202) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 138001058660388) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227975) (lf 828752500785184780) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 12885590080) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 123151745466452) (lf 48933166948361) (lf 48933166948361)) (node (lf 139654017663206) (lf 1130534360165761072) (lf 139654017663206) (lf 139654017663206)) (node (lf 136348770959367) (lf 7969876226739257507860) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1409392645) (lf 1116992772475125814) (lf 7969876235535350530084) (lf 1409392645)) (node (lf 3154468903) (lf 864785692092792876) (lf 3154468903) (lf 3154468903)) (node (lf 65426915254343) (lf 1130522262853320712) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153058959936815292) (lf 7010438362724686807048) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 81605370723245044590002182) (lf 1144039658134208523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414164371814629418) (lf 8633913996089433210934) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17047478430) (lf 1103489670912180246) (lf 17047478430) (lf 17047478430)) (node (lf 3227941) (lf 999900281473581064) (lf 3227941) (lf 3227941))) (node (node (lf 5972959253) (lf 105564659515436) (lf 5972959253) (lf 5972959253)) (node (lf 13356277955) (lf 1144019866924777536) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 1130500274633703462) (lf 8121032807) (lf 8121032807)) (node (lf 3490135) (lf 6051207677487115059220) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 13690896460) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 1053967664244621396) (lf 119310502109321) (lf 119310502109321)) (node (lf 1666396739890462770) (lf 1130525565012131902) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1053928081825431563) (lf 891795194289324054) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 73735) (lf 109956800512011) (lf 1044931877552914474) (lf 73735)) (node (lf 12886352016) (lf 94564040491052) (lf 12886352016) (lf 12886352016)) (node (lf 8120901719) (lf 137998104870924) (lf 8120901719) (lf 8120901719)) (node (lf 9445881521099197104318) (lf 738665108095631368) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1187981) (lf 125354795368476) (lf 1187981) (lf 1187981)) (node (lf 12684992669) (lf 1035927976699134006) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 1130511268944838682) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 8781650052977196253192) (lf 3211569) (lf 3211569))) (node (node (lf 6862900449933387776138) (lf 688180) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926681079912863791333380) (lf 1053952271081701448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 1130534359494672422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 747678904554356756) (lf 3391851) (lf 3391851))) (node (node (lf 125905692565637) (lf 737366) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206375243971) (lf 1035953265466703958) (lf 129206375243971) (lf 129206375243971)) (node (lf 2040053) (lf 1103500669518282826) (lf 2040053) (lf 2040053)) (node (lf 688139) (lf 891813891356016662) (lf 688139) (lf 688139))))) (node (node (node (node (lf 548871) (lf 94564040146951) (lf 101166210138144) (lf 548871)) (node (lf 58827831861283) (lf 136354743648356) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 9372063010803357253738) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 6493884492663606050824) (lf 2039929) (lf 2039929))) (node (node (lf 352267) (lf 136347495596043) (lf 8560181059691454447664) (lf 352267)) (node (lf 105015777091763) (lf 109956800512052) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905995) (lf 1103473178103300116) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 828753600028393480) (lf 3547567) (lf 3547567))) (node (node (lf 5704491029) (lf 837755298235498524) (lf 5704491029) (lf 5704491029)) (node (lf 140200551833759) (lf 7527136375461634375738) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 134704670638112) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 6493929530858903093260) (lf 3277119) (lf 3277119))) (node (node (lf 103364630364300) (lf 139650191573046) (lf 103364630364300) (lf 103364630364300)) (node (lf 127007083520195) (lf 1026932871938080844) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960551) (lf 134702523875376) (lf 7449960551) (lf 7449960551)) (node (lf 3473785) (lf 828759098391920660) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1204363) (lf 125351036878859) (lf 1044943972181000224) (lf 1204363)) (node (lf 103915460010125) (lf 819749696221659180) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151123) (lf 1130500272620437512) (lf 5839151123) (lf 5839151123)) (node (lf 2089211) (lf 7231790284410349322248) (lf 2089211) (lf 2089211))) (node (node (lf 112711552868493) (lf 128652189450330) (lf 1044953873154637912) (lf 112711552868493)) (node (lf 9076653869361651826838) (lf 123151745466420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 134700240994326) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 1044909887320309768) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 1144000075715477532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197695665) (lf 1144016568389943354) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941351) (lf 1103490771363348516) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457353) (lf 101164465340428) (lf 3457353) (lf 3457353))) (node (node (lf 14966579355) (lf 125357211287616) (lf 14966579355) (lf 14966579355)) (node (lf 13490512069) (lf 139646433149012) (lf 13490512069) (lf 13490512069)) (node (lf 17047609574) (lf 138002266783818) (lf 17047609574) (lf 17047609574)) (node (lf 85771235524636) (lf 8560181044298291658772) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 4630814725) (lf 102263910203450) (lf 1071947978161602598) (lf 4630814725)) (node (lf 7449468967) (lf 900814489246040108) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 1130531058946473992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640382) (lf 7969669054559328321544) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302667) (lf 1117021359777448042) (lf 1302667) (lf 1302667)) (node (lf 105016045559963) (lf 8265006136212335362102) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288929) (lf 1103500666028621846) (lf 6510288929) (lf 6510288929)) (node (lf 3260711) (lf 7453340364479616499720) (lf 3260711) (lf 3260711))) (node (node (lf 1261056275651919880) (lf 11543429164) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 13624729795) (lf 1053947873035239488) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 1103489671985922086) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 828744804740546580) (lf 3277151) (lf 3277151))) (node (node (lf 12013838499) (lf 125358016593996) (lf 12013838499) (lf 12013838499)) (node (lf 15638012041) (lf 1117019159478976596) (lf 15638012041) (lf 15638012041)) (node (lf 2007219) (lf 1103490773510832196) (lf 2007219) (lf 2007219)) (node (lf 11543085067) (lf 738672805079711766) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1122439) (lf 109960223211592) (lf 127555697705002) (lf 1122439)) (node (lf 3959873587) (lf 1026915279752085548) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 1130511268005314572) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018081) (lf 855758700152094728) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 774704901304713244) (lf 1204243) (lf 1204243)) (node (lf 69823350956091) (lf 100061598629942) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772442787) (lf 1130534358689366042) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 6051198665889813790732) (lf 3391797) (lf 3391797))) (node (node (lf 837756402512576650) (lf 15301640244) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840344261) (lf 1008916274136924232) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630361895557480490) (lf 16845832234) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 855765297221861396) (lf 3285391) (lf 3285391))) (node (node (lf 125355399856260) (lf 15704342614) (lf 125355399856260) (lf 125355399856260)) (node (lf 128656485138570) (lf 1026943867054456922) (lf 128656485138570) (lf 128656485138570)) (node (lf 8121147495) (lf 1130534361910591562) (lf 8121147495) (lf 8121147495)) (node (lf 1138774) (lf 1044936278686892054) (lf 1138774) (lf 1138774))))) (node (node (node (node (lf 548883) (lf 1035922481624170540) (lf 972874282441244704) (lf 548883)) (node (lf 90068884532267569981440010) (lf 139653412798566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758963857) (lf 1130484879457419272) (lf 13758963857) (lf 13758963857)) (node (lf 206716307046488) (lf 7453115184498247565320) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1663115) (lf 125353386082390) (lf 891817192172601406) (lf 1663115)) (node (lf 105015777091735) (lf 112156226453556) (lf 105015777091735) (lf 105015777091735)) (node (lf 745557) (lf 134702523645972) (lf 745557) (lf 745557)) (node (lf 3293449) (lf 7453232278088559411208) (lf 3293449) (lf 3293449))) (node (node (lf 85771907383428) (lf 864776896402423836) (lf 85771907383428) (lf 85771907383428)) (node (lf 1144019871287656606) (lf 8633941019886220738618) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 61029808136231) (lf 138004682096672) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 7231817308207136849932) (lf 3440961) (lf 3440961))) (node (node (lf 2214846491) (lf 12482936890) (lf 2214846491) (lf 2214846491)) (node (lf 126457260597382) (lf 1144026463994544204) (lf 126457260597382) (lf 126457260597382)) (node (lf 8523735143) (lf 1103490772168654896) (lf 8523735143) (lf 8523735143)) (node (lf 3416479) (lf 882806691967041556) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 837769590141796363) (lf 1044925280483098660) (lf 1597587)) (node (lf 1062946280693858444) (lf 9150404810258172526636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933397) (lf 1130507969201946632) (lf 5704933397) (lf 5704933397)) (node (lf 2056429) (lf 8559955857719852957704) (lf 2056429) (lf 2056429))) (node (node (lf 6346382602072256233604) (lf 139646433181707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 136352328261814) (lf 128649974726708) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658228184424664121374) (lf 1103473178237517846) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408153) (lf 7305703361494888349704) (lf 3408153) (lf 3408153))) (node (node (lf 819742003734659206) (lf 1053928081825939484) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027620231151792) (lf 9371981919621785370682) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8781695141208057757862) (lf 1103500666968145956) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260747) (lf 828759097855049740) (lf 3260747) (lf 3260747))) (node (node (lf 999903581552459926) (lf 139650862661696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564270279) (lf 128649974726740) (lf 14564270279) (lf 14564270279)) (node (lf 202317522337840) (lf 134705745166440) (lf 202317522337840) (lf 202317522337840)) (node (lf 918820095219302428) (lf 828747003898052630) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 13221568645) (lf 1026922976333217803) (lf 891813892429758502) (lf 13221568645)) (node (lf 3288702993) (lf 94563772039212) (lf 3288702993) (lf 3288702993)) (node (lf 53332287348821) (lf 1130484879725854732) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304358887647) (lf 6125012661583527231496) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1140957193) (lf 100066027552796) (lf 1140957193) (lf 1140957193)) (node (lf 1126004373065261210) (lf 900819987072614454) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1859683) (lf 1130531059885998102) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 8191237149027105013768) (lf 3195179) (lf 3195179))) (node (node (lf 50031738724379) (lf 126455380754476) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 9371999937318829768768) (lf 15235375299) (lf 15235375299)) (node (lf 136904835915977) (lf 1103492970520854566) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375461) (lf 8191029990041315360788) (lf 3375461) (lf 3375461))) (node (node (lf 1351717) (lf 704596) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 125351037190230) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 1103512763743715396) (lf 2023603) (lf 2023603)) (node (lf 12214255627) (lf 828753600967917590) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 1122313) (lf 112156226453515) (lf 972886377069330474) (lf 1122313)) (node (lf 12550824099) (lf 1144008871808548908) (lf 12550824099) (lf 12550824099)) (node (lf 8120901705) (lf 1130514566540247052) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 972852292208558088) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 9150359765465805717532) (lf 10134659219) (lf 10134659219)) (node (lf 96114251527134608856825886) (lf 1026920777310224438) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1603338648727339044) (lf 16844668960) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522869) (lf 828743704692031500) (lf 3522869) (lf 3522869))) (node (node (lf 2214830107) (lf 17046683700) (lf 2214830107) (lf 2214830107)) (node (lf 918844288368394372) (lf 1008916274136957000) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1126030764565946594) (lf 134703462531114) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3457393) (lf 972858889278324756) (lf 3457393) (lf 3457393))) (node (node (lf 10846928735012479320070) (lf 15301640282) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167947789) (lf 1053967664244621402) (lf 5167947789) (lf 5167947789)) (node (lf 8523800663) (lf 1103509466953613406) (lf 8523800663) (lf 8523800663)) (node (lf 15301959780) (lf 8560172038198548529174) (lf 15301959780) (lf 15301959780))))) (node (node (node (node (lf 1138821) (lf 100059182432267) (lf 118759604551712) (lf 1138821)) (node (lf 24741897609229) (lf 94563637559340) (lf 24741897609229) (lf 24741897609229)) (node (lf 123158994157712) (lf 134699301470216) (lf 123158994157712) (lf 123158994157712)) (node (lf 141303956185305) (lf 5534689829625983565832) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 42333143932933) (lf 136348502523990) (lf 972885284000301124) (lf 42333143932933)) (node (lf 105015642841255) (lf 6040485940) (lf 105015642841255) (lf 105015642841255)) (node (lf 794701) (lf 1130512368053829652) (lf 794701) (lf 794701)) (node (lf 3260685) (lf 792708304429465608) (lf 3260685) (lf 3260685))) (node (node (lf 85771907383428) (lf 918820091930968092) (lf 85771907383428) (lf 85771907383428)) (node (lf 175926223028272) (lf 102260353433658) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643239) (lf 137999715483684) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195205) (lf 882782497342226444) (lf 3195205) (lf 3195205))) (node (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 1053954470105006156) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324303) (lf 1103500667773452336) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441023) (lf 999900282278887444) (lf 3441023) (lf 3441023)))) (node (node (node (lf 872488965) (lf 100061329932299) (lf 882806693040783396) (lf 872488965)) (node (lf 3288719403) (lf 837764094731173932) (lf 3288719403) (lf 3288719403)) (node (lf 5704818709) (lf 1130512367248523272) (lf 5704818709) (lf 5704818709)) (node (lf 2105533) (lf 6124994647185017716744) (lf 2105533) (lf 2105533))) (node (node (lf 7527046286980775231620) (lf 1053965467436007520) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16644571321) (lf 1117021358502264884) (lf 16644571321) (lf 16644571321)) (node (lf 17047486687) (lf 1130500273559961622) (lf 17047486687) (lf 17047486687)) (node (lf 3178785) (lf 882806691161735176) (lf 3178785) (lf 3178785))) (node (node (lf 2214780937) (lf 8634112140179386712092) (lf 2214780937) (lf 2214780937)) (node (lf 4765294659) (lf 918839883140268096) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 1103512761596231716) (lf 1908841) (lf 1908841)) (node (lf 3490133) (lf 891813890684928012) (lf 3490133) (lf 3490133))) (node (node (lf 4362346513) (lf 125357748158536) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147913) (lf 1053965465221333076) (lf 128106595147913) (lf 128106595147913)) (node (lf 974899) (lf 1130511271360757822) (lf 974899) (lf 974899)) (node (lf 85767946993675) (lf 792716001010778134) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 11074183301) (lf 1035933476740448320) (lf 7969876236634862157862) (lf 11074183301)) (node (lf 105564995944592) (lf 1035922479140995116) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769431) (lf 1103472078054785036) (lf 66526963769431) (lf 66526963769431)) (node (lf 140203773386943) (lf 7231817306008113594376) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288473609) (lf 10469670940) (lf 3288473609) (lf 3288473609)) (node (lf 12685107373) (lf 100061330178102) (lf 12685107373) (lf 12685107373)) (node (lf 7181459523) (lf 137999044395034) (lf 7181459523) (lf 7181459523)) (node (lf 3375405) (lf 8191246156226359771144) (lf 3375405) (lf 3375405))) (node (node (lf 85232590957989897410068490) (lf 12214255668) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 109956934828104) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108541542600) (lf 1130525563401519142) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539301) (lf 828747003763834900) (lf 3539301) (lf 3539301))) (node (node (lf 55528894275589) (lf 15435874388) (lf 55528894275589) (lf 55528894275589)) (node (lf 99739700883462732043010058) (lf 139646433181782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 1130525565549002822) (lf 1859795) (lf 1859795)) (node (lf 12885426187) (lf 828759098526138390) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 900799099506311300) (lf 1144026463994478603) (lf 891813893100847152) (lf 900799099506311300)) (node (lf 169328347856916) (lf 100061598367796) (lf 169328347856916) (lf 169328347856916)) (node (lf 16644833497) (lf 1130534357749841932) (lf 16644833497) (lf 16644833497)) (node (lf 3252619) (lf 6493992579054663139336) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 1144000075715215388) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405471) (lf 1144014369366687798) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307497681093) (lf 16845832224) (lf 130307497681093) (lf 130307497681093)) (node (lf 3522871) (lf 7453151215494289850380) (lf 3522871) (lf 3522871))) (node (node (lf 2214830101) (lf 112162400469046) (lf 2214830101) (lf 2214830101)) (node (lf 1026932878649892996) (lf 8486529204579442917448) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906726117) (lf 134704670638122) (lf 15906726117) (lf 15906726117)) (node (lf 3391859) (lf 738671705568083988) (lf 3391859) (lf 3391859))) (node (node (lf 127005875298467) (lf 17046683738) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906480325) (lf 1117021358502264922) (lf 15906480325) (lf 15906480325)) (node (lf 7986667575) (lf 1130534363923857512) (lf 7986667575) (lf 7986667575)) (node (lf 15704612970) (lf 101165404782618) (lf 15704612970) (lf 15704612970)))))) (node (node (node (node (node (lf 286725) (lf 94563637493771) (lf 909811792090578970) (lf 286725)) (node (lf 1035927981061849222) (lf 139653010145376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 9372063005305799114848) (lf 5302214727) (lf 5302214727)) (node (lf 17114783927) (lf 6051162634893771505672) (lf 17114783927) (lf 17114783927))) (node (node (lf 1138699) (lf 125351037141003) (lf 7305793455477668479024) (lf 1138699)) (node (lf 11437512784544503578662) (lf 105558753935412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586635) (lf 137998641659924) (lf 6107586635) (lf 6107586635)) (node (lf 3416479) (lf 7969732104954111623176) (lf 3416479) (lf 3416479))) (node (node (lf 1220629) (lf 8412535038512355262492) (lf 1220629) (lf 1220629)) (node (lf 105015911309471) (lf 9371981917422762115126) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003056068993060733092) (lf 138001997414432) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 675616912067182604) (lf 3522875) (lf 3522875))) (node (node (lf 103914386137229) (lf 125356540198966) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 9371999941716876279880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 138004279394346) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 7969741118750436147220) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1204359) (lf 9328820276) (lf 891820483057057824) (lf 1204359)) (node (lf 103915728511141) (lf 6863008545114027376684) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 1130494775062216712) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812229816) (lf 6493920521460625080328) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 81000834017453136398098442) (lf 125351037190155) (lf 1071965575314260038) (lf 81000834017453136398098442)) (node (lf 9076653869361651925158) (lf 136347495596084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1130531059751780372) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 909801896485928968) (lf 3244303) (lf 3244303))) (node (node (lf 5838921751) (lf 1035913683047972892) (lf 5838921751) (lf 5838921751)) (node (lf 141300197744825) (lf 1026922976333479994) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407143526567) (lf 1103486373316771876) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260743) (lf 7969732107153134878732) (lf 3260743) (lf 3260743))) (node (node (lf 6375858207) (lf 12885606464) (lf 6375858207) (lf 6375858207)) (node (lf 57729259970569) (lf 125351037157460) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017663206) (lf 138001461477438) (lf 139654017663206) (lf 139654017663206)) (node (lf 10470121500) (lf 8560172037099036901396) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 2483134469) (lf 918836583665713163) (lf 7969885242734605287460) (lf 2483134469)) (node (lf 4228243499) (lf 864785692495446060) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 1103503963624030216) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 7231799291609604079624) (lf 2089087) (lf 2089087))) (node (node (lf 1187979) (lf 1053968765970890854) (lf 1187979) (lf 1187979)) (node (lf 1414164371814629402) (lf 9371783759039157452854) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 1130511268676403222) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 1044936277747367944) (lf 3162407) (lf 3162407))) (node (node (lf 5972860937) (lf 109962706092076) (lf 5972860937) (lf 5972860937)) (node (lf 13624713411) (lf 1008911876090413120) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 134702523793446) (lf 7047274569) (lf 7047274569)) (node (lf 3391835) (lf 6124994653782087483412) (lf 3391835) (lf 3391835))) (node (node (lf 2886000675) (lf 13690912844) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 1117018059967332436) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023669) (lf 1103509464806129726) (lf 2023669) (lf 2023669)) (node (lf 1116978478823964700) (lf 972859988789952534) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 188423) (lf 109960491597896) (lf 107764488110122) (lf 188423)) (node (lf 1466419) (lf 1008900880974135340) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 1103478675124649996) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067257) (lf 747672307484590088) (lf 17249067257) (lf 17249067257))) (node (node (lf 11879456905) (lf 126454307012636) (lf 11879456905) (lf 11879456905)) (node (lf 864795044787617948) (lf 1053942375477051446) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15772475619) (lf 1130512368456482842) (lf 15772475619) (lf 15772475619)) (node (lf 3260721) (lf 5534689831825006821388) (lf 3260721) (lf 3260721))) (node (node (lf 711654513434574986) (lf 704564) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926681115943859833552900) (lf 1117002666804412488) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1630363545429098570) (lf 134701985955882) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441003) (lf 81366679289876) (lf 3441003) (lf 3441003))) (node (node (lf 94569074278532) (lf 15033172054) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163810721930) (lf 1144039658134208598) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007269) (lf 1130522267282505802) (lf 2007269) (lf 2007269)) (node (lf 1138772) (lf 909828289865531414) (lf 1138772) (lf 1138772))))) (node (node (node (node (lf 286731) (lf 94564040146955) (lf 972868784883023904) (lf 286731)) (node (lf 90067113590792198824411146) (lf 139653278580836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1103458883646619656) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264484952) (lf 828739306377019400) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 614411) (lf 136348770959444) (lf 8781623053369664536624) (lf 614411)) (node (lf 101717107957927) (lf 109956934729780) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1130494775867523092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7010510420318724866056) (lf 3178761) (lf 3178761))) (node (node (lf 5704687637) (lf 837755298638151708) (lf 5704687637) (lf 5704687637)) (node (lf 864796144299327646) (lf 864793388674187322) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029942616135) (lf 138003205521440) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 7969669056758351577100) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 105565599039546) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 109964519030918) (lf 1035940071327039564) (lf 109964519030918) (lf 109964519030918)) (node (lf 8523735147) (lf 138001058758704) (lf 8523735147) (lf 8523735147)) (node (lf 3539321) (lf 7969786154746709934100) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335435) (lf 126452897726516) (lf 828753601907441700) (lf 1335435)) (node (lf 130303739076749) (lf 8264961094718503436332) (lf 130303739076749) (lf 130303739076749)) (node (lf 102157552558725185994768402) (lf 134702523547656) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056427) (lf 7305577260705321746440) (lf 2056427) (lf 2056427))) (node (node (lf 112710479093893) (lf 136347495645195) (lf 1071975470918910040) (lf 112710479093893)) (node (lf 9076653868811560468630) (lf 123151745499188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909938767) (lf 137998775877654) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 828759097586614280) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 85767947468828) (lf 86871553228934) (lf 86871553228934)) (node (lf 869299194305118384) (lf 8634085135074296856634) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 1130512369127571492) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 909804095509184524) (lf 3162443) (lf 3162443))) (node (node (lf 12819095703) (lf 126456722931776) (lf 12819095703) (lf 12819095703)) (node (lf 119310502125765) (lf 123151745499220) (lf 119310502125765) (lf 119310502125765)) (node (lf 139654017663206) (lf 134704671424600) (lf 139654017663206) (lf 139654017663206)) (node (lf 819740903416971292) (lf 8560262109091584475156) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 9463472261) (lf 102263641817146) (lf 828759099599880230) (lf 9463472261)) (node (lf 7449600047) (lf 900814489514475564) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 1103512759717183496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563509310) (lf 8191029983444245594120) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302663) (lf 1144042956669141003) (lf 1302663) (lf 1302663)) (node (lf 105015911276699) (lf 8633941017687197483062) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321433) (lf 1130522263792844822) (lf 15101321433) (lf 15101321433)) (node (lf 3309863) (lf 7969849198544423469064) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 11543461932) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 1144019866924826688) (lf 14161600707) (lf 14161600707)) (node (lf 8121032777) (lf 1130511269750145062) (lf 8121032777) (lf 8121032777)) (node (lf 3318163) (lf 7231799298206673846292) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 126457528238156) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906121) (lf 1117021358502264916) (lf 128107668906121) (lf 128107668906121)) (node (lf 2056439) (lf 1103500669115629636) (lf 2056439) (lf 2056439)) (node (lf 11543863340) (lf 6493992586751244533782) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1237127) (lf 112155823800331) (lf 1071961172301299754) (lf 1237127)) (node (lf 12550856883) (lf 1035922479141044268) (lf 12550856883) (lf 12550856883)) (node (lf 5973385289) (lf 1103490769752735756) (lf 5973385289) (lf 5973385289)) (node (lf 17249018049) (lf 882780298318970888) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812111379) (lf 774704903452196892) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956087) (lf 1008906378532274230) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 134701180551200) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 6124985642184786214924) (lf 3424565) (lf 3424565))) (node (node (lf 1286173) (lf 15435874356) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 1053952271081717832) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407546245347) (lf 138001460477994) (lf 131407546245347) (lf 131407546245347)) (node (lf 3375473) (lf 882786895388737556) (lf 3375473) (lf 3375473))) (node (node (lf 1026915284114751620) (lf 16643981398) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1053965465221333082) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 1103503968992739416) (lf 8121147479) (lf 8121147479)) (node (lf 1106010) (lf 1071957876451164182) (lf 1106010) (lf 1106010))))) (node (node (node (node (lf 548899) (lf 1053936877918584843) (lf 104465953177632) (lf 548899)) (node (lf 1417261) (lf 136355146301546) (lf 1417261) (lf 1417261)) (node (lf 15101173905) (lf 1103464381204840456) (lf 15101173905) (lf 15101173905)) (node (lf 136905775456473) (lf 7969624018563054534664) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1155085) (lf 125353654517846) (lf 972881985465417790) (lf 1155085)) (node (lf 101717107859607) (lf 1117004865827602484) (lf 101717107859607) (lf 101717107859607)) (node (lf 745549) (lf 138001058529300) (lf 745549) (lf 745549)) (node (lf 3178765) (lf 7969741112153366380552) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 8633941003393546321948) (lf 85771907383428) (lf 85771907383428)) (node (lf 1144019321196298398) (lf 9371810782835944980538) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 108203214782563847118798918) (lf 1103473179177041956) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473729) (lf 7305604284502109274124) (lf 3473729) (lf 3473729))) (node (node (lf 2214846487) (lf 12482986042) (lf 2214846487) (lf 2214846487)) (node (lf 126457193447558) (lf 112156226535500) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523735119) (lf 1130512369932877872) (lf 8523735119) (lf 8523735119)) (node (lf 3359103) (lf 891813891221798932) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597603) (lf 900819990092513334) (lf 828759099465662500) (lf 1597603)) (node (lf 1062952877965025420) (lf 9371765739143089799212) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5973385285) (lf 1103489669972656136) (lf 5973385285) (lf 5973385285)) (node (lf 2056381) (lf 5682272789415183171592) (lf 2056381) (lf 2056381))) (node (node (lf 7526974222789667537028) (lf 139647305891930) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136352328261814) (lf 136347495645236) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658228184424395685918) (lf 1130494776001740822) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195163) (lf 7969786148149640167432) (lf 3195163) (lf 3195163))) (node (node (lf 2214780949) (lf 1116978477548650524) (lf 2214780949) (lf 2214780949)) (node (lf 1153027620231119024) (lf 9150639005135377612858) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076843046387410583718) (lf 1103503965503078436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342667) (lf 7969786150348663422988) (lf 3342667) (lf 3342667))) (node (node (lf 4362346527) (lf 112163608428616) (lf 4362346527) (lf 4362346527)) (node (lf 15638012103) (lf 136347495645268) (lf 15638012103) (lf 15638012103)) (node (lf 24696963120) (lf 138004280049768) (lf 24696963120) (lf 24696963120)) (node (lf 85770967351324) (lf 7010456384819777716246) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 10000375941) (lf 1053944574500093963) (lf 909828290939273254) (lf 10000375941)) (node (lf 4362477585) (lf 94564040474668) (lf 4362477585) (lf 4362477585)) (node (lf 48934106603593) (lf 1130485979237498892) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304358887615) (lf 693629112224530440) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214731789) (lf 102265050841116) (lf 2214731789) (lf 2214731789)) (node (lf 1126003273486450842) (lf 918834385179476022) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 1130534358420930582) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 8560172030501967134728) (lf 3244331) (lf 3244331))) (node (node (lf 85231410240267290920763402) (lf 128654404042796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 918844280784126024) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835899593) (lf 1130514568285077542) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391845) (lf 8559964871516177481748) (lf 3391845) (lf 3391845))) (node (node (lf 29140078338083) (lf 737364) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979623499) (lf 126450683035734) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 1130534361507938372) (lf 2056419) (lf 2056419)) (node (lf 12214951990) (lf 7969741119849947774998) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 1140924421) (lf 1026932871938015243) (lf 1071965570347876394) (lf 1140924421)) (node (lf 12550824083) (lf 9371954890327439704108) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930377) (lf 1130525561656688652) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 1044909887320227848) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 837755296490618908) (lf 10403094675) (lf 10403094675)) (node (lf 96114251527134608588390430) (lf 1035927976699183158) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603336999258325028) (lf 134701985955872) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359031) (lf 7010429357724455305228) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 102266795671606) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 1053952271081750600) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1126030764565946570) (lf 138001997414442) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3482023) (lf 999880487445200916) (lf 3482023) (lf 3482023))) (node (node (lf 10847144907794593103878) (lf 15435874394) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980293) (lf 1144039658134208602) (lf 13758980293) (lf 13758980293)) (node (lf 8523800631) (lf 1130531064717836382) (lf 8523800631) (lf 8523800631)) (node (lf 15435874315) (lf 7969885235038023893014) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 1204357) (lf 102258474123275) (lf 122058139484192) (lf 1204357)) (node (lf 26941055082509) (lf 94564040212524) (lf 26941055082509) (lf 26941055082509)) (node (lf 13691846800) (lf 137997836353544) (lf 13691846800) (lf 13691846800)) (node (lf 141303956185273) (lf 5682263782215928414216) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 42334217805837) (lf 136348770959446) (lf 1044942878038360132) (lf 42334217805837)) (node (lf 105015642841239) (lf 123151745450036) (lf 105015642841239) (lf 105015642841239)) (node (lf 794653) (lf 1130514567077117972) (lf 794653) (lf 794653)) (node (lf 3293453) (lf 101164196904968) (lf 3293453) (lf 3293453))) (node (node (lf 10470203524) (lf 8412634117704157593628) (lf 10470203524) (lf 10470203524)) (node (lf 175926223028256) (lf 102260621869114) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777095) (lf 1103478676735262756) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 891789696731185164) (lf 3342661) (lf 3342661))) (node (node (lf 4228112411) (lf 136351925076026) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 1117004865827717196) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 1130525564072607792) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473791) (lf 1044936278552674324) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1409359877) (lf 100061598367755) (lf 891813892295540772) (lf 1409359877)) (node (lf 3288719399) (lf 8412553061706957799468) (lf 3288719399) (lf 3288719399)) (node (lf 12544182333624451366932) (lf 1103492968507588616) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007277) (lf 675614713715015688) (lf 2007277) (lf 2007277))) (node (node (lf 253969) (lf 1144037459110920203) (lf 253969) (lf 253969)) (node (lf 1531963) (lf 837769591886659638) (lf 1531963) (lf 1531963)) (node (lf 15034212510) (lf 134702523662358) (lf 15034212510) (lf 15034212510)) (node (lf 3211553) (lf 891813890416492552) (lf 3211553) (lf 3211553))) (node (node (lf 5972959255) (lf 11543150636) (lf 5972959255) (lf 5972959255)) (node (lf 5033730115) (lf 105558888316992) (lf 5033730115) (lf 5033730115)) (node (lf 7047274597) (lf 1130534359360454692) (lf 7047274597) (lf 7047274597)) (node (lf 3539285) (lf 1044936278015803404) (lf 3539285) (lf 3539285))) (node (node (lf 87046201075363972919820304) (lf 126457259802696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564270277) (lf 1117015860944044116) (lf 14564270277) (lf 14564270277)) (node (lf 811091) (lf 1103490773108179006) (lf 811091) (lf 811091)) (node (lf 85771235835932) (lf 101165136347158) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 13221666949) (lf 1116998270033264704) (lf 8560262118987189125158) (lf 13221666949)) (node (lf 12886352044) (lf 1053936877918912556) (lf 12886352044) (lf 12886352044)) (node (lf 6510288983) (lf 1130493675819008012) (lf 6510288983) (lf 6510288983)) (node (lf 9445881521099734106334) (lf 7305604282303086018568) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288604689) (lf 10469687324) (lf 3288604689) (lf 3288604689)) (node (lf 12685107357) (lf 100061598613558) (lf 12685107357) (lf 12685107357)) (node (lf 15504023779) (lf 1130500273828397082) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 8781541966586139164680) (lf 3391789) (lf 3391789))) (node (node (lf 87421711769747) (lf 12482723892) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042054213) (lf 109957203263560) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093896) (lf 1103509463195516966) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359079) (lf 7231817312605183361044) (lf 3359079) (lf 3359079))) (node (node (lf 10773132750418740527108) (lf 15704342612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291179273090748661770) (lf 1026943867054456918) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859763) (lf 1103509465343000646) (lf 1859763) (lf 1859763)) (node (lf 12886040640) (lf 7969786155846221561878) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 900799099506311300) (lf 9060401236) (lf 972878686393663536) (lf 900799099506311300)) (node (lf 1387137825643986964) (lf 1144014369366392884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16644776136) (lf 1103464382010146836) (lf 16644776136) (lf 16644776136)) (node (lf 3260675) (lf 828752500516749320) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 6863008536317934354460) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 9371954895824997842998) (lf 140200686117051) (lf 140200686117051)) (node (lf 130307766132933) (lf 138001460477984) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 7969660049559096819724) (lf 3359035) (lf 3359035))) (node (node (lf 1946329101) (lf 12214501430) (lf 1946329101) (lf 1946329101)) (node (lf 1630279) (lf 9150611991234194735176) (lf 1630279) (lf 1630279)) (node (lf 15906726093) (lf 138003205521450) (lf 15906726093) (lf 15906726093)) (node (lf 3424627) (lf 6493992585651732906004) (lf 3424627) (lf 3424627))) (node (node (lf 100066766635142) (lf 125359358771296) (lf 100066766635142) (lf 100066766635142)) (node (lf 13758931085) (lf 1144042956669141082) (lf 13758931085) (lf 13758931085)) (node (lf 17114800375) (lf 5460866824533992112136) (lf 17114800375) (lf 17114800375)) (node (lf 16644137080) (lf 855768595756744730) (lf 16644137080) (lf 16644137080)))))) (node (node (node (node (node (lf 548869) (lf 94567328809004) (lf 972867685371379744) (lf 548869)) (node (lf 58827831877675) (lf 126459138850916) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 9150621013826612281444) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 6124949611188743929864) (lf 16577781943) (lf 16577781943))) (node (node (lf 106507) (lf 126452897726548) (lf 7969876242132420296752) (lf 106507)) (node (lf 11437512784544503578646) (lf 105559156588596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586587) (lf 1103472078591655956) (lf 6107586587) (lf 6107586587)) (node (lf 3449251) (lf 8560027915313891016712) (lf 3449251) (lf 3449251))) (node (node (lf 3556941843) (lf 9371765730346996776988) (lf 3556941843) (lf 3556941843)) (node (lf 140200551866551) (lf 9150639002936354357302) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003074083391570215076) (lf 134703730999328) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211583) (lf 6051207673089068548108) (lf 3211583) (lf 3211583))) (node (node (lf 86321998758028) (lf 126456051843126) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821732469624815622) (lf 112156226519116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1067481769849749676) (lf 134706147213354) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3424633) (lf 792714901499232276) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335431) (lf 9060401204) (lf 1044942872669356064) (lf 1335431)) (node (lf 97318390243469) (lf 7084369473998944649260) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 137997836435464) (lf 6107619411) (lf 6107619411)) (node (lf 9187586568371679461560) (lf 828743704423596040) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 95118293082253) (lf 126453166162010) (lf 1044946176573243466) (lf 95118293082253)) (node (lf 9076653869361651925142) (lf 139646433132596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 1130534358286712852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 972852292208640008) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279781031942) (lf 1053928081825890332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 141300197744817) (lf 1035930175722438714) (lf 141300197744817) (lf 141300197744817)) (node (lf 127008828350631) (lf 1130507971080994852) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293511) (lf 8560027917512914272268) (lf 3293511) (lf 3293511))) (node (node (lf 10671579287) (lf 12885639232) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745161) (lf 128649974693972) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040935654) (lf 134703329247300) (lf 16040935654) (lf 16040935654)) (node (lf 774704900767711243) (lf 7969885233938512265236) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 4630618117) (lf 918836587893719098) (lf 101166210170918) (lf 4630618117)) (node (lf 7449468971) (lf 9371810775139363586092) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 1130525561388253192) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 7305586267904576503816) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187975) (lf 1117019160754192486) (lf 1187975) (lf 1187975)) (node (lf 1414162721943142426) (lf 864791189650931766) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338081) (lf 1130512368188047382) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 1071957875511640072) (lf 3211559) (lf 3211559))) (node (node (lf 5972959241) (lf 112161729380396) (lf 5972959241) (lf 5972959241)) (node (lf 14161584323) (lf 1008911876090445888) (lf 14161584323) (lf 14161584323)) (node (lf 8121032805) (lf 138001058676774) (lf 8121032805) (lf 8121032805)) (node (lf 3211615) (lf 675621310784782356) (lf 3211615) (lf 3211615))) (node (node (lf 3422904355) (lf 13690945612) (lf 3422904355) (lf 3422904355)) (node (lf 15638143177) (lf 1144039658134208596) (lf 15638143177) (lf 15638143177)) (node (lf 2056437) (lf 1130531062570352702) (lf 2056437) (lf 2056437)) (node (lf 1144000075715018763) (lf 999881586956828694) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 319495) (lf 109960223178824) (lf 108863999754282) (lf 319495)) (node (lf 3691421747) (lf 1116987273641639980) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 1130500272888872972) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249067233) (lf 792708304429383688) (lf 17249067233) (lf 17249067233))) (node (node (lf 1187977) (lf 128653330300956) (lf 1187977) (lf 1187977)) (node (lf 1564735) (lf 1116992771199762486) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1130514567479771162) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 5682263784414951669772) (lf 3309873) (lf 3309873))) (node (node (lf 837756402579759242) (lf 737332) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125907571876035) (lf 1144024264971288648) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098538) (lf 138000520839210) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457387) (lf 792714901499150356) (lf 3457387) (lf 3457387))) (node (node (lf 125355869642914) (lf 15301640278) (lf 125355869642914) (lf 125355869642914)) (node (lf 128656552321162) (lf 1144040757645852758) (lf 128656552321162) (lf 128656552321162)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543)) (node (lf 1106006) (lf 972878684648833046) (lf 1106006) (lf 1106006))))) (node (node (node (node (lf 548875) (lf 1026915279751708683) (lf 111055640805408) (lf 548875)) (node (lf 90068884478223274941366282) (lf 128658296356966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1130480481410842632) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 7010393326728413020168) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1155211) (lf 139646433132555) (lf 8781695110963702595632) (lf 1155211)) (node (lf 101717107957911) (lf 109957203165236) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 137998641741844) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 7231871349203642138632) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 8633913981795782049820) (lf 46732801187861) (lf 46732801187861)) (node (lf 1144019871287689398) (lf 864793388808405050) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 61029942616103) (lf 138003608223776) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 693631311247785996) (lf 3375425) (lf 3375425))) (node (node (lf 103364630315148) (lf 109963645616186) (lf 103364630315148) (lf 103364630315148)) (node (lf 1035937878814244998) (lf 1053954470104957004) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960527) (lf 1130507971886301232) (lf 7449960527) (lf 7449960527)) (node (lf 3187075) (lf 8560081965106489327636) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 136348770959412) (lf 101166075953188) (lf 1597579)) (node (lf 846773498580074636) (lf 8412535047308448284716) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14161559698) (lf 138001058430984) (lf 14161559698) (lf 14161559698)) (node (lf 2056379) (lf 7969660047360073564168) (lf 2056379) (lf 2056379))) (node (node (lf 112711552835717) (lf 136348770959450) (lf 1071984267011932264) (lf 112711552835717)) (node (lf 136902151184567) (lf 125351037190196) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 1103472078725873686) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 7010555456314998652936) (lf 3277079) (lf 3277079))) (node (node (lf 100065692762246) (lf 1008892084881113116) (lf 100065692762246) (lf 100065692762246)) (node (lf 9445602264933595545776) (lf 8634103149472806371386) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394310) (lf 1103492970386636836) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195211) (lf 972854491231895564) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 128655746220096) (lf 14966579351) (lf 14966579351)) (node (lf 128106595147973) (lf 125351037190228) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944113) (lf 134705074077790) (lf 7449944113) (lf 7449944113)) (node (lf 837755296490422283) (lf 8560289130689348747284) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 10000343173) (lf 102260621656075) (lf 855785095410728998) (lf 10000343173)) (node (lf 1450033) (lf 918828887621337132) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 1130534357481406472) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884026638398) (lf 8559964864919107715080) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 86871083401350) (lf 94568469331996) (lf 86871083401350) (lf 86871083401350)) (node (lf 1126004373065261234) (lf 9371810780636921724982) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17248821465) (lf 1130525562327777302) (lf 17248821465) (lf 17248821465)) (node (lf 3326247) (lf 8781505937789120135176) (lf 3326247) (lf 3326247))) (node (node (lf 32437673631771) (lf 123156845821996) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235342531) (lf 9371954901322555981888) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 1103490771497566246) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342687) (lf 7305586274501646270484) (lf 3342687) (lf 3342687))) (node (node (lf 12013854883) (lf 128656551526476) (lf 12013854883) (lf 12013854883)) (node (lf 8560262138234951729288) (lf 1144042956669141076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2023651) (lf 1130525565414785092) (lf 2023651) (lf 2023651)) (node (lf 425995) (lf 7969732112650693017622) (lf 425995) (lf 425995)))) (node (node (node (lf 1368199) (lf 112159514853452) (lf 891820483057057834) (lf 1368199)) (node (lf 12282388643) (lf 1053936877918961708) (lf 12282388643) (lf 12282388643)) (node (lf 8120901717) (lf 1130512367516958732) (lf 8120901717) (lf 8120901717)) (node (lf 17248821441) (lf 891787497707929608) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570207763) (lf 774704903854850076) (lf 5570207763) (lf 5570207763)) (node (lf 69823216705591) (lf 1026920777310191670) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 137999715434528) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 666609713483513868) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236565) (lf 15704342580) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311429) (lf 1117002666804428872) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411962059) (lf 134703328297002) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408241) (lf 891794094777696276) (lf 3408241) (lf 3408241))) (node (node (lf 125355869642884) (lf 17046683734) (lf 125355869642884) (lf 125355869642884)) (node (lf 5167996997) (lf 1117015860944044122) (lf 5167996997) (lf 5167996997)) (node (lf 8121147447) (lf 1103509466550960216) (lf 8121147447) (lf 8121147447)) (node (lf 1138778) (lf 7969849206241004863510) (lf 1138778) (lf 1138778))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274916986924) (lf 107764488110112) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 139653681234026) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101141137) (lf 1130485978969063432) (lf 15101141137) (lf 15101141137)) (node (lf 136905775456441) (lf 8559919828922833928200) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 42333143965709) (lf 126453166162006) (lf 999903583229689918) (lf 42333143965709)) (node (lf 135802102669479) (lf 1144026463994478644) (lf 135802102669479) (lf 135802102669479)) (node (lf 745501) (lf 1130507970007253012) (lf 745501) (lf 745501)) (node (lf 3195149) (lf 8191102041038283653128) (lf 3195149) (lf 3195149))) (node (node (lf 10470203538) (lf 9371810766343270563868) (lf 10470203538) (lf 10470203538)) (node (lf 1581121) (lf 918836584202731578) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 1130494776941264932) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522881) (lf 76968632778764) (lf 3522881) (lf 3522881))) (node (node (lf 4228128799) (lf 125356808634426) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 1008918473160212556) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 1103492971191943216) (lf 8523735087) (lf 8523735087)) (node (lf 3383707) (lf 909828289731313684) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 100061195714571) (lf 7969786163542802956324) (lf 7158066364012550996100)) (node (lf 1062952877763625100) (lf 7084387488397454164012) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5973385237) (lf 1130511267736879112) (lf 5973385237) (lf 5973385237)) (node (lf 2105589) (lf 675614713043927048) (lf 2105589) (lf 2105589))) (node (node (lf 7527046280383705464964) (lf 1026943867054456843) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16644513974) (lf 139646433181748) (lf 16644513974) (lf 16644513974)) (node (lf 105785658223678075989245982) (lf 137998775959574) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 8560081958509419560968) (lf 3277083) (lf 3277083))) (node (node (lf 1543675913) (lf 1144000075715526684) (lf 1543675913) (lf 1543675913)) (node (lf 1153027620096901296) (lf 9371999934020294885434) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076870068535266164902) (lf 1130525563267301412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277139) (lf 8560081960708442816524) (lf 3277139) (lf 3277139))) (node (node (lf 4362346525) (lf 13422461000) (lf 4362346525) (lf 4362346525)) (node (lf 13490512009) (lf 139646433181780) (lf 13490512009) (lf 13490512009)) (node (lf 24696913968) (lf 138004682702958) (lf 24696913968) (lf 24696913968)) (node (lf 85767544340491) (lf 738672804677025814) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 11074117765) (lf 1116994971498381370) (lf 972878685722574886) (lf 11074117765)) (node (lf 11215908654132681342992) (lf 1008900880974118956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 1130488178260787212) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310388959) (lf 828747002958528520) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3288473613) (lf 105563585773596) (lf 3288473613) (lf 3288473613)) (node (lf 1126004372998078618) (lf 918834385582129206) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 137999044313114) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 7453376393276635529224) (lf 3260715) (lf 3260715))) (node (node (lf 85232590831888008332066826) (lf 136350985551916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 918844281186779208) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 1103500667102363686) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424613) (lf 693635708623208468) (lf 3424613) (lf 3424613))) (node (node (lf 55528894275619) (lf 15033172052) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 128649974726742) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056403) (lf 1130514570432561222) (lf 2056403) (lf 2056403)) (node (lf 12482723851) (lf 792716001010860054) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 9740205138888510980100) (lf 1035940073810214988) (lf 972888576092618794) (lf 9740205138888510980100)) (node (lf 837769598262853778) (lf 9150638997438796218412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354476007624) (lf 1103509461450686476) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 6125057697579801018376) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 1026906483658752028) (lf 12013707411) (lf 12013707411)) (node (lf 96114251522628260181950494) (lf 1053942375477100598) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603338648727093284) (lf 138000520839200) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408183) (lf 7231790286609372577804) (lf 3408183) (lf 3408183))) (node (node (lf 1946378253) (lf 105565330604086) (lf 1946378253) (lf 1946378253)) (node (lf 1026930679425286276) (lf 1144024264971337800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1126029664987136202) (lf 134703730999338) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3539313) (lf 1044916484389994516) (lf 3539313) (lf 3539313))) (node (node (lf 10847144912193109417990) (lf 15704342618) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758980237) (lf 1053968763756265562) (lf 13758980237) (lf 13758980237)) (node (lf 7986798679) (lf 1130534363252768862) (lf 7986798679) (lf 7986798679)) (node (lf 15436177510) (lf 8560262110191096102934) (lf 15436177510) (lf 15436177510))))) (node (node (node (node (lf 1335429) (lf 109960223064116) (lf 127555697704992) (lf 1335429)) (node (lf 1351106279510458380) (lf 1008900880973856812) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15034056848) (lf 1103472077786349576) (lf 15034056848) (lf 15034056848)) (node (lf 136904835801273) (lf 666607513789169672) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 80999653353768227677749252) (lf 139647037456470) (lf 1071964475802632260) (lf 80999653353768227677749252)) (node (lf 105015642742935) (lf 125351037141044) (lf 105015642742935) (lf 105015642742935)) (node (lf 696397) (lf 1103500665894404116) (lf 696397) (lf 696397)) (node (lf 3326221) (lf 855758700152176648) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 85767947452444) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 1026922976333430842) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 1130500274499485732) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 909804095509102604) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 139650460008506) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 1144026463994593356) (lf 48933166964745) (lf 48933166964745)) (node (lf 110621361574202983892762670) (lf 1103509463866605616) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3506559) (lf 1071957876316946452) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483101701) (lf 1026920777309929483) (lf 1044936279626416164) (lf 2483101701)) (node (lf 4228259887) (lf 8633913990591875072044) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 1130514566271811592) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007229) (lf 6493929528659879837704) (lf 2007229) (lf 2007229))) (node (node (lf 385041) (lf 1035953267949748324) (lf 385041) (lf 385041)) (node (lf 34638576115755) (lf 837769592289312822) (lf 34638576115755) (lf 34638576115755)) (node (lf 139653010940062) (lf 138001058545686) (lf 139653010940062) (lf 139653010940062)) (node (lf 3277089) (lf 909828288926007304) (lf 3277089) (lf 3277089))) (node (node (lf 5972877321) (lf 100067101294636) (lf 5972877321) (lf 5972877321)) (node (lf 5570601027) (lf 105559156752448) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755045) (lf 137999849701414) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 5682272796012252938260) (lf 3359063) (lf 3359063))) (node (node (lf 1335331) (lf 128656283091016) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 1144037459110920276) (lf 15638012101) (lf 15638012101)) (node (lf 811059) (lf 1130512370872401982) (lf 811059) (lf 811059)) (node (lf 1026906483658555403) (lf 855766396733489174) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 13221798021) (lf 918844280247222283) (lf 101166881308714) (lf 13221798021)) (node (lf 11879678096) (lf 1116987273641623596) (lf 11879678096) (lf 11879678096)) (node (lf 66526426882121) (lf 1130494775330652172) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445881521099734106302) (lf 7453178234893030866952) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 9731940489) (lf 10469720092) (lf 9731940489) (lf 9731940489)) (node (lf 12953559213) (lf 1008906378532257846) (lf 12953559213) (lf 12953559213)) (node (lf 15772459235) (lf 138001058578458) (lf 15772459235) (lf 15772459235)) (node (lf 3440941) (lf 8191264170624869285896) (lf 3440941) (lf 3440941))) (node (node (lf 102815008792731) (lf 12885426228) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042086981) (lf 1008916274136907848) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080077512) (lf 1130531060959739942) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457383) (lf 7305604288900155785236) (lf 3457383) (lf 3457383))) (node (node (lf 10773348923200854310916) (lf 16643981396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 1117015860944044118) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1728691) (lf 1103512763877933126) (lf 1728691) (lf 1728691)) (node (lf 13691314252) (lf 855785094336987158) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 109960357789828) (lf 9328836692) (lf 1044936280431722544) (lf 109960357789828)) (node (lf 169328347742228) (lf 102260219002932) (lf 169328347742228) (lf 169328347742228)) (node (lf 136354476007624) (lf 1130485979774369812) (lf 136354476007624) (lf 136354476007624)) (node (lf 3285391) (lf 7010501413119470108680) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 7527091322972686172188) (lf 14161207443) (lf 14161207443)) (node (lf 106115691372703) (lf 8486529194683838267446) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474179749) (lf 134703328296992) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 8191020978444014092300) (lf 3391803) (lf 3391803))) (node (node (lf 86322065875085) (lf 12214517814) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630151028807) (lf 8634112164368642523208) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726061) (lf 134705073340458) (lf 15906726061) (lf 15906726061)) (node (lf 3473779) (lf 828752501322055700) (lf 3473779) (lf 3473779))) (node (node (lf 126455045701766) (lf 126458870415456) (lf 126455045701766) (lf 126455045701766)) (node (lf 15906480269) (lf 1144050653250650202) (lf 15906480269) (lf 15906480269)) (node (lf 16712130791) (lf 5534653800828964536328) (lf 16712130791) (lf 16712130791)) (node (lf 17046683659) (lf 882790193923620890) (lf 17046683659) (lf 17046683659)))))) (node (node (node (node (node (lf 286727) (lf 94567060389932) (lf 1044925280483049504) (lf 286727)) (node (lf 58827831894059) (lf 128658162139236) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 9372063008604333998182) (lf 7449731147) (lf 7449731147)) (node (lf 1144050661371723958) (lf 630578717441228808) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 221195) (lf 128649974677515) (lf 7969885249331675054128) (lf 221195)) (node (lf 11437512780695877238806) (lf 1008911876090232884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107521051) (lf 1130493676355878932) (lf 6107521051) (lf 6107521051)) (node (lf 3482023) (lf 747672307753074696) (lf 3482023) (lf 3482023))) (node (node (lf 3557007381) (lf 7527109337371195686940) (lf 3557007381) (lf 3557007381)) (node (lf 140200551866527) (lf 9371999931821271629878) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041038983332) (lf 138002265882656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244351) (lf 675616912738271244) (lf 3244351) (lf 3244351))) (node (node (lf 103364630364308) (lf 128655075131446) (lf 103364630364308) (lf 103364630364308)) (node (lf 98531217821735768159698950) (lf 1008918473160163404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 138004682096682) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 909808493555695636) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 6040223755) (lf 972886377069330464) (lf 1597575)) (node (lf 130304007577741) (lf 819749695819005996) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 1103478674856214536) (lf 5839151171) (lf 5839151171)) (node (lf 9445854496202495295672) (lf 7010429355525432049672) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 112710479126669) (lf 128649974726667) (lf 999917876880851032) (lf 112710479126669)) (node (lf 9076626847213796245654) (lf 6040502324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 1130488178931875862) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 999873890375516168) (lf 3293455) (lf 3293455))) (node (node (lf 100615985488019) (lf 1116978477548601372) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115557171377) (lf 1053944574500356154) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941383) (lf 1103489671851704356) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 828753600296828940) (lf 3342663) (lf 3342663))) (node (node (lf 12819095707) (lf 123158187999296) (lf 12819095707) (lf 12819095707)) (node (lf 12101532535098123517960) (lf 136347495612500) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 17047609578) (lf 138001998348358) (lf 17047609578) (lf 17047609578)) (node (lf 85770967089180) (lf 8191246162823429537812) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 2483200005) (lf 102260219002891) (lf 891803990382428198) (lf 2483200005)) (node (lf 4228243495) (lf 900814489111822380) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 1103509461182251016) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640414) (lf 7453160220494521352200) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302673) (lf 1144040758518464614) (lf 1302673) (lf 1302673)) (node (lf 11584834533905444192282) (lf 864791190053584950) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690018337) (lf 1130514567211335702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 7305766411889671651336) (lf 3227943) (lf 3227943))) (node (node (lf 1261056276323024916) (lf 11543412780) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 15235326147) (lf 1026926274868363328) (lf 15235326147) (lf 15235326147)) (node (lf 7047258185) (lf 1130507971215212582) (lf 7047258185) (lf 7047258185)) (node (lf 3244383) (lf 6493929535256949604372) (lf 3244383) (lf 3244383))) (node (node (lf 11208532131) (lf 123158993305676) (lf 11208532131) (lf 11208532131)) (node (lf 14564270217) (lf 1053968763756265556) (lf 14564270217) (lf 14564270217)) (node (lf 2007267) (lf 1130534361105285182) (lf 2007267) (lf 2007267)) (node (lf 11543085063) (lf 1044917583901622294) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 581639) (lf 109960491614280) (lf 118759604551722) (lf 581639)) (node (lf 3959857203) (lf 1008900880974168108) (lf 3959857203) (lf 3959857203)) (node (lf 6510288981) (lf 1130507969470382092) (lf 6510288981) (lf 6510288981)) (node (lf 17249067201) (lf 101164196823048) (lf 17249067201) (lf 17249067201))) (node (node (lf 1450129) (lf 139648446742556) (lf 1450129) (lf 1450129)) (node (lf 35738356244535) (lf 1144014369366638646) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442819) (lf 1130525562596212762) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 666609712812425228) (lf 3375413) (lf 3375413))) (node (node (lf 837755303000948874) (lf 15033172020) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125907840311491) (lf 109957203279944) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545428901930) (lf 16443179050) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3244399) (lf 101165002129428) (lf 3244399) (lf 3244399))) (node (node (lf 1026915284114751620) (lf 15435874390) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053954476615417994) (lf 1144050653250650198) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523817079) (lf 1103509465611436106) (lf 8523817079) (lf 8523817079)) (node (lf 704523) (lf 999900282413105174) (lf 704523) (lf 704523))))) (node (node (node (node (lf 286739) (lf 1026915282369413164) (lf 101166881308704) (lf 286739)) (node (lf 90068884532267570048622602) (lf 136354877866086) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101173961) (lf 1103463281693196296) (lf 15101173961) (lf 15101173961)) (node (lf 206716307161176) (lf 7305541231908302716936) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269899) (lf 9060434006) (lf 882809992917844030) (lf 1269899)) (node (lf 105015777091751) (lf 112155823800372) (lf 105015777091751) (lf 105015777091751)) (node (lf 794715) (lf 1103478675661520916) (lf 794715) (lf 794715)) (node (lf 3227913) (lf 7305658325498614562824) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122309) (lf 864776895999770652) (lf 46732801122309) (lf 46732801122309)) (node (lf 1144019871287689374) (lf 864793389076840506) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 57731273252903) (lf 134705744511008) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 828747003226963980) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 112162668904506) (lf 1302559) (lf 1302559)) (node (lf 1035937878814244998) (lf 1117004865827668044) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960495) (lf 1103489672657010736) (lf 7449960495) (lf 7449960495)) (node (lf 3219847) (lf 855785094202769428) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 139646432870411) (lf 972867685371428900) (lf 1335443)) (node (lf 1062952877965025444) (lf 8633895976193365557292) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5704933445) (lf 1103486371437723656) (lf 5704933445) (lf 5704933445)) (node (lf 2105595) (lf 8191020976244990836744) (lf 2105595) (lf 2105595))) (node (node (lf 112711552966797) (lf 139647037456474) (lf 8560262136579375169606) (lf 112711552966797)) (node (lf 12886417590) (lf 126450683035700) (lf 12886417590) (lf 12886417590)) (node (lf 69825364418639) (lf 1130493676490096662) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 7231916385199915925512) (lf 3293463) (lf 3293463))) (node (node (lf 100066162565254) (lf 1008892084881145884) (lf 100066162565254) (lf 100066162565254)) (node (lf 1153027620231151800) (lf 8634112156672061128762) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266394278) (lf 1130514568150859812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244363) (lf 1044912086343565324) (lf 3244363) (lf 3244363))) (node (node (lf 14966841503) (lf 136352327729216) (lf 14966841503) (lf 14966841503)) (node (lf 110514274869385) (lf 126450683035732) (lf 110514274869385) (lf 110514274869385)) (node (lf 24696963176) (lf 138003608961118) (lf 24696963176) (lf 24696963176)) (node (lf 900805696709787676) (lf 693636808134836246) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 11074084997) (lf 102263910252602) (lf 882806693175001126) (lf 11074084997)) (node (lf 4362477613) (lf 918828888023990316) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 1103463281961631756) (lf 1777753) (lf 1777753)) (node (lf 141304358953151) (lf 693629111553441800) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1187857) (lf 10469408796) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029082) (lf 900819986669961270) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668568) (lf 1103509462121775126) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162411) (lf 7453367386077380771848) (lf 3162411) (lf 3162411))) (node (node (lf 32437539397651) (lf 125355869110316) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161633475) (lf 9150639008433912496192) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 1130512369261789222) (lf 128108608659657) (lf 128108608659657)) (node (lf 3514795) (lf 7969669061156398088212) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 136353133035596) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 123151745499222) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 1103509465208782916) (lf 2023635) (lf 2023635)) (node (lf 1138740) (lf 8560027923010472411158) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1630343) (lf 112159246434380) (lf 972885277557686314) (lf 1630343)) (node (lf 12282388627) (lf 1116987273641672748) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 1103492968776024076) (lf 8120967257) (lf 8120967257)) (node (lf 1157564758855778496) (lf 909801896485847048) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1812127763) (lf 8633850931400998748188) (lf 1812127763) (lf 1812127763)) (node (lf 96111964126363120197550110) (lf 1008906378532306998) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603338648727339076) (lf 137999849668640) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3506485) (lf 6493920523659648335884) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236557) (lf 16643981364) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878649893058) (lf 1144024264971305032) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9224444023324234498250) (lf 138001863180330) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3441009) (lf 909808493555613716) (lf 3441009) (lf 3441009))) (node (node (lf 1368103) (lf 15033172058) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1144037459110920282) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 1103512765085892696) (lf 8523800679) (lf 8523800679)) (node (lf 15033491552) (lf 7969876227838769135638) (lf 15033491552) (lf 15033491552))))) (node (node (node (node (lf 1106053) (lf 1144008871808172043) (lf 108863999754272) (lf 1106053)) (node (lf 26941055131661) (lf 139654620758136) (lf 26941055131661) (lf 26941055131661)) (node (lf 15034056904) (lf 1130488177992351752) (lf 15034056904) (lf 15034056904)) (node (lf 136905775325369) (lf 8781280757807751200776) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 42334217707533) (lf 128649974693899) (lf 891820490707484740) (lf 42334217707533)) (node (lf 135802102669463) (lf 5772050484) (lf 135802102669463) (lf 135802102669463)) (node (lf 794709) (lf 1103489670777962516) (lf 794709) (lf 794709)) (node (lf 3244301) (lf 8781397851398063046664) (lf 3244301) (lf 3244301))) (node (node (lf 10000416900) (lf 8486403079600620503068) (lf 10000416900) (lf 10000416900)) (node (lf 35738356162593) (lf 8633995063081749282874) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 134701180600356) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 101164465258508) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 1026932871938129996) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324327) (lf 1130514568956166192) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408255) (lf 972878684514615316) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1089541) (lf 100064886947894) (lf 8560081973902582349860) (lf 1089541)) (node (lf 8707709976289488437388) (lf 837764094328520748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 1103490769484300296) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 6051207670890045292552) (lf 2105581) (lf 2105581))) (node (node (lf 7527046286980976582794) (lf 1053965465221333003) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136352328261814) (lf 1144037459110920244) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862815) (lf 1103478675795738646) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293467) (lf 855785093397463048) (lf 3293467) (lf 3293467))) (node (node (lf 5972877333) (lf 8486529180390187106332) (lf 5972877333) (lf 5972877333)) (node (lf 1597507) (lf 918839882737614912) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 1103509463061299236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 882806691430170636) (lf 3473749) (lf 3473749))) (node (node (lf 6509830173) (lf 13422510152) (lf 6509830173) (lf 6509830173)) (node (lf 128107668906183) (lf 1026943867054456916) (lf 128107668906183) (lf 128107668906183)) (node (lf 974947) (lf 1103489673596534846) (lf 974947) (lf 974947)) (node (lf 85771235786780) (lf 747680004065984534) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 13221601413) (lf 105562176667712) (lf 999900283486847014) (lf 13221601413)) (node (lf 106114751766673) (lf 1026915279752036396) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401685) (lf 137998104789004) (lf 5973401685) (lf 5973401685)) (node (lf 140204310388927) (lf 7010456377123196321800) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214731785) (lf 112160655638556) (lf 2214731785) (lf 2214731785)) (node (lf 12953559227) (lf 9371864823832450269238) (lf 12953559227) (lf 12953559227)) (node (lf 7181492323) (lf 1130494776270176282) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 7969885227341442498568) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897477251082) (lf 139649520484396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 8265060189303468556360) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355080093924) (lf 1103503965637296166) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 693635709294297108) (lf 3457381) (lf 3457381))) (node (node (lf 55528894341157) (lf 15301640276) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 136347495645270) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056371) (lf 1103500669249847366) (lf 2056371) (lf 2056371)) (node (lf 12483387450) (lf 972859988790034454) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 79174032212100) (lf 1053954470104891403) (lf 882806693846089776) (lf 79174032212100)) (node (lf 169328347856932) (lf 100061195714612) (lf 169328347856932) (lf 169328347856932)) (node (lf 15034163400) (lf 1103512759985618956) (lf 15034163400) (lf 15034163400)) (node (lf 3219847) (lf 738665108498317320) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 1116978477548339228) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405495) (lf 1116992771199811638) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108474425541) (lf 16443179040) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424567) (lf 7305577262904345001996) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 109963377180726) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 9150593976835685220424) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1126030764498763978) (lf 138002265882666) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3359091) (lf 1071938082556870676) (lf 3359091) (lf 3359091))) (node (node (lf 88859811120685952352403462) (lf 16643981402) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1144040757645852762) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 1103512766159634536) (lf 7986798647) (lf 7986798647)) (node (lf 15704342539) (lf 84665214173210) (lf 15704342539) (lf 15704342539))))) (node (node (node (node (lf 1597573) (lf 9060384820) (lf 130854232637472) (lf 1597573)) (node (lf 1351104630041640972) (lf 1116987273641361452) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15034024080) (lf 1130493675550572552) (lf 15034024080) (lf 15034024080)) (node (lf 9445854497302812360920) (lf 6124985639985762959368) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 81000833945388945089052676) (lf 123154362794074) (lf 972886383511928902) (lf 81000833945388945089052676)) (node (lf 135802505322647) (lf 126450682986548) (lf 135802505322647) (lf 135802505322647)) (node (lf 696349) (lf 1130525562193559572) (lf 696349) (lf 696349)) (node (lf 3162383) (lf 882780298319052808) (lf 3162383) (lf 3162383))) (node (node (lf 3691175955) (lf 1008892084881096732) (lf 3691175955) (lf 3691175955)) (node (lf 106115691421881) (lf 1053944574500307002) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608413863) (lf 134702523777060) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 972854491231813644) (lf 3211591) (lf 3211591))) (node (node (lf 4228112407) (lf 112163071557696) (lf 4228112407) (lf 4228112407)) (node (lf 57729259986953) (lf 6040502356) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485287) (lf 1130531061630828592) (lf 140203773485287) (lf 140203773485287)) (node (lf 3539327) (lf 7305793440084505690132) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630585349) (lf 1035927979182309430) (lf 7305793448880598712356) (lf 4630585349)) (node (lf 7449485359) (lf 9371783753541599313964) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 1103500665089097736) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941693) (lf 828744803935240200) (lf 1941693) (lf 1941693))) (node (node (lf 647215) (lf 1053967664244621323) (lf 647215) (lf 647215)) (node (lf 34638576050203) (lf 8486340043499488362550) (lf 34638576050203) (lf 34638576050203)) (node (lf 139653010940062) (lf 1130507970141470742) (lf 139653010940062) (lf 139653010940062)) (node (lf 3195173) (lf 972878683709308936) (lf 3195173) (lf 3195173))) (node (node (lf 2214764553) (lf 102266124582956) (lf 2214764553) (lf 2214764553)) (node (lf 5033746499) (lf 1053947873035190336) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 1103478676869480486) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408215) (lf 675621310113693716) (lf 3408215) (lf 3408215))) (node (node (lf 2617548835) (lf 136352864600136) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 1035953265466703956) (lf 13490495625) (lf 13490495625)) (node (lf 679987) (lf 1130514569895690302) (lf 679987) (lf 679987)) (node (lf 1035913685531148316) (lf 882787994900365334) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1105927) (lf 109960223162440) (lf 972874282441244714) (lf 1105927)) (node (lf 105564995944592) (lf 1144008871808499756) (lf 105564995944592) (lf 105564995944592)) (node (lf 5973401673) (lf 134699569987596) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099733975230) (lf 8781343808202534502408) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11879456909) (lf 123155772080156) (lf 11879456909) (lf 11879456909)) (node (lf 12953559197) (lf 1026920777310175286) (lf 12953559197) (lf 12953559197)) (node (lf 15369789635) (lf 1130507970409906202) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 8560262102494514708488) (lf 3178801) (lf 3178801))) (node (node (lf 102814874558611) (lf 13690830900) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926090784102505085681668) (lf 1035937872303784008) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925227) (lf 1103512761730449446) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 8781343814799604269076) (lf 3359083) (lf 3359083))) (node (node (lf 125905692565667) (lf 17046683732) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1144037459110920278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 1130534361642156102) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1106004) (lf 882806692101259286) (lf 1106004) (lf 1106004)))) (node (node (node (lf 109960827576454) (lf 6040485899) (lf 1071957878195994672) (lf 109960827576454)) (node (lf 1499191) (lf 1008908577555300404) (lf 1499191) (lf 1499191)) (node (lf 6376087627) (lf 1130488178797658132) (lf 6376087627) (lf 6376087627)) (node (lf 3293443) (lf 7231862342004387381256) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 819740899725983772) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117047) (lf 9371972910223507357750) (lf 140200686117047) (lf 140200686117047)) (node (lf 9003074085041039229124) (lf 138001863180320) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 8559955859918876213260) (lf 3440955) (lf 3440955))) (node (node (lf 103914386186389) (lf 12214550582) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687899719) (lf 9150620998433449492552) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676941) (lf 138003608223786) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 8560027921910960783380) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981061849222) (lf 128657893703776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 9150612004428334268512) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130743) (lf 5682227753418909384712) (lf 16712130743) (lf 16712130743)) (node (lf 17046790270) (lf 891797393312579610) (lf 17046790270) (lf 17046790270)))))))
set_option maxRecDepth 524288 in
private def p29729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18cc317862d0c52462c06381ab001201b46578ced026604e46438c1f00a601da004c1ab018e002467a8cb9027230a4025918780da01da004c6f90012461c0e081a7035606bc0c786330c6208bc0368215231a02343158cbd00c619dc8b48da8a31f01b48c6c28f03f5461e03681fb051e35a235ac7690d6919de12280890c56101c2b08a6d041a1b4433b86a10182036c66a848b1a1934d60179173006618ac0d781ab07d232e46578ca7198e333410a8561091629b2004c6330c6208bc37c8009051e07e43418d35101235a28c0c6330c5e18b431480c7228934d63158629141a34be2c88a14901318b43148205133a165c4cb46838c5618a44a989570b2e2542004c02f22e600cc00e86330c62023411781ef0c5a18ac31482e5061a452c1898315016a02c40c781af03560fac0b583e9001232e465a8cab199a32bc6538cc7047e022406d840d09160854404915a801318cc318822f0c56018c00487c70ac21a0c4c347c7848a02246cb8d2f1a0e379410a80db081a456a341c62d0c5618a42b08953133227d450a82690be60a0c37a86830dfa0b0c2458d35042a366a004ccf11aca33646bf8d7701b608fc04380ef081a122c00446f98c6618c43e386f9045e07b46da916b8c5a18a4190828f061907b60f68d61230e02348c0862d0c5246346d0918f22d60c3c190914f019945ae6c38241011201943168629035e37d48a980c10d4619e4363916104fe45aa8c7d1871a22460406b8c4d009643c28b5d16b0619463637c87c70c6618c4126822ea2f708ec032862d0c5203048ad86a3062a19e418686c704fe07c237cd1870f8e084c3168629044a361c6d08089047245ec0c781af035637d46698d1122a6018c06d80c10d4619e436386f91ac2456c8b0831504fe0c328c5c313061e0a3c19a516fa2de1b0a37cc06d038e1be40fd517ba2f634428c4c78d0d8545ee8c387c7044a01548c086330c5e18b4314830f066a45ec8788c4ca30f1f1c8c18d110c6618c411a91870356334c09c81332311461e3e391830c5a18a48c35189994a313402c9108a30f45ac18751858f1e1aca8c1c6330c6208ca8c0c7c70c6618c43168629018e0c3c12b80e104651c763c6871c8e631acc33ec78f0d4100260aa86b30d6a19dc33e86a10e62030400483d88f8f1f1c6da517f8d6a1da4398517d8c5a05960478164a2af455c0b7808d18f1453e2eb85cb00d601b4153914e8f8f1f1c0348c4d22f634423e3c62d0c521f1c6d08321061e031c12c47c79b0e1f1c10a8d3b042e31e46889177189a45ee8bd81ab22f145ee316862906260a448bcc13919a545de02a917581ba01da8b9c1a7227145c63b486c8a2df1e34345516d8f2a1dda8b5c3211b6945a61fa83e4a2b302441f4514d8d021b2a3e3c62912ae252c3e381af229a37d23e3c62d0c521f1c18747c9809601da3b0c7910ec11f1e6da83150c56254c316893f0f96361c10387c70f92252c0f68629064234446d080db22b6454c1ea91591bea37a425e841307c9459e1488128a2cb1b2c06086810d4d4576316915c83db459468841e583ca00740f65165831e18b40c8819319d2334c8b1c08f22b945860e181f0a2bf13046fa515d81f205a28adc25501821b7c3c6869ea2b318b431480db04aa1b7c37186730cfa1a7c35e80c122a637d425e84c3037605ac8ab816519d1455e0b5816d02de329463c915580a602c28a9c62b081210148a8cddf220237a28a7c62d0c52032c189514d895a25228a5c62d0c5245260638312a28f01b43b8c1c703f501f6034807c8d0f1a1c3b85145866a0c3a8a1c6310ba6171402780510a0945062f38649227f42f430550db80de436a89ec01f0066078a89dc05121ad44e63169123811e05a2860c5e721811be61478db48d131a2437c41cfa2461bea0e6c1cd039e177a88ac2df222944de2f3864aa237446c37d513584f244ce3c191318f221ba2342c7850d0a1c4418c512f849a0c62896c5ff0bc219ac1568622a257072c01a51298be6192a893c70d0de71e5437946eb8dd60c6c3428710a24b1e4c891c7950dcd448609182848ef71dec2e0511f8c5217ec32e511d80b2079a88dc7950f01446634286f705091cf63ca873c85a318b416851178f0e1baa88ac0a70311094e2e985c721a106e612981b90639444e32385af0f261e543b551118cc61882887c5f305d60a0a886c01b00620dc2885c1c921fd4426034910781c601da882c0f50221440e1a483e2a20302441a483e88c4f19a431342d38c5a0b6416950ff8c5a0b4a87ec6290cce43ee16e86408e471c8c3b486ac839707240e585dea1f301bc1c550f7878e01e287ac0f7085918962fe8624a1e700c408c50f180d201da877c069079201ea876c4730c4d43ae2f08626a1d317842fd8622a1cf18a4315862d166943962ae85590bfa188c31785dea1c701a4071807aa1c317ec300855487c702441f150df987a122c62250d581220d0c86a50dd80de0ea486dc3410719436603483b50719435e03480e5077e01e286ac3f307c5434e1708640a1a30b7c32050cf8c1a13c4866c7830ea71e443a950cb8b061902864c5dd0b9e06940d382a4a18f04040c350c5882a0332861c5e70a6614dc29c85872183183485fc649217b1e0485dc7950f2542e60808162a16f17b430750b58b7209da859c24f0b6942c613482e70581) (ReplayFast.packedGroup 6 0x332a911c0592395488615f8152a43f035c0688cf519da46ac62b521d8d1e1a5a90dc2bf041548662528c00a42f18a431681a7061d48562d38da0a427022410551f1a3e20302374c7910dd14846079818ca3e7023c319862d0036016402a91f2a41f0ba418c520d8c8a482e2d38d108f2f1e5c37ec7910df9476e89c80f31a6a476c63e9209827e32aa903c0c704c148164f482672269441e034804d220d480e03783410715480602c8116a3ff1b5c34dc74b0d3546ae04680df044a46aa8fec7850e21073e17481cea3f71e2c4f451f9898612e28fbc6d7002a1d2c33f51f58036012c8f9c18d02cd47c63b486a49a17342c65581451829342e09e813b1835332e6658d0b027231028f7c0c701961f1a8f4c06b01e204b289bc5a719a52c7e315862d164e124458f50e78c5218b4190830c93d3179c30647438f221d0a3c2c7870f0926b635380c0933318ac31689990c522854319862f13d20b9417482ed135a261c19782ad142625b42f3826721ce09e437887170f16183c23689daa1cf18ac08589da8f3b34d466e47418e821d3c3ce49e98c5618b44cc89f50c5228544f485f1095a192c3cb87910dfa44da6f9c13304f12cce1338278965b0fa46df4b2b8c5618b48738b2716662cac5968b2f094e14f46f94acb862a18ac3168acb23d2439a8f6c62b0c5a2b2c58851eb86423372565c6290c562b2c17382ed16a12b2e314862b160e0ba456551e985d62b022d0d18d0a1216828f3c5f10952192a8f2c26704ed478e6df84071b8d47860d383129a6b069469a51df811e18b4079817d02cd477613482ed0585476e09c8135190544de161826712d91e4e3ca8793226d476666c856119c9437e86f8c16a3af08e411d8d3ca383102420291c0a3ab03cc8b951cb838e078a8aac0c70192455263fd1cb18fe31440b68c5498ff05dc0b78c7ea397320c66a817318ad459e03581ab22cd46fe8df91c38c5218ac2d341cf84ce073a8dfc62b237e254a8dad1b5194e064465551bf8df218a42c58956800f09340034d19841a1b3e060867d0da11a0e3c686ce871b1e2c30640078df200242e985cb000e0e3429b91bf0096013c8c1868318b7346462d8c60a37f001c8a5c06923850e3603491c3076a450c00f8069001218b431485d30b9601fc063914b061e0e34156855d0a5d45ee03480e5076a01fa003d1bf0df2001c8de917b2396101c2058d14a3971be400391bd237e45ec06d8c25011219e28bdd1cb22f6101c20591d123a704e466351d18c5644048e7c139198947363158d77220235ca8e5c0891a5d45ee06d86791a5f04e465a467980ca08fc06086a30cf21b1c3158629038646348bd8509101234ba8dfc0070df2002431586290ba6172c8df91b92396341c88085371a061444506858b1421472e032823f0116101c06086a30cf21b1c6788065047e18ac31485611a5e46328e4c62b07ca46ec1f58039013d471e032916103ea14446b951c58efe1b1a68cc21b042e34628dfc069237e470e0728076a37f18cc00d804b009e01348b9918318ae06246768c8319aa05cc10d88cca37b06ac148812e8d1f1dfc347412f80d604ba68ac62b187a440461c40078c5a18a400381ab05220c4a645c5611aa5001e0048d3d001232cc8de86f9238608fc3168629011233bc06d8193191609fc186914b062a001c10a85ad1a2a357468e81391845322e044819323861aac09c81331846322c034804d00ee031c8df51c38c56101c20591c19aa644046a746ab80c603043558124a37f18ac31491bf0982353c6ac91011aa615844fa84ad142946f607480ef237946fe3148447098235620e7c277039e0b0a37dc7950df546f68b98cd6a37718ac048910107ca0fd463651b981b6036460d51b7a26618328dac1930332335262dc21518b51ba637482769bab354c2888dd48d2b1e3c34a51b384fe45828d8c62b19ae3394288910119c546be85d8750a2db17048b68750a35b16245fd51ab80aa02c28d4c08900ca070c8c6820d234f1b148d2c78f0da146568ca86c6a34701948c651a1832205bc060809f233f1a7c3c68692a33b18b431586291662162c597519b80d601e48ccc633009601340c54681880e102c6ea46738d861b2c33986810d161c9400251938d460302002c00500e946463bf8720a31b070c0f95169811a18ac8b45187867e111c1c351818c5213028aec62b080e102c8a2cd972202364a877c561067e122c1ef4d35811e457233bd1011bb1002637c80090cee01b4319862f0c5a18a419a830d061e0a740638cbd19f246440998077009a324a68ec04f21dd1b8604e82550d2a1e3c37047c7809a01da33bd18300da18cc316862b0c520a3c186831303f60c54064818f035e069c01981bd038e06241f48d350cee33d466d8c651a3a35946cd8d9702de122c10c88ec8cef018c8a287c70cee085410b8c5a8f8f018c3e351458c6606246308d1919b233c46bb8d7f043605bc24588ec9a6b06ac0648d35196900260368009038e46340049181228a06ac8c39192a32f18ac31489ad0b1626c28c3c055230d1aae35591958efe1a8a8c9ccbd232330b409c8cf8a28b18cc317862d0c524512372c6810dc9001600283828dbf15844fa4007847e18ac12a915b0dbe001c03180670ce632d466286cf220208348c5c561198d32be043808919b1321e02a81e28013)) (q (ReplayFast.packedGroup 6 0x1c1c4cc8caf19b24764060856122020fa435191b119c60cdc1a1877f19c21c8492a47078e0e33c42068acb031e018404380c10d461dfc390870718ba1a943b4874900e606ac6a58d6b0c8a45942458d76a2cb063c06384b10986131c6b992651af5352e2068acb031e018404380c10d461dfc390870718ba1a943b4874900e606ac2e985cb06f614dc6a58d471aa61316322848b098a12c26a5c51119df18a46b58d770c8a122c5fb4c5d8192018431583cf07d20cdc1a18d6f1a7a45948e64707881a2b2c0c78061010e0304351877f0d8e1c84350878f0e5a1acc34f878d0d2601cc0d580c90c561c1c88083e507d20fac19b834322d233bc62e91c118da05bc8e44c5d810e352c62e803f02de027a8e0c06122e314448c64cef80c233bc6818cff22cb144492a4707810e10340c786cb226e36fc24585610e0d44de314862d0c8a0afc2408b288d9718ac31686cb19f5332e2b08b26959701cc0d586a7000a18ac31680d701a2335467d8d0d1a22315c8b48cf10d97341c15f856109162c9a039c0730d9632d23a5d16503e51b2e03986290c5644dc0398cb304821a9c6669247000a329c043818f00c21b2c663848b0ac232ac06b80c10d421e3c359872d0e0f0f7c008817102a91b2e0028ca7010e063c06480610c5644041f48cc5066e0d0c2888cc307360e0c390877f0d46030406b8caa8d4f01cc0d68cb3035e32fc65585d70b960aac314862b0e0e2b2c9269137199600146538087048e035c0c7806122e21b2c3a586a701820f5420591d1198d45c612386290c5a07c417382eb13391c1e03981ad1966332c0028ca7010e06bc65f82471956035c0c780610c5218ac38381f30a1216ac6698511198a4404663840701821a843c786d1196a0afc2b082109997070c65a4707835a01cc65580d7000a329c0438cb3035e32fc123818f00c21b2c3a586a701821b1c3bf87070da618a43158cb503860afc17882110b3244da039c07323820b9408e800503611de631584070816492a357d245018101ce03992428cf315846b5407382721ab46869261000a3354039800519aa021c0c786290c5633e41908cf501b2482c67a840d0cf233c2356c1af19f50e2e3c887790b8101ce93081390c5218ac316830d04fe01cc124920a80e7018407786ad1a0e122c2028087023a063c065807124a61b2c3a586a70cfe1abc35b80c1024a05548dc80731996111c0b58d03243e0ec40df838b066e0052356c18f0c5644046818447024a33c4356824122e2458234dc09d0d361b2a934c2e912e5470608e80712382332a933c2130415470631491c0a4cb0ec420f5261827233ba926c6290c5a493417382eb1651497e314862d158e2d2c1768b0e961b12b4586525b86820dc292bc059022148262c58b02a3e7070c6b551c1899612e2629c5ab1b4100160d48c53000a47046ac40058c5218ac92f8c8324b60012641c089010a022c3b8cc6122d235da002c0050ee200140d38d35031e0324030862d24ae482409c8cfb24c2320c121803901e603040b3869f02d61e34349809d042608648f98ceca4af034492b5263848608e46c6526198ae477c641525782962664314862b01ae315c8b492571a0d47ce0e391f303c5497e00281a924a14976314862b0806101c6ec8df5246314ac2d552298ac237928e0cd3d18a647040d38d472452052c4cc818f00c218a4315808904860304351877f0e4249746a985612461497662991c1000a0324030862b22020fa46a783370686111c1c0839b1a95470631591c0a4b710342d39152a4b3092c6c352578ac2482a3b8c13919e10bce0658770840704e4688400598a6052c4cc81a9034e34d40c78061196632ac65f8ccd01ae491c65a80890486030434f86a30f1a1dfc345872105e609fc1018cc70ac20014669420381960324030862b22020fa46628033066e0d0c1018cc30a1249561cd838285e734d40d48ccd248e069c65f8c53196632d41218cab01ae063c030808901821a943b487090d461dfc390869f0f1a1a2c0028cd30c8a0bcc18b92551971334628481fc800b0184314862b0b5614ac9068509198a33441cf8004a4ab063c063864505e6492618a8260a41b18a4315851d0b55314e0d481a71a6a063c0308c53241a32ac65f8ccd01ae091c923924901821a8c3bf86c722c232d2929d16119e148360d4920d24a304e4686524f881a454a906d24f18a634d40d385d70b9607bc1558629027248344c45195a32a07d2906c6290c564832927c1a724854936314862d15f20ba455e524b9a0e440468152458d4a31f63b4870898a7491469a81a9199a491c0d38cbf048e32ac06b814b1332063c06480610c5218ac316924901821a7c3c686932496314c01c920918fa03cc0b3816b013e0fac1f28cc7196a158489b524b9a6a32ac8ef813f18f949260448cb4a48f18ac2028409198e44046625245834e0a04921c13919f54786314862d23c119f600a80c10cfa19d236bc74b0dad4906078923ea47b48f4674412d80d604b291fc06b035a04aa91ec2bf1b0d48ee1f48d96a47304240838a7ca46f03c48b3523586620ae2393c70b0e4d48ce0788116a463169c6b0522f93d248b689991e4a33f467c060522b8d420302398c2bf01821cc40a9522981ae33ba913cd65057e3632904c1352411489614783309a17071c8c74ccb9a16) (ReplayFast.packedGroup 6 0x63c030862b01821a843c786b30da2330c8808c531a5633440a9800f01de08448c58cd299a3083c69581af09460afc6684d2b9b4633c2661ccc51ae636f407792208ef31de46884c6d9ade4852262c16b1a0605b40b78c9918da46ac8aa84c51a55083e1078cc324a23332661c20f0c56122c384910123a6341a384c14f239e340a178c16f2375083e039814f193e06f40028caf031e018431581ab0b260afc12180c1041e1a843c786b30da2470c0a9800f0416084410982f11bb237d4880922885e30014657818f00c2030435287690e12053c17980c709162d4432291c105e1327e31591c3249e376492e8db4841f05ac0a781bd0356164c12182bf000a32bc0c780610c56030435086a50f1e1da436887092386330c6ec8df51a1a44040b6816f1bca327c639856122aa084c1074cc38b26090c15f862b09162d4432282f1036a340c88086ca96a318ac8a845938c5636f46e09101091636fa0ded1cd091635fa0a7c005195e063c03091c31b26053c6748cd924160914060414f837a470c315862d029e330c5938593035e35ac6e38b510ac236fa2c9c14f0c5618b46618b270c522ca487791c3000a06c42c586f8829f053c87781bd1b26470c0028caf031e018466185930182487c314862b0362483437c4593a1de06f4179800500e632bc0c786a10f1e1acc0aa80ef0b2632fa661d0ef037a364c8e18005195e063c0308cc30182454c90fc1af242b35ac1228dc6a2a700140d886f9048a34be6978cf0998706f466184a3035e3346356813922a5330e87782f300e600140d8916b19f204e48778d9300e6032c064862b199a122c66383e919a20d0c66150ef837a364c8e18005195e063c030811d0356454c6b58dc7048a0304350878f0e5a2d448778dbe96a300140398caf1b26063c03081bd2386371c6b582450182032c064862b07d233441a18db8829f053c5a8520d848a32d46bf844717aa166c5ec4b5196a206ac179807322d632f667c813919792d460b581bd1b26470c1798005195e063c0308d6b1b8e33ec122816d02de030464a8c670d4246ac8aa878f1a4a084c33a86d116a1482e6c991c300e6001406580c90c56465c1f48cd106863382634c3eb07c913160e09266837b00146578d93031e01848e18d6f01821a943b4874918d2465c0de8d871aee33c46d184c51afd47461cd8074837b470c6349197000a32bc6c9818f00c235bc06086a10f1e1b4415f81bd0416084c8e841bda38631a48cb82bf000a01cc6578d93031e01846b780c10d4a1da438482f3018e032c0de8d6f03f609fc92482eea3a30bcc8e4c0c704b9470618a8258a32f00148bcc99923b233a28b2c56107bd368e0d68d2e926b18a4322848b126935be121925898d3364c8e1800500e632bc0c780cb0192018431583e507d20fcc8b483eb18d2361c6b7824b19a20302634cd93000a01cc657818f0196018412180c119a233846348039234233fa668c6a30efe1c8419b803300c20e6c66883829b27470c20584091bea06b48bc8d10963f45ac6d74593a2d632f2179c2f30b2636340d58b1f19e9164e17986290c56164c8ae92148b2701cc1798d65000a336c15f862b0c5a164c6c991011b2e314c6d08d9f8ac2368a629c6290c5648c21ebc243057e0044009815907ae08422c9c005195e0bcc6b28243031e018406086a30efe1c84064862b0b26367c1cf8c5307060cdc19f923a98a718a431585090a16314a2c9c6a50ed21c2400282f319b601cc0c780cb019248346d08cf50b26366c0d68b1f827232e22c9cd6504860afc314862b0c5a191459482f5091609fc6cb83e9006607ea179c6290c56169c2c98d1100c20014039859300122b2c67d8caf031e2c7c67885610ef20304351877f0e4245941798cd4a2cb1de406480610c56165c683910107d2340c19b834307060e6c67f42f3857e164c0028073195e063c03080c10d4a1da438482f504fe18cc31486310c5a0bcc676822f042a28fa58fc99919e20afc58f4db5a20237926d1c487164d2d466b58005195e0324030862b007a070400a820d066e1584596459380e6032431986290c5e18c431585a700120cc48b28593062e371c6b58da316a200cc0e383e9045e36fc2b0895296a301cc06581fb052604e465f459380e618ac31485a7001218bc319833122ca2b2c00286310c5a2d442c98ce91b0e352c11781c700e6032c0fd8db5052645e22c9c005195e063c030859296a30014657818f00c2371c2c9d15b0c5218ac2c6859316a1459631586290b4e093c8b291971b8d4596127862d1316093c31586290b4e00148cb923c8d031a046ef84031bd1454e6e081ad197d373634f80c09a970c5c15f8a349597498c11e8d6a80e718a431585a700e51a9e6578cd903861d2a039c07303561a9c383c7070492092c6a347079ac2091c6e346a7959601cc0d586a70e0e35846888dc71bea361c0028ce9010e063c030915301821a843c786d10d66031c064862b057e070c105821322ae054c0ab8001091637a41f283eb234245a463c4707959601cc0d586a7000a18ac3838d591b82339c6bf82bf1a96101c20586778cee37926a5cd7f038600146738087031e0324030862b01821a84351878f0efe1b4439082110ac2379488083e91bb20cdc1a1851124aa373262ec31716951c1e2068acb000a063c06480610c56))) (q (q (ReplayFast.packedGroup 6 0xdec17891c30d0112c61eb800519da0f5c03680bd0296001431986290c5618b42588313053a470c37c8d2f01ce0bc4066808d115206242b087bb1a0e05bc63844b189620f5c03680bd000a470c5ec8dd917aa2c7a5ecc70901ce0bc46da4bd58c5a455a58fc6291b0e368c6b5459b8c5218b415f8645165112c605e80050c5218b4258831304fe470c37c8bd50b36130458f46ab8d5603025eac4b107ae0014314862d06260a7405e808700c232d41788245198e03046d386ab9ba61a822cdc0870c5218ac077844717aa2f642cd86aa896302f4043800500c2470c63680c10d421e3c39691551b52021c03083d7238631b4060806d017a001431684b122af0afc4278b50a2ab35ac38482f11b4e36fa258c6a50ed21d24350878f0e5a02f404380051b0e191417884b11aee0cfc24c83d899db066c6764dd9817a00146e0c6290982332e315862d1bb235fc6fa9101057e332c6f24da98d421e3c39680050c52325626080bd010e37d46bf8c951bca369e19f9164963f2c7c6bf411380b6044a452c19b033a37021ebc3d70c5a0014314830f0642453c05e862b114a039c17891c3019a354c37c88a90ac234f2452c3d7017a470c37c862d000a18a41878321229e18ac4528da72202039c6d480cd115215846b448a587ae18b40028629061e0c848a780bd0ba6172c1bd91c30df214dc28888a516a133e600286290c5a0c3c1908cf8a1df46540604dc7848245821ebc3d701ce02f4002862b23861c246818dbd00de44046dacdbf019a34ae31586791151340e3848d47115f174c2e586290c560dec69543d7817a001431483d7098218ac8e1924f1bea102c2038db51b8d0f5e59880bd000a18a48e183d71ab2358432280e7115e22cc06643d78336021c03091c30e0e030405e86290c5618b4681837b22020f5c8aa82bf164e43bc59451559afe01bc05e80050c52368e32288b316a3039c066493582de24d21ebc19b010e018406086a10f1e1cb436886b3017a18b46c38b5101ce0afc0e183d707b2213c0ab820b07d6026c0b58213016e31e2681c707017a174c2e586290c5614dc6e38d030d421e3c36886b3033602f40438d8701ce0afc6d18156a2a719146bf51518e3e374e3c7872c87cb02441f24dc78ba6172c314862b1bb2377c29b8645235a2fda6bdc06101821a7c3c6868b00ea000c3a54d6f9a8e340c3844d2b8a6e340e2888bf70b162fd267fd1c30e1133b60a586290c5a06448da8cfb053a0c4a668c62b22b132fe314862b0c5a46742c88b34997b08fc1248d4099570a0464fc5611581321e18b8b10817b02f4598c00523012c5e26584bc890308f41238d40817b18ac8e18481166244046ec8c87017a32546e08b17163f37d458f82450816021c03081c30a221d2a64ac0bd010e066c64a40bd81a202f264acdf5048a18ac8808dd90816024403080c10d3e1e343498c951b3645a43478c72992b00141784c87890235fa634c50b165d31566ac8df50ba6172c315862d1bb214dc629c511165d2cc624084871bc92c7e6ac8b1f00112c5e0c88d0c8d1f085c634868e85e3024431580e705e20fa2384c6f91b8d1b2e0308ddf1ba600fc8e8468f80720282262cde90ba6172c314862d0a6e375459843d18d1e1b4a039c07301810bce10b8d4a85e3009c066414f842a46fa039c6a30d1e01d2002c6290c5600140a780d100e631548b485a7232d080e3148d6b196a35fc6c384470c8a2f6205ed16918e501ce0a780d901ae01cc67a80bd22d633e205ec14f01ae034462b91691a0e33c48e18d110ac218ac3168cfb017a0afc19d8b2719fe0f441fd8b16817b053c06b80d118ae45a4683807319e2470c688856101b233d405e8005195e33ec36582bf1a1a06b465580ef040633b40e38225190d080e030803d038247dc108414f80e60014315814f0406338c8808c53232d083e6698dc701de0afc0ac4203841e053c0028073195e063c03086290c5618b464a81af035a33448e182f10e12440469582f30d661e3c350820301810bce0aa815701de0afc65f42f1a38632540d681af041e053c314862b0c5a327c17982f12202080e6b791e3057e2ca4593859904050bc668182f10d010bce64f91c300e6053c64a81af19a206b410782f3000a32bc0c780c700c218ac06086a10f1e1acc368872d1b4613148808cbd01de056415f9242997b32fc66383d722c913166de82bf0989327e6958c9580e632548e1814f19a21be412282f322d635a264ad1c300e60bcc0a78c9f041e0014657818f00c2030464a916b035632f264ac6a50ed21d24350878f0e5a1b443598caf031e031c3158c9502ae05540088419057e36f46e3910122ca36fa20cc6a50ed21d24350878f0e5a35ac6b991cd19e235fc6c383d90c8a0fac25884c3098e35ec1d88418992b063c06380c90c5605ac6c98da322a236f467d910102da05bc6df8c9518ce158402983dd07d602ca8a8c6290c5618b415f84c516522c9c88090ef8c8a48a26d1cd111b8e455c15f821302b2003c1054d939ad633c46bf8d870c8a06dc25846a98d520302661cccd0916331a3bccdf509162d42107c14f00e618ac10781af035a334466187092202314c6b781390ef135be6698407198d1c260d6870899a3334412182451b7a314c6e34cd19ad635cc6298d6e9987125410781ad035e053c0028073195e) (ReplayFast.packedGroup 6 0x30406987c918c104a602580e300d601ea008c62909821a943b487490d421e3c3598d87080e001461280e31a7a35ac6bf848b1b260554094801108310206028808082d3012c8ba40bd817a090c1208d46817b19dc6b540b7891636ba002c6290c5a001405e82f1016e0c4c14e816907ba46d20b4c0b70d4e02f205bc0050c5618b436f809107d202dc66c8169016e18ac36f9101079e02f44cc85d30b96470c37c8537236220244a8916923050bc605e867305e2168434086a7a3860022340c6c7000a19cc05e82f10d021682178c00505e222ba2d0c67301220014315862d07d219cc0b4862b220202f405b806119ae338c66d823b0b421be420585110d4d19ce05e8673000a18a43168313051e0c3c319862f0d860cd4363c00507b91b0e05e8673000a1a06314862d06260a3c05b8cdc8ce702f42eb85cb0ce61a0469a88af0d47485c8f08321054d1a0606b80b719a919ce05e80050bae172c314862d0ce60c3c18986a31a6a0a9c19086811a5d1a8e31680bd000a18a418780b719ae08ec8f58cda8ce719cc00291da8ce702f417280b719ca335c339840719fd19ce05b8ce5011602f400280610c5218b406086a319b21dfc36391b3062505a605e80b7000a175c2e586290c5a0c3c18983210f3a0a9a05ec0b7000a18ac31680bd19be023c0b48031165a02dc05e89991ad6158467f40bd909602dc00286290dbe19cc036884f238602f43159101012202dc002862d0d860fa467146c38c560244002862d0d860fa405b800500c218a466d8ca7195e33a406c840b01821a8c3bf872119a20cdc1a18ce107360e0422384c119cd1b0e0028cd1006204aa339c0b7000a18a405e862b0dbe440404880b7000a18b43398ce31a6a05a40798b288ce7212c36f862b01220014316867307d305a401883e88ce712042d083cf016e01846748cdb19ae46c420580d919a20d0c670839b1af619cc00581f28b4318ac88080b7000a01843148cd100620d0c89c8ce119b6338c66b8cd9007e0e6c06c80750d161e3436185a08e5b13046f240bd898202f236fd1c30e5a18b4047800502d203cc69a80b713322b2c3658bf50ac21b7a5fac13519191b2e3658cd297ab365c6b285611b412cc64a0893f05d2255a594ccc5026a3262565ccc7026a326a457c0d701b233d2427d26315963592425d1c3000a212c1eec6330c5a0f72425c0b71332001467482f123b11cb605b91788dbf04d465246cb8ac232d2347cd870a2234f233bc2471a790f76047917d02d2008c07980cd01be06321ebc71d0d1502f60cf81a3199a34d467340b7816e035c06c8cf5017a02dc06b8cf8817b0f5c05e80b701a2470c31583dd18ce1c248b486df1b7d16666a387090ba6172c31585371b7a14445fa44b18eea1c5c38a831c87bb18b405e84b107af02dc06b8cf08253174c2e5862906f6144429b915317ed02de05e8129016d082e18b8b0e8407493492f40b7816e0f5c05e80052386493c101820b0816101c8c0820f8c5619da105c6330c5e1c241988d11062e2692101d15d1b4102de05e80b70253470c37c86290c5627e42c589f4816f16641eb80bd010e0014030862b115e2b2c06086a10f1e1acc368872d238604a410782030e1236f48808dbf1a5615848b283dd0022004c1f58155041a05ac109821718ce038405b4203959622bc043862d057e213c0ac8157001e03ac0b5820b0426085c10a82030b363702107c129238622bc04380610b320f5c56580c10d421e3c396869f0f1a1a4c05e862b041e1c246d38dbf012245a43478c66841f04a48e188af010e01842cc83d715960304350878f0e5a1b4435980bd000a18a431682bf109e05640ab800f01d605ac1058213042e0854101859b1929080e6528c791a7601646364129a38616640948d871ad2080c6b9820f0b5a360a107c06d0766147c1c84203825235ac8e183d7017a0014319862f04064934198925e840718a414984c1040504a64578599017a021c030862b23861c1c06086a10d461e3c3bf86b30da21cb436386cb166204a46de8d470e1244046df918d22ca142419d90dd1b7104a605e8707115e021c315862d057e2c9c0ac800f0416085c8dd812919163582094c8af010e02f415f815901d218b44258629165200140309161231a09fc2c88129041d2cc66b586cb238616641eb80bd0c6618a43178d871662332c322833118ba33c2365c8af010e01848e1870701821a8c3bf86c70d421e3c36886b30d3e1e34345859906f62f5436582bf1a8e45c438446cb8b96174c29b80bd010e18a4315862d164e2ca4427815902ae2c9400780eb02d6165c1058ca50d96084c10b805b18f231b607080b097ab172c8e185d306f614dc05e86290c5635bc69e80bd2386172c2e9837b0a6e22bc04380610e0e0304351877f0d8e0dec314862d1b0e471c2888b2505da2fda457c19b032233ea2ccc3d7017a18ac2cc8c6d1b4222bc5ea86df1ac922be0048d41115e3682636c59905ca161c67f459987ae36340cd85991ac92f6615f828115792f563159144963f19142888bf68b33021c03083d724c60304350878f0d6602f4002862d244e212c0ac80e901de1662459c707197a07b2340d1d7048235022ccc12b197112c615f899287af02f400286290c560f5c03684b10d02470c58f870901ce0334459859911512c7e9278dd88d03)) (q (ReplayFast.packedGroup 6 0x8cc3168da11a22316c6a540c1838e079a03cc0e50c5e18cc198884f00da35946c38cf1062e01e41da82f119e218cc0c483e918c101e66b28cf1062e164c6bf80db080e066c65786291ae6019c060869f0f1a1ae4107808d00f212e2107cd6519e2019c18b85931afe18cc314818923f2083a2c9c6290916164a340c0c7098119ce318862b0c5a0134025919900a231fc200890b121a0f4c48343dd800a30a48e183dc8b43168400880050ce630c22d0c5a1000a30f433980108b43470c0088673000a18ac3168c4d0b42309233cc405080e37d233bc6cf042119ce31981bd01c601b4318825d0f9208d20dec04f2211004605e81bd002236fc0438cfb0322470c8f18d8d19f6036c6a3806504760304350878f0da21c246b5823b000a30c403481c30ac2083410a82171a4a45dc63344c78b5a3712240c069009e01ea179caf30a762bc20ded1c30022120431985d70b9618a4317833105e606f46a98d971bd2341c032831701b6131c6f281ad0556331c8f682810b162b320dec2f3002206f40d685d70b960aac31786330662121c101459b8c5618b45878b11091616662b08df4898f001461e80691a0e37a40cd80870c6618a4316924f0c8a03045a58b130d3e05443c689150d7246640c481bb01ba131c87b8de280f3130c06e804b00d206ec0b580b3081e01e22c9c645169513163e38c7e87d305bc243891087bb0014315862d189a309460d8561057e321a1eac3b500f50bce00882f31aee0afc6cb86330c5218bc1988d07062e13043168b0f0c522c4c5868de485e718a426081bc841f066c043862b1aca3184678816f01aa0c5c0dd891312221af41ea91f084171a9406041bd8c5e18cc0088331037a06c431986310c5a08cc0c4820b057e083c1ee848b1a1a0bcc63943dd8c5a2c3c51c8317042e315a107c62d19ea31946cd816f0916242a105cd6518c233c46bf816f062e122c48841bd800a18b46128c291836437c15f820a8363012c03491748023004405ed1c322f100460de8d6b037a470c8f187090e0e00446a391f31b7e001461880bd031e031c0658561041e06c435683b505e201940028c31010e319c06980c10d421e3c368807b041a013c10c8d24841f031c0d68592837b06f405e800522f630f20dec0110bae172c10782ab238602f406380cb037a0ed417885d70b960aac0de86330c5618b40c483dd057e0fa42b0890d23de31fa1f4c62d1ac2344463c8cd3050205bc47d43dd9a7a318465a8cf1050205bc2438900841f470c05e837b0022031c0d6820f076a466c1f4804b07b90fa606380cb00f50f7631683dd057e0fa4665859b12161a0468843e98c5618b424587791a1a31cc2b0816f12190f766c38c6119e224d46bf420f800a313486f8c450b36309205ec011238602f46df87090cf2172c6a391c30e1236f428880051862174c29b86330c5618b42cc8b2f02a224e48f78186817b172c00891c30ba614dc2eb86290c5602f46a98de91baa19cc8e18de9035a379432284c5057e35da05ec0112386172c06380cb0bae02f415586770b96174c29b862b0c5a06f410783dd07d2353c69e8d5d057e158463446778b96174c29b80050c5a31346b08cd31bbe0f741408df90a1e48f455f46738556331c14092091601168615f8d9e87d30a0434782bf1969083e315862d041e0afc64f41bd800a309415f85a0817b00448e180cb035a06f41f480bd1afd06f62e585d30a6e00143148c23189a30e486f8b1f188904a68cf80a0802300448e1917923022292008c0050c5200448e19179037a04a43398c311b7e1c2407185610982164e0028c3106f601bc3158593076a01ec026804b233231fc49846738bae172c15586290c5a0afc33b8d53198e37a41408673158519de15f85d70b960aac315862d0cee1a9c59386cb0ac20a046b046a78cee18a4260848b19860a046ac4677857e18a4315862d157a2b04245856122bd04a60de91c322f2172c00285d30c5618b429b8129186236fc6a38dbd0e1201a407185110ac219dc2cc41298b96470c2e98537037a45e42eb8011055618b415f81291aa6331c6f48dd505022afa094c1bd238645e4008918102511a3e315862d0502331466986cb18a51686002862b0c5a308c60a8cab189904a6094806907d106f68e191790bae172c00882ab0c5235ac6bb8d3d196a361c140820f06f613040de42f1809601ea0dec6291afe06f43228af8841f174c2e58d730a6e1a3c2438af28253175c2e582ab000a18b46118c151862437c5ec40118022470c8bc85a123020dec17880e30c56083c6df8cfb0b261c242b083b5233604a4498816f18cd083e8c0837b22f21a9c3599137041d1ace15f862b0c5a367a353c2bf23020dec071862d1a221de41da919b0252242c340c16f18f116862e585d30a6e0bc4071806b0c5618b42d08dbf1a8e36f43848d030a22158433bcb2f02a224e48cc80768b4318a415f85a11bd21314339c6450e591686035862909820fa615f86290c5618b41f48561166a191462a43e98b96174c29b80e31bbe37d424583dd07d110662b08cbe87d318b415f859b164a35842878df887bb0f242ac914300f50bc6002862b0c5a30c461e8c4d057e1584593918121bd02f66c385d30b9635cc29b868f19dd00466bb91c31b0e101c69e8065000a30940718cd900d602f46578cf10022) (ReplayFast.packedGroup 6 0x177a1a6c28d052e0d2e1a6834b0bbd1cc604482430e6119de0448243057e19da59ac34706e12cbe1e3841e8463089c1184b2d81ce0982595c3270c812ca613f812e964f15ec2ba4b25a24e0c6258fd167003643c2589c4dd09fd2c46187831105b62c02586c1af06152c0613590fe959b0be40664acb835e2d42360c1c1041a1b040ee4ac38b52169c560c4e30ae92afe19c8380927306ac03580cc926b04ac01890f892630d1c1ba491589ba15d2489c1ab0efd243632c85a8920f00bc08b478f84321e3a480c267058123ee210880891df00cc0f448af84ee44c4452c70f063108ae11582290c810c8e1918640909f09fc158484b804a078a404c67f0dcd1d7602790f084a309443ae423187fa02d2116c2310c7e08b23e4c57b0c811f1e1b4857f04a613fa3cec1ab025d1e5607083fb01691e462be82328f1f010c0e0809d23fe08321e8c3d100e90d1e1a383450bbd194e32983108da7198c87446c18d821b4a3c6c04d21e11e1e07891ef02551b8606a804304361b823bfc0f102551df610983328ef718742ad46d580a648ca154d1a50e090a8615085d105510bbe36a8c7d05dd1de600f90f28dc3021437040c1810a0302094c08502511d2e032874a8eef0194877477381a646823b4c08924351d9620291868ebf01bc5a8475d848246a23adc00521bd1d5e02c81e28eab1784876407580c201d20a9c08702a507c603281f081430214050420d811208320aac08702a905660438158870b019c1c2438380ce0e0a04ec08501390f6e04583da8703019c1c0438780ce0e1a0abc08702ad07de03281f683e701940f941f580ca07d2092c06302490f6604583d8813f021404f40a3810a028a108c08904210f7e04583de8e9f01ac3e3474d8f0e1dea37bc7870ded1d263c387548db71e4436d46c18efe1b02395c78d1b9919c63c686708e2f1e3439547158e2e1c52381c7170e051bc638b86f08e731d3c39c47358ee61d92399c7730eb91ca63b987288e5b1dcc3ab467f8f2a19fa390c7950ebd1c6e3ca875a8e171c2c3a647198e161c6a215c76908551af63b486bc8ceb1e3c33a47098f1e1c6235fc78f0d7d17063be85c08cff1ddc2e0442b8e6a10aa00ac67f002919ee33d80148ceb19d400a46718ce20052383c0651b8d1b7e2f091108c4f178431346258bc21892368c059220902e604680b8816b023405a45018bc614020fdc06d03f50f9e04883e68ae318ac2b841ff80da07fa0fec06d03f9080603682008cc318a4330465d8c521972167c62d059d196e314865a8cbf18a432f461f8bc2187a2bac62b0ae904c6035813080ff01a403f40b3811a02ca058c08d016104ae035812a89ff178c27f45078bc6141a281c5e30a0514162f185048ae718ac2b945778c5615da2b7c62b0add01ee034807a8c43178431046238bc2188a16ac62d05a90b3631682cc8d9f023c85c4163811e058a0b0c08f02c1059e0478166871f01bc1c7439180de0e4205bc3cf016d1b2e0028d148d8f0d2487c46c3809e438a35cc0e51a391ace0028c4c8d5f001462246ad800a3102353c00518791a960028c388d47001461a46a1800a30a234fc00518491a6e0028c228d1f001460f4673800a306a317c005182916860028c108b33001460644c7800a305a262c005186112ae0028c4887bb199432043d58afe19021c9c3fb08350cce11e80db062e0952195c66d05ba432a0f6c4ad09561abc17a416980de0e4a05ec3330c720caa05bc0110bae172c05b8d350d4502de0b480b70c5627d205bc16913320044314862d017a02da0b4c0bd0022439c314862b1ad215842d381ec816f0c4c0d790e7016d02f61ee80110b96175c1ea82a7035605a405e9181133218cc0c480e3229e18ac3e38c7f016e24c20b4c011229e05a205ec0110b96175c1ea82a70356460405e801107ba0f548a785990c66062407184c7091613143dd44c78c5218ac2d384c68b371c2c399459980220f742e585d707aa0a9c0d5914f01c603321eec3e907ab004431686290642481c18740c1847603548b082170d3501de04280d50436010c04e4011802200141ee8011000a0f54060862f0c660cc400880771a6a00146148c1518360c5c2cc8133182116660028c25185218cc31891df01e630341199139042e290c0d4847f18890f7603b8c3087ab30f403bc59907ba01a4319807722ea031c1ea459981e647bc89c4593846a037c13044c78b3235fa20cc03106ed0fa60028c2c81830044060910907bb013404786330c5a47d21eac18d22f9083e0318065196503060a58999000a30f48e18c4d0ac23092008c011017901e601983768023004403680050c6618c431585a100f230c46df8d8d1ad6470c384856101ca030403d804d009e012c8cc822f18b631fc47740c18e1236340028c310792131a03cc62f0c66168419886290c5618b403c8d971a0e35dc18b82bf16262c448e1858b1bd101e631786330b420cc4008806d07ba470c0728079057e19cc1ea80110b4218bc319833107ba470c03c82bf0ce6030404683dd057e19cc072806d0c6617142e985cb0c5218c486b807b07920f1c29684ff041e0bc411780b5081e12e2178c1c703d1083e2e5862f0b8a187c15f859b099e2cac5ea8561062e3442060c6330c6208cc15f80e500da17142e985cb21ae01ec1e4852d09fe030420c86330c62)))) (q (q (q (ReplayFast.packedGroup 6 0x1e028a9c4db0a0145462ae855b09b614128a7c0c50aba160412e4773810e1dca8a2c2df0571450e26984eea26f13f46124535a26209f2298c5350b9a14c27ffc027002e178c1ba8c969e3b3f7c09c901482ff008c00b817f02313c6e27e8f1c9e273c4c7ff81731e353c4e0bb816d1e2544ce037806b1f8204d47b651278bce191a890c6e90f05393e6ff8e1d1bf605bc70d4dff9bfe38040b98e4e9bff05dc0b68dfea233075c27a46eb8dd62cca36fc5fb0dbd0d861b087090d1943be1bf8f92824301ac03490ee823f048408f867ca22317fc1568d9a915f0994457510598fe43ee6a98276a1ef3afc09d8e3ea1df43b48778e2500d601a4879c1331c7d43be03590ed00d2399a876d0ed027204fc7a450ed9ece04d47dd50e98046005c08b501b8272406a7b9c13502723dca608c533182214d2626c62d1899438e2c88646a1bf0c6438a879ea1af0b8464550cba26209e285cc50f1c3d421617d908385ae0cc2835c06d00d60c1413582aa9fef01bc03580691fc23aec09c90169eaf01bc0368f289e8b1fbc79ec4970fbd3ca626d85329e3b005c01281e89e2b031420f47358c7a1cd2786c23b0e9537a616c82ce9997069409546b786720e5c1c04699870602fc0f94153809637a2007c3f706860f8a001c1cd03f5000615f82170006054c000800f1995000e35b86b50dae1a643b48003013939be16d86409c23122c0ac4ccb8472332a6fcc3510bbd07de12081f69beb016c1bb4de981ba01ea128c08b0ac2070c128874a9bcb0b840c48c8d831a03cc89148f58e421b9a40fc2d719191ece3d98107021624823d9c8f502122a723d3c81f0f4e042c3d9481f8212041c40f4de38f061d4c2774dd98c5a0b5c3204dd58c02196a6e6c5e90c15371e33690fa8e6f05a41e644f3809a01f21bcc35b06f210ec2dd85bf09e6354c13c43798e6e1cec39686f106f137161ad8dc189aa13ba688c60305fe34426dfc5451b7e1cb427885b70b7a1834899827a9b7f1bb43c4827b0b7218326dec5e70c15364e26d8d9298db140427f805d18d931a688b874918d209e26dcc58909ae158a6dac2e10b0602bc1194daf86ca0dac01a4419803610626d4c2eb06352b060488ac09b4f0cb412685b09b473a24827839b20a136863a4876e9b3f17f46cdc66b0c41365e8348f3b042e41f26c9c54f09fd3636172865c905b20b408687c29b0f086c7944d83805607ea6bfd0bb0c9135ae0488915011a00b400c857b1ad535ee2d485769aef161c3244d739ece3d640b78ef09adf44c45994d6b8802103c1ba4d6984f23596378878b0c1d35862f185810c8135762a285ed219d35662788d538e5a1bb26a7c265020e09e26a5c26504f1351e046808f0315350617690c09a7b15143f84d0d8f9e075c3f8487d89aa13c2411cd0d104605bc0b98f62904734340468eed02da3c52142c2850f770b7c3d5c08d00520064047811703150a163d482850f56127c41b47a98f52042408388228f531ea408587b6850b0a1424f84910f750a160148019022234540478849104609a413c86e70de621f42fc8123050a3d1415f8f3c9a5f17e48904d2b8de21cea692c08d0052006404781170309347600c802b03c53456064802902613446333865e98470b740468019005643f439acc2304691c0639a87009a1b02340478f0d1fee05dc7ab4d0781860982391c4030e45340e88c879899ff1d343cc4cfb8186097267cc9d713820d644da44498b6e16ec2244cf5811208e44d64cf1838e07f2059cc7105c202ca677c4bf018e1072676c403067e0e1c8a883de99d3039c20e4ce781aa036c7004ce58bde19223c9c7930f01338e2a284f519c343343064cdf89aa13ca66ec05d1261336e04790fe99b330e42b24cd78b623356343878899a70abc3114ccd89160f62665c217013a47fc9094cc78ac20f6a662c57b0ae1330e07f9122997f017401a4cbd838208649094cb98c0a177a054c25705ba160c0548232996b14142bf8581017132ce11c81c1042a0832655c40b0a160e0a653c1a501f204c2652c2e50599327e1138c9b81be02d264cd1170e213256102858b20d5323617b826b0599322e057818c990f25bc2a2896895972b2c19a4c7f89a613c208dc66b0c81045608d801b022931f62c5864898f3038420e4c738e921d8a1bcc27b0b7a13ca1b7c36f003e0de2638c0e1016931b61a1837098d316f42774c67895a12322ecc26505d60a121a2c5d90a0213fc02e834506e11b6639086d88dff1bfc88b8b328acf162c2b3456f89ba15ba632c4e1006931862f3860e98bb1e0c3074c578bc60f5262ac4e109be00d2629c08b0112159a626c2d90c8131268fe831a843b093c10e4c45884a1232620c267058930f60458089186930e63c28762986b13542b4472584d20bb4163400b80ca1c948c8914d2326002c0f94c318036078a616d11505be033404681888e670d041d590f88b831ccc2e04c2980ae02ca17ac2bf05e9309602c81e88e470cfc1cf838307af0f5c03a412580c6111c3b287230249308e2f181e8983f307c84383a12105307e1cd839d2109306e60d8e6f01a23c7260dc0d701a6384260bc1a501f2058260ac5830801304627185a6922b15e448a4c0d80a6045a5fbc3c700fd0d361d8812d069a43e25fac1ab02551dee1e2877a97b3039c12e4bd5807a01d2293c5210a4e) (ReplayFast.packedGroup 6 0x8c7df8fb71f8e3f141c9861d0fde3c6c0ce81a31e063ee47da8faf1f7a0b240b0816b03e101061cf839b0076132c035839500da017c09f8fbf1f6e3f1c7e283930fde10247818fb9010a034411d922b0d2a1afc78d8fb5037e086c259810703b5005e265806b00d21c2c31786e102fe04641ca8c131c6a392c0f38223111e005c42580411bf9005e204806b00d2031400b8393016602c472183eb07ea38cc19c8e4701d605b424583d922fe0552020c06b00d21c2c3178c1302fe1b84111888f0996392c0f384091c6a04641ca804101a605dc4158e4d070e0b843d3438780d21c2c035806d1c7205fc2878409182618bc37080c5087e38dc44883871c7920ae034806b00da38e402f87ef1c7a08ec91586950966027471b8213087d088e1ca863f22ba088a385c119026a20ac38581190dc205fc0998f5900d2187470a83991cd520ae38586e11f060e5438586e102fe04645958135004e005c1ba882b1eae185c23d482b80da01a470a882b0a1e398a415c885021620aa70ac0691ce52cae0998118912306fc786486f899612ea427c1e30a09212e042808900d2381c043808b018a01a400b80b101660fd472e47efa2ae031430e8b2d229e107c2ae825d0bc6371a3f5c42d0bbd1c2e385813502311c2e08c813700d204640998e708dc304640818120872703141c941f1837e08ec37084b3062a1a5c8e2884f03e112ce10d809c863b093c18e4181874637220bfc11902fe12cc08191328163032c0628023002e06048ba80b0896705fc09f8118887f005c425438786520962114c089038619d20bfc06900de01ac7228119026639b208cc395018a107c3f5811900d243a470e41199c3e130c3f5817f087e1fbc1ca806f00d2065c08c83e91856389475d8eb908120ce41c384b31c1608a40c19164896701a402f808501a61aa41208e9a870f01a40378ebb00d638fc22384090e4e1c2c1c384b30a12144432185a91d8904663f5806f00d204648748e2a8453133432080c507fa106a08cc7ef087e05fc3f5886f02320e54035806921d238a470c8399088e38c41148f4290df1fbc43d843f02fe1fac08c886f111f1334320487b8946032c0358069004e008c3178cd12272111c3ad888e90df01a40118017022e303a412c611100f33542d7422980d2178430e86691da612ac43d835b06ae22441ea886e84470e5403580690c5e304c72183991c9a133430e8b2a823301ac03482230232386472691650c3a4512111c069073243a47144119888e01a40128807045220947188e15044604647548eb4904b18f4319863f002e009430e81e31b8e0ae2114c017004a08a40f14807888e18fc1ca8f4b0c7e01a47188e850a0e0464403882503ae224270fc7eb00da01a48748e1e96573d0c32047eb96563dcc037806b21d21faa7b9c06f21d23db27a5c61d22a13d0e0628f728143086c0504f4189b613fa62dc7890c212cae1cd817f00d643a47a581391ed505fe1ca8027002e0dc40118017022e05fa0f3c06b00d2065c0d08e3482ff10fc0bf87ef18b638bc8c080690b420fac204839522be01ac8ae83fb099a3b8c79f8641032e079c1938f4683cf01ac0348e1901a200e41cf8f5300da3d0c02f8017004a08ec1be812903ce3d02194c3291655079e10984fd03cd3e0e30e8f59872a11ea7a6c20521613cf62c885129e2b16441758ce498b743a40378c5b1ed93b5e16d816298b701a40378e2b00d61fae09c8f4c82ff3fdc0908395004e005c1b883f322ba01a41f4915f087e1fbc0358f15099a316c320844702fe3f8c7d8848b0fd5316e43d8491111d22762458f5890af215c75d83a1212d215e1ce83971d711f962f5860e887f3cf43f78395018a01ac02f80250fca10fc717889d07360e7c1ce885718b63d3c7ed8fef1fea036489b8fcd08363f0c01e83eb07f6065c1be8f0a98b71fbc8c0889c90af128c062806d00d63e0c7e9905920b63e842238856913b1f94037806b113a3fcc0a28fc090af215c20d489d8fca01bc09e8139204d226689a860c887f1f9403787ef00d610fc84f91811fc910fe03787ef00d60e7421f8fe08fcb1fbc03780690fca3b5c03591811c911f963f7806f00d601a444c8e45087f10fc3f24899887a1f9242bc069004a457c8ae913707f608dc40388570c82316c35048578a72186c33686651132215c44e90b319aa27a27d0c639099d3cf61ca80c500de01a48ab90e91e7a38ac6078e2d072e461c7144f3da1d2455c1ca80c51e7a0e6c1ce8fff1f42461e78a8b2d22ba371c12e4f3d80de01ac79e8f4ca303111c3f2517d83861d2a08cc023002e046265ec241197945ee0eb827d1aa613d28bcc2412345088e1118756a2bb03148ae51778f2627a28bac2d902c13aa67548217100d45c61cb8eb086fb08ec0df821b025202841be8697238a07ca8b5c30b1d8d0c9e1938b2ca2cb008c00b811082330b8408c51618bf6187a8afc027002e178c1ba515d87f2106a0a7c14f0d3d455e0368069004e3344835c0b70d4d3e9e301906a8893112428947efa1d21fba6b2cd6516653dce20d857f0ab93d463c191311a951fbe034806f0fde38ac7d3806b1e9a38bc2658f3d827a3e92717c3951e291fbe79e87ef1c5e0e747a8806b09963d3c09c8f709ea301ac7b98f509c5f01a47178f4500d201ac70c8e1d0276132c71651558cfe)) (q (ReplayFast.packedGroup 6 0x193e8fe82db2452174432782cc8c0f47f42bf923d1fc219bc42792430156207c30392290046045c15a8120a45315fc9219229011a02ac913924a9607179c2f685e9160548f62bf884f2479492609582a0a47b15fc92180a7083d48a616d85dd249210b2427c033003e137c42744bb8bf648a491e84baa4a3135c2c48564a49b023c168524b85b6491401a924982be43fa923c2db1b7d4916138827300693f8e1e98fe2a4874564200523d8352482291dc66319a548c631b865ca453199c17d865ea44f178c316827109c2177a910c58b224d33962cb8ca519c9487e86f864896fb12b45be521ba2ca13fa90bc58b0f061e043b090bb0ace11fc893521599ae27a2906c5910a8216ba905d0f90a6548260d782d0a24b2b6c127912522e93f862bf8fe0a3fb178c2bf8e6e970f2eac2498b86a3f3162c40389e8a3ef09ac16d82cca3eb162c2f886489f3b329418c46dd9f3a1b728f9c58b0ac616dc32451f184d60c141674dbf84d60c141664ce383ae338c21c8dbea3df161c2d851ed892e123c5d851eb97d62ee20bfc62d006a09c40bf51d78bce475a8f1d1310e7d47861a183e6a28b198c8a24b078bce17b458351df969229b45f88af523b7093c8ecc1d7115d475e4f486e9a19e1e0c2de86e899c7075c2a28ce32232474e2dc90faa22f129c88b51d183ae2532537ca6f227e2bda8e7c1d712a9473625684a717b9471e0eb894aa38b016c1b951c1a2fe337a6accd5904f946ee5da8493172146ce2f0862d04d617fc2ef51b18ba214ca8d6cadb091e2b728d4ca53091e29528d1c42514a1247e0eb89d6923b24742478495123d24765d5849b12391a16342860ca34309ac16a519f83ae0bac4574ce199c237028cec425174d466e2108bd69283075c4a0492f893e24ba5cbc491093a2e5a548c491093a2a428ccc10b1b892fae248849717d524be2488497125d465e0fd85329cdf18b47374b9d892212745ce519584ca0e2c62e4bdb895a2f6a8c6c491092e2aaa5cac491093a125c5ca518b8922125c5f751878b86171c29648f591ea09da47dc26511f53196283850106da3192897c2e5225d46066fc8ae2a2ff354c13e5175a1be416a8b2c5db21fd458623b861e96d311542348b68a2bf135413285f31bf21bb4373872d0cfe10bc66f515d83ae447e88f90b6a2af183c3c187532262337c21c827ca29f329432451458bf6196a89fc1d71bf3099413b434f869e37e289bc2d704d60bdc16751359aa609ea7bbc2e506313d7e7af8f7702de3c02899c3050c06197a894c34907cd301e603865ea24b2b6c1758bb4a243108c2108bd0a23f09948904c738a8e31ca6e2cdc50c1d445e2548bd0a20b0b7408d50e98ec61d246e0437d81aa0df271fc6631c7d3c6e1758f1aa1c700c400f81168823104406650ad821609e284ac5e10cd21902390c7210ed5416e2f982eb0c914166081814b0315017e26b85e900bd3ffe17489e92236240275aceb50f3137362a08dcc9fef44943244fef8a96182a7f0c3691b253f4e89086109f8b15142d84fa18a9a136c7d04f418a9a3d027e1c7611f7f1db42d74fb18bde438a7d0c5fd0a593e7688b827c9b8b14d43c14c7389aa31cc6e24f83895a42527b9c01f03d13d662e186408237178408d4c7398e615a27a8c58b0a8a05827a5c3690a093d0e2c591409e7b3d4485b4f1b989242da786c36d03c21412781cf8f1f3a19147cc4eb58f0a27a2754c59119c9207600b881c987330e42b34d2b9a5609f242fc01710bd39162a38dc49c7f17ec32f446388c611942288b6c8f2f0bb48ee87970c9129ee2f385ed14f538d66de90b714f51cc629d9104800308f4000467783361cc229ec19b0ced030603280c080d714f403547358c761cd20d0c5ef1e7904960d0812485eb090c17a4e2f8bb60b52715c57d045d028602180a0845301941144e11833a3842633c42518cd1da612187688ecb019c3b24e298352058a665c0f91995339e06c8ce69c3f14ec63f487b85d644a2118c0e104611d563348754819718b40b380310c5605948ac81a7002101a6065806900de1a94314887b09821aba2b7c5790add385633191609bc706a43674cc18cc6447a620c08701123102603c5d10599301612683309707075c10f4b81970220342bc8812970316042be88be96ff1534310861f0a5e14b41478733228e140a5bec5f10c8d2dee17d865c96f300bc00d81e89657176c29949b389ba15e428049198b6a3354308488586720e12425c215066512f60d78659097907de0e181f69057199432f47a789221e9a3f7d0a5215a158483447a7893e127448c470ba1da3afa370c5f50bd617c460344cda1da38fc876813b1ccd088e2a382228967151c2a1854b180910fe21f8b810b122e0a21fc5910b162df21c9c60509b614b21c3c54113750b264dc82238a9628220f8c35d06b626ca0f3c53b0a8e15145bf41db96f615045bc417f8bbe0d1c272803482c3179c89f864682330c4c18880eb85ae43fa05dc8cd11c2075c46740b388ae116c2308bba80d717a42698de30c19017e8aa860c802f01ac00b870b02fe046402f839d016304fc7e1405f80d601a47248041828238d200bce2f0e161b840bf8119072a005c1cd804100be133403580690c5e19048ae813f1f7d017e035915f198101061cf839b0076132c1ca8041027e02ec03580cb00da) (ReplayFast.packedGroup 6 0x2ee616d830702ba0b3a5d5cfdf0c3a3fc2537caf724ea29ba5bec15d05b6336c577806e96d311cc9134b4d85b601bc316858521292d1621191a29687108c8ce4aef88260332575c54523f128762f38a1c95932bd48ae8a6c9557075c89a8cde84f709ec52f4aa9a3a613c252ac9d5092227ba3a0c741089528862a28eb5244123d652a84f09013075c132880884f729c42118a210c3228ca037c27b00de2aa447a8bb6955309ec037926695372ffc24b8bc294c71c5c3494a558e5a316a4c0c9810c21193e2488aee8c3317b48ca427b8c3209ec3278a5514c647445f58491153617ac5e74a9ba2ae299e21984352381298e30c827b231a193a52ac27b16d1193e5dc8bbb14aa2a6c5318ba08c33125c13d864f091e18648f691a9173e298e0eb84d50a8a17ac8674a2b85b6486a50ec545134f182c4c0d0cd10f925360eb88fb84ca1354210880884f709ec936806f176e09ec936806f11eb12445f447599afe1daa3a6c2eb0b1645d2326c27923c6112a13dd26d04f647aa323c7590ea61c543b684bb8632442c2d8427ba4da278c936864d103e0b6c26a84bb11ea09ec2f88425095a09c42c586470f321d344c0427b9556299c5e78aef03ae17c41328bab09aa108433f87510dce337c21c827a91eb2fbc5a28a728f37462c5de464da4da23ec51591f705ca269c5318a03143a25340eb824f0b161e6c326864908fe16e447a91f2943b2874554824f21bd2aa655b91f51551298e5338bef24f2093c2c5879a945713545648aeb143a29cc5338a631456162c212905b0e9a1e62575c24f16862d342c5879b20b62df4575479b8f361a1c2d94b4d89aa2d1657d8bdf15ba2ada5a1caab15de49dc8ec4ac9969a2d145a18a87159233fe2f88425095a33fa93ccbcf23ea2fba93bcaef05d62fba56ec1d704ca1094404c5f9101237e247dd26d09aa491c56e88fb24e7124453348fba4da13549238add231a12440eb8bcf15de37e42fc88fa95bb2eac54d8ba115ba49cc21292758bf20994404527394aa44fc56e5271855e1b7a856c265215949be0eb8956a4db123c24b89d28e9b09942fc874ca4a7052c0c34cff84ca33fc9294aed8be217cc57646dd89aa159210fc1d70dba087a935c497128d499e24b848f175949966fc92639aa621f287dc1d721f621f2258c4b10b69498612790b30e260c628f7d1ef1981497e2a38942a4bb151c4da524b993209e291dd1310d6146060eb9180a4532dcc536810b03ae0de2913c5fb2475486e0c38c0d031146ce27f805d03c545862a98e14a17f42fc30747138d0e1c4a857c37f215d2dfe26d8b7ea24b180432e510b8b0e0b94660508d849e2682483c24f1349227e2c5921480df01bc138c2710c33125c2478a9884e32a6c2488aaa82430074483406f824248a430c812100de198c8fe8499092e27020bfc24f14a501be44f827100de05fc5c24b7194a62cf42c5912484e309c45c24b019b5e13fa329c58b20b509c67d3857f04e2227c30c865306d2489a329c6531143123c24b8bb48ca7168c24784972352162c5ad8baf167a150c127825b211909c68f6861882ff04842fe8f5709b60b6c2bf91fd1f4e3f84450850109fe05fc0ae8367249609c40e386530a5d01be09085fd09b60b6c2f1862d04d646cc0378b0102be442c5b886370c4247dc216828f069614ca885c4db236617f41a2863722c141fe14782cc80df0b6c1358cdb09b615fc7d384ff06ce01ba44fcb85024247f430d889f0a9a18642d1849720fd422e12785b0a0ff096c24791a9167a2ed4127858b20fd227e30c889f0932125c5c6489f8c3204842a691fd0c36125c44f4bc7805e00cc216489f8b46096c59f8a5b179a2f1c127859120fd213e1b585028c3318640908663109d186609086190cd6213e8fe89d5093a271a30ccb85024218648f5889f109d22862bf82db24360da41b6817f2215227e24891fd11423e9c8c5889f2216162c845461982421864914c66b23fa2e1230cc61917092dc67a083650859186609082db0afe3e9c8fe808f13aa12445f5918b14ce227c5a2858b049e48a484584ff0a020d9c0e88619248a0b3457782e5115d18660478fa7113e48a42bf91fd211613fc1b48b7108d61862845ca67168a093c2a6861b04b6168c83f4619811e3e9c44f922914ce2d1412791fd0c3215fc0af91b309fe0d9c21646198a9a186412d85a3211549663b590bb194a193292ac76d0ed61d8485d8ca523e5494e2c585f30c8d04860908b84972b136c2814b85972a2e1291ec58b0b5d2e1e00e803306e12e165c38499091e2e1265cc5e309b632e25aecb5309322d72914c4e109be492a8b2c24f0d09442e16d91650afe13fc28083672216492a8aac3670a0921a600b886899b333643064dcd8bd2135c8aa8dcca44f13fc28384e103c53e9e2bf801f01560db4921427183c609c41664b7784ca17b41414b69892e2da2427c9d3091e27520bfc0c3083d0486090884f02fd2da62488bec909f0db416d884f21fe057c08b484f84e6045a0bfc17f024101be427924b004610b4037484f805e10b49134607a48a0b320bfc2db07f60632037c5e302fe01b403785a70a6d118e303846308de02cc5d346078c0e2da45bb464f891e2eca303cba1177611745ae4121a3fa15fc3038667109e490c32780ab00463e9c08b82b302412dde5bb845317b9))) (q (q (ReplayFast.packedGroup 6 0xf8c1a184ff0c560b8401386410466029433285a90a9e106a013c57d09ba15d41f1802705c219bc0528ce90465287632b85de8cdf182419284dd0afa15d404882e10bc628743378c4c943b03341838a48864b292c2f18a4709ba15f42ba8571143a0c942e880911e1a0f8487e92450b523d5c2a7841e9497178c5238b84949305741684a478afa18ac6e3432581220b8416982cd02ba033401383e323fa0c946da4a1d85c2029412b823290bf2874235885e943b2ea422f8b64929b2e748dd44bb88da12ea42fc45716dd005e0bf801700de113c33684cf17fe1304037866d08260b6c17d825d066120760eb8d58802f05fc00b806f128e103c56444bb88c22cea00bc17f002e0b6c1358cdb00de47dc18184bb103a2ae455a481d90be20740eb8a6690bf217c57748fb89222692419ca7908d6115c5b64017802e20cc0bf48af8a8a0bac860483390662196236846114a120ce236883309aa11845d2483388c22a5c56c81d71ab92026404846908aa2922404ca5108ba291a13dc27b08d211545b3427b973e11745ad4017802e2024537827a901320240bf801710662dcc52d483389aa12ec5648a1914be29445138cff14a5202600b817f10122dcc40484bb103a12442358a4a903b12445468453154d20260378669089e2b4440482630ba2187c29c90fb11f5202625d8ad105b62dc44048aa51512337c5414809959e117c55544bb881e01ba00bc17f002e29c400b806f02fe2da45648946802f05fc00b84bb0922287225dc8091545005e037817f16d2005c55c88ae802f05fc227806f1c2a14e45b484bb002e2b9413190fb16e9005e40e80171066253443244bb89aa05fc227806f1c2a14e45b4885f15ca098c87d84bb15312b9616d8b7d21fd2b26235845714912ae6235845716d52ad65d2845f16c12aae59d8cdf175129e65d3845f16c529c652e845714c928765d9845717ad26061cd814891eb2a542498ab484f72c145a78c0905d609ea1c5c0c7062109ee53a8ab9160a476c5a7427389aa158a0bfc17f103e09ec47a827284f705fc037866d04e60b6c555881f04f60e2c2488a708717207c13d806f0cda0b6c2488a7922ba260455a427b89aa0e2c575827a87172b241c58a77143a2b9a1c5c5ed22ba2a942a2838b1c692b2654c8bb5143b075c50e4aab80de05fc33682730c120b6c17d881f15430ad41974a71930229c253ccaf9130315147a18ae505ca30121c5cae51556269a0bfc27302fe09ac1c588f5930229e424888f494f312445504a418922127456a438b948205fc135826304e629e4248838a94f329e424884d5145215142f68619085e338253cc54521f50e2e26a8a790a8a17b485b8ce10f0610bc1c54a4184e605fc1358a4109aa2b245298a19144e2d1430c4b49a23e25ea564c545049e2462558c491093a2e62520ca8314824574562498195922ac247aca5b22ba2b8a0bfc8f504e60b6c4c0817f169a151416d8b49092229c46528f42969313542a28b9b0a8a093c5728b3f89222ad20bfc54502fe2a8452d8bcd15bb075c8eb417f95ba05fc52f4add89aa15140bf8b9b154926065a58491167e2b7452048f584e6260447a8b49169b12445588ce314d92d262a284d509222d2450d86110f061d4c6e0842f0c32491c5144b4989aa15141278b9b092215140378665154e17ac30587890f161a1c38a85b10b0e16245a48aae91eb15145a68aa114b6075c7e985bd11e92d3626a8b4d14a628645a28619248e289a5a6c4d50a8a093c5a68b9b83ae23d25a6c06f0cca2a5c2f5860b0f121e2c34387150b62161c2c48a9f169318047bb865c930309cc2a28b4d09222a145a4898114852d362a28a83167e29044c0c1d7130111fe302852e82ff15146de87890d0e1e0c3b084d51ea2162c2d8856308fe05fa5a5cb4b1692162c2a28ca522812b962c58cd71b792b7659e8b41179e15142f3858b1b7a269c2d88aab842a485a139cb9b04e609ac555880917d629be555880909aa12445eb842114dd20265d38a5d17962b945d9842510112aae5598491154509ce1398b4c9457075c4a348fb950629dc5528c5b143109ce037866905b609ac13988fb155628ac20782cb194e0cbc0f28bfb15ba12449144bfb974a296c5508ae324ba075c0918fcd0c3a3f3a555c8fb155609ac5688b7395ba12445a48bfb15ea0bac8ef4ad1967e2f3452d8aa115c6093c8cf4aab80de19a416d826b0ba22aac17d8ad106612aae55588af15ba12445a48a6d16e6075c127835b0a8e191c27a4add89222ac2457cb3f16c2296c5508ae3049e151c0eb9181115e1bb4172868723dd23ee037826b04c6103c47d8adc96eb12446bf4add92c2251c0eb827724ba498a568c41304b92aae334847319a5292e0eb8b7522be2b4247dc49109aa23ec5308a2915ba292a47dcd7f03ae23ec568835b02162aaa47dc8fb24ca151c5b34d7f89aa2a9c53c8a8d15bb10842fc916d1c8912ee54b8a8314ee093c21285f90cfe1c343b584ba959f13545ac8add159d337e2a3824f0b162f3c2d84c5b85d649825b8cb7117692ffe16d815d24112fbe207847a97d712445fc4bdf8ea63efa5e7c58b24b211fc92a4bbd8bfa19a423985510c3d2e6e5de8b4d171f2e6c2488493171d2e6e5d9849d17352ef603782db21fe2df4207886990d2124442f480989aa20225ddd16d1c3d) (ReplayFast.packedGroup 6 0x2347078ea104321f2a075c5fd0a1200ac047853903f614cc2ed8cbd01d60a1265ec02b03f63a3c00c90f31d4232f48d39178997b3a840e1808f1cb6023470780c9043232f43b482bb22d543ee3fa853b0fe13cb679688aca1ef3b6c2868e8ea1e707a47404c658afe319286fc033006209d2867c57f09fd433616c90ff034e033282ec2e120b92c6e485849509222422485c90b093e2c6a1eec62907b9432e01883e3122942fe04889148a27151c28950658bc64192855c5ed236e37e2477c05d11de0dd2853d1d113f510d621a89d0a0cb08940f250638b7a09da48fc9470bc6247a82fc5e30bc2157282ecc05066140b61fa901b81c2106a7fed16d09dd3fe60df823b03e53fde1fb83769fcf0f34614c0e107f630a26a3c3a90766373a5e4c927021623da5e1cbc30a762f225dfc5410a8a2efa416c1030c7a17846a3882d11153f9608688de9fbf18141554fdb840a0b1266cc4d70b12150466c4fd385460a9c0d58acf0255363618c85871b193f0e0eb86e89f7f167c2964fb3853207ea7d6c5810a012dfe3318b7f19813dde2cf91449ee318042cf852e9ea318cc318822f029d3c3e31f8188804b00cc0158025003a0b6c3034c25838e30923a0c5f10e82192a06ec04b01b938a602a8c7081ff0b4416680ff1c5105de0bb8f511e1d3d762bf850682ef05dc7874361807e0cec1f783611e33034403a4f118cce2fac32f417386b213ba0b6cf1102e605b478c4f119e2205dc7fe4f179e2e3bda67aceef1dd63b947738ef71df20194383819101b6100c8a68cf480f743e400f807a9eaf3d6c0b78f6a9e2f3db40b78f5c9e1f3c5c0b68f0e9ea305cc7fc4f479e8e282429d8a0e9e9f28248e7896e99ab33542da4f478a8a15045024e3d9b060332371c1bb0d7a1b8a71bd0f7028a04e47f24d5d9aba051409c8fda9abb38dc71e4295852a05146ae4e3782763aca14ace83027638da0e6c20103fa0a540e64f3385be0622760c48b1d813cb676c848b1da93c8e7d684471f513c360ca8fb29d6b032c2634e71867e100c1c14d87818e106a161c26905852f3e0d6812e8e33361c5e78e228d3b1c6434e4bf781ca2fda724c04f03d2078c722c58109fd38d6170857d2129245e2a389169c5b136c2a685008027013408b400d869205a2005c00b07060034009874a9aff15e46bf4da780c601941434aa98216432a374c6e90b6e2aa2374c6e90c1936860fc81e298ff16442a08d408b8318ac2bd811a857b164463f82bd0ea60b943b68da68a270d642d78da109dd12be2e0851285df12bc10542bd9d5246bc70f41c5857a0714177921296d3162c5b48331049a48522b1cfc30ac531e61fa8c789c5719a4239861e81470cfc201806701160664354922b0b36469434a83d924260544051407380c201ca6efc08d045a1f2a35bc4090d6d36f6201833f070136d61d492029b0f04fc09c8f469aff13742b84d5d82723f326acc0d900e9340e2718c5a99ff17c468191e699c73f9c80d8ec099bf099c1614cd78abe169266accd50c19334e09a81331ce50a0e13482e70505317616c82cc98b715f42b84c498a5607f217ac19b05e924be0578c14923b24bc48e4c318b063c32604c2d91c55028606a80a0976b16045da46f98c56377c37c910100210df6033837c823f018c08f4b7f8bfa2dfa602c25701992ffe33284ce8cc316943304bfb8bd631725facaf509222b8a5f6cc490c192fae18080cc95cb492c57247938f2636f2028c05100f92f96174921e96730234048840096230b6c04780c91622493206ec0dd01692cde59b8b39093a2cf25e7c13f026638f2294c5290bbd2d7616f818c96af2d7424b849d16ad2f36302853297970f9c0084bb589c2077c2804ba5831a06240799200973b09bc8914a49806a057c16846e18dc229225cdc2e91fee479214bc2970bbd2e6625184ce96fb40f479d821920d12cde2488493166d2dd68768e6721e638925b1c6a116c616625b9c21506312dc631c818c96db41746c3902c969b02445a64a239446417c79982192069288e511821504363cb2511cf23042e40ba347c2eb05d2288a0a7c6a10022053c347498f931e12744c84b6b840a0b025b4c2e521812d9e02e84fe96c746fc10b869e8393176c0e491b296c3069c8914b4f805e30c2034c069031206340478b4301e6475402d8011169b0d0c01a4b4b81623dc471681391e9d02c65a280b11c912d1609981351ce12d0e019802f22e62cee6688010960b0a9c5fa82a295f347345eb84a917d92bae8318e9b073641920adc15b030d17662f985d895cb0ba418d4ad1a126429c32290aa93632d0c8cd8bb2933b181455c85de931726244ce82e7136122864c5926912e91e6e450879a959f0a9c564c0fd0bbd2b164ef849113f12ae61368ab88f2b015c3ca4ab984de00d24c5c2eb05da262a55ac5e7217d09461248250955704fc7554aa780b6045a546c96108aa258a53ccb0b05da2b1237bc6f70f3103d607a80f70bbd29c6157862094df09bc151453d838614f2533c0cd014a37924f6c5eb13d9292e15c9248949317a45f2432592be12744b040c5948225ea013c027018a2e12013c0c5004e15f4170862b212a2e3a062c32509ba15f42ba809105c202bc7868db507c208d40ef8261018a00d40af8188804f0c9459680268cdf3ad4893402789ba15f42b885e30aea)) (q (ReplayFast.packedGroup 6 0x8629c9111050a008406480c30a72444471e808d005200640478e0705f604642ed81eb024a16ac69281110ff21ffc3fa87cf0f46165c0838f5e812b178c2c08dc68003000401581fd011a00a400c808f01a6045c3fa8185012a1e8a077c26b19b5026604c850d0a16411a04cd0730a1e412204bc08f04d60b4a04ac08d011e37fc85c811e8003025c04a80c30a72136c1c98bcd0002098488887fa8003034c85f85390b4e000400c802b0a72078c8a980ef0afe201424e894480030234014808f0b0208b411982e10ff61b7c147925719ce1ea47138e231bf6388470e80011c35025e04a853907b2026467d809901a6023c29c8155050a395417d82d30642025c2e88d9b11890556683809981a6026208fcf131e2d026604a80990552081c08f82fb02a9081e046858106e5055600c802b0a72078c07792711029047e08f80970fe9047e04c8095005614e40fd80c9011e3ca40f58601023103be04680a3997a028c70182151c11028e10b82191cf1026604a90bf01220234041808f0a7212d4069859d0f422104464885b0cee047c68a88550aee0b9c72b8e9d1c1a3b247568e41040e081410480d508060cfc0cc80ef0146082c33e83d30d6a02640aa411f811e0b4408f863f0a7d19de42d88410056023c46281ff0cee215416882db0f86125445646778aee0b9c2878e8a8b3b025406984b5217e14e42ce867710b2025c2d28cc08cef00ac26d85fd232d167604a802b0a7216742fd867709b6465a33bccc1217e16922cec09501a642fc2ce8677012f025485f85ab005607fc04b90f68cef16ac463883f1186162c1758ecc8b3b42fc2d38fa08aef023c7508f2d1cb5025e28780968a7f451c8a9453185d2093c64a90811172129c45444b59c0e0a121ecc0c30042032471e90bf09b614c429986010b4d0dce16c823285530324142830a83d71744595411f811e0b5471791b081d73ba42768ef4812b0254069c0c3003243c204ac11f01a6025407587f50ff6142c287864304fe023400c802b011e14e436f81fd03d239d47438e511c0a3a5c0e0821903d63a2c17a82a90ed107ae32182910cb238e41b98e94823f02543fa811f01a6025407585390a1e1fec064802b22220c3c0fe87ff0fae39f4745411f81a6025407580190056023c13582d303d61fd4287811f101e34340fe8e74823f03ac2878019005607ac04a802b03fa1f3c3e581d71ce9034e04a80eb01a612d404bc5a9005607fc0488e9108060234702808f1ca23a1c03380c9023e3a5c28588c30ae615dc2be857b0bb6204443a811907b2026c04b86771d15034e01581ff0122190c06984b51d0e3a4408f8e9708060cfc28582450b3a22f43b391910a8e0e0a069c0d3096b143c3fa40d3805607fc064802901a620fc44a8131024638e21ecc08f1ca2032401480ef07b1034e01480c9005607fc06983d9826238e2069c02b03fe190c06483731d2a1964069844310de3a4a069ce87011e39447458243033202447488403011a3814033808307b20e546de91912326034c73143d990ce14fc4494373811e39440cc80911d220cfc201802d0032111c24584b50e8e1d148c88dd307020f641ca839907d60dcc7464125812235ea08fce870ac23a5a04ac0c9011e306c08f80950ba2181408c40958e5e049408f8c1b0a1203ac0648091011e14e43b2852d0bb6138c08c827f0ff2025476e84470fd102560468083011e30442b08e171dc2025472f4c11811e397472947658a72306c608811f00563ecc76d80910a722b0c31b86210ff50496092872f983643ca092c125023e306c06480290a7204c4302829d1821049628480eb012200b400c808f1c66392c723848b08120cfc09283d90e5e46441c1839507320dd472141259c960244723808f1c66122c45680911c8e02346fe80c3005a00641f583ef1c860dcc5de841c823f306c3fd85391cee17f46c18c10812b0664077833f0806111c24581250eca33b438f91851ba638440aa83d9040e082404a8099023d39de04791a10a72444473b87ff0fae39f617487da9cef006401581e9011a383474e8e7d0432030c1308dde9c0f023c71d4c1b9836381c3fd4e55811e0b641684e07811e14e436f8e07055a0a1471dc2d705a1381e29c86df0ca2381a000c19b02de0002703c0c3011a0064015808f03d2098411682af2342383c73b8d0d0f95306e29c865118361b7c46480911d363af470385611d89381e60d80911d7a023c72a85390dbe196476088ac983703ac3fd8c1b055a0bec1424ce7811a381c6738e089c0f03540698e64983714e460d8e07011e394c157850904fe0a3c14885311c76196472ec0ef024a3a9a703c5390cc6194406180190056381c298865904c20abc89981e91c1f1fe46ef82050fad381e015918e983700ac60d918f01223a8c0478e5d0a12020c29c8e910a6209040e186591dba0674204874a983702440468c1a997b381c73b821b1d31194630084e31f7d03ae29c90fb01d6023c72d8ea1186e030c74791270c0232f432886591d8e383c15f863f10aa3764626885b04be20541278eb0a24f3a3c879c0c909813cb615f8ec69db70324047828f02313a3e0478e5b01223cb2707c08f1cb63a8476382d1057e215265ecea101223b5476d852d0ac2138c46440eb811a030c00c802b0a7203ac88881e91d0232f4130822c997b) (q (ReplayFast.packedGroup 6 0x14a68ac80650abe14f477643b7876e3bf4204841f82d23bda1dbcc51189e05a477b841f08063be21a6c03101f603f40fb80f91dca066c04380eb04963bac0328281041600a4011800b019a0edc77e86c918a2313c1a68ef708063be4420841f8b4a16a42b686550bbd0d366288c4f06990ede6288c4f08123bdc1a6c5270fda0e3a140c0230052002c14041f7804600a400581f70503033c06641f79e020a0407c8ee5010e03ac0cd824b1dd6019419389ad229a00c40fb85110a1a3bdc1288efe83ef092c775800b1dda2ca40fb43278816101c3fa428180160a04302812e8503142478080f91dca066c1258eeb00ca03f407d80eb18a2313c2ef84e31dda070c15f82810422158477c87a1062f00c401180290016102c1f38ef7082243e2140c08701d64694915840b080e3bdc8808ef884971ec401781fa81d70a0401781fb050203ac780824b0f5d03ae1408023005200bc00580cd1dda090c77981fd01d61fa214bc5230a510a063e98eea84a30ecc87c41f584de03f414b40bf81ca01fa005cee705023bec005813b1dc5002e0058eef03ea37ec05f83171dfe094477580c7035606f47798ee921e2091c0df801f069a07ca140c00b1dde07d46fd83c703d502fe366872705020c5c77f81f51bf609447758395078e0ed41df8efb1dee3bd42878885087a110c1938efc80170c5c77f81f51bf63b9c1288eeb031e08ec06d8281072a0f1c1da83bf1df63bdc77a850f0672002c05f84090d9a3bf439381ad070a110c771434d8a12143c86c8ef6850307d41408dfa864f06b4771431783ea1edc6fd4281818e01fa0fac2810ffe3b8c77380d7034a3b9404381ad1dfa0944775824703ea3bfc032818f018e3144627880f078a3bc420f861d09860edc77b840904161af41938eef062e05c40dd4327878a361c063841f064e09742c1888e83eb07d406b8ee683eb20141288eeb031e07d477b850f073e002c1238281908a3bca0fac2511dd620140c78c51189e07d477c808b107e203c4228ef305023b8c87c8031069a3bc2140c24705021ddc2848390908b06ac411483f8762203a402c83f1dfa102477b84051df207d6402880e817f02fc1288eeb0a1e10240fa8efd035a06bc77182811de5210628491791dd920fe0d688238ffe3b8a128c68304a23bc23d7c7af1de5204628f81fc8d073b8c34187ff1bf51ede06387b6901f3bec0a28ee6876f0edc23d425185260942402c3b10d8d1ffe09c8ee68ff70ec41c847cb853a04c235fc1af0f9504c60d581308d073b8c7738bf702763bea128c1fb005e04b20eec40704a103ae07580e51bf503ae0e081d10a563bdc28e8eff0a12033c01e839f00ea1c8c345868d1df21a0c07386bf1dde085465981dd0abe1d9c07547f981f62b223facef9001a3bda3f6c0e507623b9c6fd81451df51fa67788d0b1dd11cae0ca823d0e551f5e8b781f48fa7090477647cb8cb22c5a3e1c347197d1efe1e180508f6f0f2403f47b185263bc23d7c28f1de11e86044917c8ecf0fcc8f0475f800216b43af8eee8dc70ccc18b81950dc51d96236846f176d05de0bb8d728e8f277c17489908d1f1a3c5128a3505da2912347c68f14660b9c51f4745a032399c09e8fba8e5f42dc57f46fb827a050c0a28f3e87b30b641ec467d8cfa086410a8f088cfb3c1410b8fca8cef19dc475810b11d119de08381091431194678e8eb885e3178c17845ab989214ac01981688b3b37dc6ed85111ab5165e221843480af015c2f183431fed01e62f1801d00f115de21a84518bc211444ea8455140111462f0845108b22772298c9d7141211544f244bf897e14342878ddc897f357c2858d4c896b0fd489443d985a6069c16643738216042447c42e3892e126c46c428595ce2c841738b40841325744a089a8840f0b7c08a408181c602020f5c0e300fd05d602d923282ab212424e8844829b42dc88d90b082231fe485f87f0800300042a58541022234940a6849f0942126c4368863081e22020a6c7af0f7e3f843d8849d0f6d044669e800081df0ae415240d3805a00a42164001800202340148019011e045c0c2891c8187086410b8f7a8003000401687fb21f22ef40b440998b06434a010d01302723f72002c26715c9000600087fb01a617fc13f80210bc200140618091011a00a400c808f0a721f6c0aa80ef051e0a243e781eb013205343eb82db012e1e8c0888259036a041c4118cf502ea3d520a6c0050bc2008406985ff02aa14e4077828f051207ac04c87cf0fb609fc048808d010600a400c808f0576081c17087a3022206d4083811f10463d547738f6f1ec2100c0a680d10a1e09043bb42079a4a0b8a04cc2e50192030c00c802b0a72336c187864104c2081c3e581e3041242fc7948e0f0fea169404c42098f9e1f5c13385390fe2343413b86e70df6240470786510a761fd2103c08d003200ac2c081e9045907ae06486390cc6336c18740ef8bfe032436f8621061e18e407741558042034c04791a10fae00a400c87cf022e1f6c046808f02aa06143d14155811e06d40838f551ec60afc7b440d381a6008415740d38192008404785390dbe0c4406986210ba20b5406484c106221f6c3e987ff0fae1fb43f482e71f05034e29c86df0192030c048808d011e18dc31c866915860b4425f82610ae608cc06182610fb61ffc3eb85310f95) (ReplayFast.packedGroup 6 0x1f725d3c66522492e8623d9098973b17f4311492d9d5e45c475944ef89a614ec2774151895a129c0a8892c8007176c2e885d70bba000c2994b87a2160c625b1cbcf0f3a38fa5a0c369219d278e2c485ae89c313840e38500937f429c4b34705844636c2164c0091675088e11185450591088e11189be8a4b0854790437186ea0dc42bf915283ef07dc35e45238a7a11bc89142f5811202140458f2a84971644125419b83360bd415f8705230a055a0fbccf12276071c0fb851d0a4639220fbc9e303ee14924f1d147009e33c40e38b4103d11496678913b038e1494724446588aa11944f14b5992aa093c4d74113a4ae044c28245e98bd233625a2c05503d108360e182410419067e09e900a83332d140cc8193033e3fea5a2cb450322066c7de4b459e1a3eba3c8c2d90f2111be23782d49683153c1c94b2b97b63002594c2d705992c5e85b90bd20b52c4e91f82aa960349bc4b840c38186002a572c66705f60aea499c49112652b3e4d983690ab52b2e2f688989593153c8a94aa386d20562524c13b1c312916046822c92530b6416e830e86e70dcc4948107154928d66b7870e944b2ed45804a15979204240838aa285870b9c1614a058a8a1ba2500cf7519a63f1a4f2c49f11c500160da800484df176c1378b009377091c1219044839f07440e749b98bb6174429782990cb926b657c8bfc90eb1fd443a40ff85b203fa00bc4eb002d05fe275817e928319b4267491d8a56169212cc0e704b124068c18b629193138c7b848c78c5638d2462c0391e311ade21e86b68dc3182437048c3878e13ca45ec579162522e60d29162915b0b6c52448a984de2b3a034c63300d1225606c8722826f04dc5a246e18bce1b82419c83f1065224e02c912a91030b9c431487580de160c737453f8bfa14fc794486f8aa2367a436c4db10cf169c296486384d234ba42dc66d05be2b2c28b48598206494a42ac5910eb1213e2c18c4c90931534888473183ae1cc2010c0211d6d211680f8feb02723b12420c58b17be37023acc7590b5d20fe238846108da2d62411c0891a311ec602d83748cfb1ec433e8f06901f048c0a34805a2fe387a3ffd0091fa204e474444fb89f615623fac57b1cdd05662bc81588d3b1a7404f44f183ae1d4c898906309e1134626885b71aee15c23f6d22d18c11fa609c813b1c251f4e28e82008e7b0da47ae44498bea1cf438d84488eef199c19741e7880e079a0f8c1f10eee27223dbc05b21c60dd23d8c0930cfa3f2410d8fd48f5f024c10b8b6c86970d2c87c47a1805e00cc5c38c6506e91dde67c81f106ae26e23afc05b126107c60f88cf88e8b19b46ec46dd8b161b72385c6010cbd1c06185865e880b101466640538312014c0c3418b80b201540c543d787ae36f22b2c5650e020b020a3c107028e48ec6a541618a6e14cc2c3853902c1003e2ba800f04691b2657c8c02896712cc29d8543137112ce4dd85471409076e25981da8657170c2e5832a8d7b013c03e46a998aa140a341c57d05b208d2340c9f509aa27c232ac4db0a9e213a237ced70599119e2f589e0816702cc233846d08de2e8214fc29f1e6a3c9410a8f2e88cf02cc5ee80b308ce2e9a2cdc1a9224514f61358b9c899b133438545298b9e177415245178cda0b7c19745118bfe121e66582a480db160c20d402380da008a20fce370e890f7e2c08504876f161c6bf434d86aa0f3c49743278afa15d218bc11516e9082e06d820a85770b7c198429f853e418410c9036853f086c10b90308503069c0c241e78676331a0edc1e703b5008e0e387c28017008c005812b0d05092e2c48a14841708fc8c941f78772147c1c8419d879202fa0acc4dd0a0903e60738b2d0652160c12e40eb8cb21a02011c0eb1bf6008c014800b01ca0332075c8231dce056477b819d1df207dc78080290046002c125803101d6103419383171dfa138c12890f9218a3dc42088cee81d703e4772819102b23bdc0ce8ef901d6142400640eb84963bac07580290046002c06680cf0f423bb20acc1f71e0200a4011800b019a033c0ac8ef304963bac07c8ee501d61444205820a833b07dc78080290046002c06680cf02b23bcc1258eeb01f23b940758407033a3bdc288820a833b06740fb8f01001603f407d803118a2313c0b486010bbe145c3af8efe833b0a0477b81f71e02101c01480230016033406781591de6092c77580f91dca03ac074803102d214240ce84c11df90a060fb8f0104963bac288829e83ef0a042d48c4f18a2002c07c80fb01fa056477982bb03ee3be42848527053e3bda0fbc56d03ee177a15dc2810b4d0a7e01480230016033406781591de6092c77580f91dca03ac201820b84160644773420b810e1ddc13f879c833b0194043819d0eee082c13f86b506260aec70842818052008c00580cd019e0564779824b1dd6019407c8ee5010e03f407d80eb0062314462786570cb2177c77e819d04223be4202848b0d52166c1408eed0f4214242d242818abe138c1ef42118ada45620fbc657053e04620acc1f7050203e4772824b1dd603f407d8c51189e056428485271dee3bb40cd80eb0062070c15f87a122f2100c3628ef9234a45642af821082b307dc14080f91dca092c77580fd01f600c41db81590a523be20acc0f91dca066c1a686b501d23bb415f848702b10f7e1ef833f083d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16045da826f03fa0a8c87e82b883932d3c89e81e3085a072a027c387054e180c29c801f00ba013c39b8465099620aa0c5c527054e180c3148e030bc6182400084db0392199470b818b0a462bbc29482b9090e16ae53387a68a53301416e83308a472d3c89e842d1339062e15381c90cca385c70184db0a4e14e400d805d09fe433c291863f03161e9a0e4ce0309b6149c15386030c52178c30480010a7211e42d58529131a13fc4a182b903922ed44de8cb90f86272e07e82a4937b380c000853904de2d5a0e4c1e3039207e415149438a72136c000898d09fe180c31485e30cce34444a18bb505ba1ddc4de8e1b04de07d47118fde937b178c59a828b0fd9250e5a781e30392250a4c6c6030c6e160432f8b4f227a078c55c894383f22c4a294c4db0c0618a42f180010a723f8486787ed06ce07e44ce81e3006a03f42948cc7057116ae70184db054e180c30485390036017402784ff219e18dc31f865d082e0f34674841d066216ac0638a4a90db015402c818c8a4f21b470183870a72149a436ce030bc6136c0008b530caa0a9c3148539172a0d944ce91530afe18fc21690f50202061c3d347ed89b63ca41a0920a8e7b19b486846e18a96250c4de820513190a9e7018539054e0e1c702850708da042c3708dc503a2149e39e854108ff276424e89ca854f0eac701886d054e16045a7913d0c6211fc2168cb888ff380c135886d1c3e3f840e88325131e1fb44a642a7854e0eae236846113a10a9e302886d1c06387c6c9805d0bc600041b28ab90a720c8c30482a7057211fc1d78fe11b8e18ac35683e7075600441478f2888ff364c1b2805d09b618142f18b4f03c6138423f8f29238610b429342a78002387c7018d9306ca21b402e85390c0a0ebc26d85e3054e33b46ff844f07d2267407a80fd099937fe302886d1c06387c6c9805d00020a9c6768539075e380c6c98e0306ca37fc1dd86ac9bff000470184db0c0a178c4ce80f501fa2dd2153c0011b260d9402e8ab909b618142f1853909c211fc15182a7238637fa713c49f11b5387e2a589b490db380c302853910da2d4a07bc0f7154d1e9e3d389c109422362436cb9513660ea44364b539c0614e48a9857f0a962d4a191c32308c9123e019848e944b16045124e058a8225aa283c54113b1123e018801f227a160470d44658a82123c4fe43878a960e1a22cc46508b10c8e701832308eb3f845c243239c0614e426d8e1f0b0213fc191836716ad0c8e304847508c614e47018e1f0b02141c35684db1f5a07845da85e3000200d44ce80fd1c090c7e18f83229c3f387c701857f16af152c5ab4e1f9c0614e48a984db09fe017430281e3227a387a711cce9244a33a419a4e2193be127c4734e1f89c2482a70dc0010a7233b462a84fe875f0ebc0fb8f288a0f1af402885069c332e8c2488bd09c2f180c18484b70cbd384e230846d1745123e2478497175d38462508b8897d3006c05a4b2b96562fa2707c053016a3cca706cfe513a93826248849d1389381e8e38964920341ac480445993a211644ea4e05a1ea2d2a243c26b090e0b525a2c22f168a08ca701c5451bf537fe0d587f89bfb09ac18282ab19960b5264cd1e51932483a6fdc9d7092227c26eec4911645374e93389fa9b7b332c1554daf83f22f324dcc9b90bbd360e4eb8c1b893e2382601c5e718360b946018d769af70b8466d4c4988da312267fc12319fd35de33682ba90b71eec42d89409837306c8bb480f9fda3b2c09c9020836f06dc22d880e8e03361c3804d7382ba301214ac2951ae6401409e8fb49ae70a5473042a985fe0aa45f54d6f96c2448c25b882a9acb448c7994d3d896e299a68ccd4b1a2b040c86b40ef84d60c148f88ccb01dd1c86102858924a21c84845464d8bf21932686c24d179132f61708cbc96e32dc438082810cbd164e2c9822e8697437c1a54d07834e361c1fe8f0e9127250425b8b508fbb1f744494a258fba2892137c7dd04dd216e3ee885a8d531f7435447a18fba1e823e1c7dd0f8533e63ee90cc99eb1f7482e499d8fba267262ac7dd18a933c63ee8f108c0f1f743034c058fba30125f5c7dd17d522b63ee88ac969b1f745a64acd8fba2b32577c7dd15dd2ae63ee8ab894cf1f7453344118fba1042677c7dd248933b63ee8dae985b1f746164b518fba2d42066c7dd0199339e3ee90c4806b1f7401a4cdb815e06225ddc84f0fea005a375c1b5020e1baa2fac4d30bea2eea66cc4f10ed933367918f52998f160c87e4cbf8fba180478845c185be17024dbc58322092296898824f114926d64da8491136d32f62c180af04692dbe07d916696b70b7419a4b558ab21b7a5a9cb5b16aa12445a94b5b892612745ad4b6596de11545b24c958eda422a545c5ad06312a265458455151131962cf8d028e270c74389908a98a315f4320486989c6167c2b886371ba91da60218219038202748ff876888ff07e423f48079fde152c40347f98ff204aa15ec53b05791f767a28869081e1f723efc5451f851f763ee87de989f19b416f83349893042c6b24c1b89462502608c1390266303a601c24d19a9193609182650c9930067328fb9027a40425fec0a3144604f433e4bdf8b12422a5eec42108752dce3a98dc085cf0b9c5b990b097b7182415c4acb84ca2b2a5e4c2e1015e160c11b4bb785c2160484a47dd893a) (ReplayFast.packedGroup 6 0x163e2c783c19766125449341b983720f02142c28514f20ba41758aba94ff19a431147c98c561f22538c39b202d299628e8570949b48645f948558bde21524d6c3e1164d1b26761901d02723fa2252caf90d9226b42528be688c71574111846294030d641ad8a4c898f1574500447d87c22452231c47d08c5001e33981930c5218ac6bb86a10b4e001a0c9c1910326131c69a862e9403088c25546c59f561b1476f49e3940204fc09c8f52823f047c727839b02da002c4f1816f1eb5278e7b5839b1ed91d664048758934f00c41ba495ba04a3b4c09c8ff08fd33c2c3f48f1e9267334c726466197d61982231c46321511f4e3e98d7e90af19ac5ce458d90ae1632488c5a90ae1243e363851b0add241624f894691f341e483b839b1d55201e01d803900151d6622f8a648e97162c3ac46d78f3a2f3c415458d8b1a426233dc97b0246274230cc54d1b3d163e24f89328b1b3afc1cd909e86270cd419791c90625121651c8491146d117647c849f154910ae46e849111b10f06487849516790cf62348806863b2b9c24f8904854f479455e428783a242aa0dcc49f037107ce544846908ba2a5a0eac5291431074e53e849714fd06e62488910836715fc8a88f5c81db0a9c5264015875600544c3801512da08942f6860b0f0644c485689db002b00544bd849112fd005600a82250bda182c3c191310cf6076200ac1f303aa03b400a82250bda182c3c587150f021bcc3c486870f061bf489881b3078225844b884850cca47f454841b384ca37e485681b90fc20c744a381b31be6422c0e98bdf050e163c2c6874a83e707541e080ed002a178c11285ed0c161e0c89882e10b020f744ef90ad12e1075611285ed0c161e0c898842a81db09c411285ed0c161e0c37e913101da1b5c68c8b8481db08942f6860b0f0644c40ea89a0802b03b411280150bda182c3c19131067a0766467849f12c104161e2855c802b0054076c2250bda182c3c1913113ae42b44b4401583b208942f6860b0f061bf4898801503e605fc30c40158bda182c3c18761187a1d4c6e0887d0f021bcc37e9131064a03b4082801490c7054c279818c8daf01bc30c41f38bda182c3c191311a32269c4b4410594e204120ecc2250bda182c3c187530f121a1c3c087d91352257443e81d913c607ca33dcd4f215a236230cc485215a251c7a68990890b24ec7a6895a88572684856895c867b03b46a788d883e7135437985ed04ca18646d381f31345075624b90ad150d03b685b87810bda09944314015a27e012461e84d50bda09946a581d50c32369c19e80ed002a19ec36b842b090612141398c35058609149094981930211324d3c9a71627074465e4a71a16e1e2434389e29303260421d41058f0644c43c08df9020a352a0adc12d02b604ba154c2fb05511b8e01586e29373199470b40eb89be03aa025c633009601340c64511855a14423d7c66914e11e860468cf886fb010c1be453f8a9a14fa395c24d0f5d1b8e00e87a086a3036c395424381b61b8a108c3510421071612181c48c0f49343034105808e1bcc1328da70209240e332852891ff15fc280446d88da118458c405b803e02b402d924290c71354670842f0cfd1b1609a8ff48ceb2d9422e84691751193e56d849511fd10a6294860c83e710a40f945298f161c543c48687049e36348454507849e483a26cd1ad092e193a23ac49f120511961768862884f2d740798f32848f18c42ef80f5218d08960278541044a261402782251c3e380c7f080c4820b04140f94225844a151423241f38de6048c6978287037e091c0f986c50cea1364213867e88cb18244eb8527190d0f062c58b16844b387c112847508ca089670f85071fc2136c4dc85ed009e14e430482b507560894307878b0e2a14a40e88b951f5a096c5488961128e423418e8f3d20f604fc1e08eaa95231274293895e8a53447c54885288a0f141c2938e04844b3f8416f8c4f044a454c32a8c9f031a3ccc0798116844b2e9443682251935292e3ce832e937b42344a349b99372141c2a089e49373387c4dc8fe10f4d0c764a3831d134126e62a28d82931b15147094943a22e2caa490c2490386158441140038b92000a47ecb970e6f2e242498bac86470c8c56f46e18dc21cda3e1d1290ece0f3239bce1112411b8624f849d123512863708ad3094223fa370c49f093a23f21e9c2b50a2d026e1e9820501363caa13dc49104f516ae1fd80690e7914f656d849315a514a65a489608a4f17b4132810b08da35a2291cd4b0bb204cc78d432389222bc2155cccb0a7a0aaa153c49d0926294a137c2e11ac1062e9359273235103ae1b390ce809f380c15385270646013c1c385e30c52180c07581c9081e19946b082e10f4d013e19180eb054e013c182830905fe149c30186291c06178c304800109b6062c1378fe10b5509be29c84db0b0213fc00085e30fda0a645778b348317180c3148001227a078c55c81c705723f4a075c2a7009e0c2400080eb070e339c23240eb9c0614e4293805d054e013c2f184db09fe433c31b8b8501d6113c0c540eb86120004066801f0036180c314853917fe03ac21689b883170a9c02783090002149c17f83051c06078429c805d117a136c8678b850c120ae4673860908f61b84833404f8a4e0a9c30186291c06178c30480010a72062c1c3804f0392)) (q (ReplayFast.packedGroup 6 0x4de2528017026e250c5f14a1d95420e641d18e6c931b26347d849d58afe3d2a1e1c2d90c5a178c26e8d7f18620f0c3038cef05a60f6418886cf1439203e3368c5686970d2c87c46fb844a1832185c0c70615146e28d839085970b2c66141cb978e072a09bc943149904be096812f0036031c878404196961bec40781370081203e37d8a491c39116e22b845b13a919f633e880e931738fc25b80cc914322844c54ae59292093c4d14ac19d4a41c41cd906e9543408c1cf8e6a934f006c4d3434f869e0f8a53fc5ff14fd2a3e79c8e0b07363cda53ecf931c4a0e6c7c84a7b976640e23c7c2390f1d29ce828840920ad299602790c08483019412046218a9a18824a7c24f129d297617280108483070c120882294ab16948a24a3f8bc228fa4e5c9cb0bbd28fe3148663013111262c38448922317fc334862089af18ac2bc873c895f135c25748f189ba2442271c4e314c9043652e810d11e128f624a88d8908349b452a451189aa162c289434d90820d342b142a585ba1dda136c5ef0be2279a061c00b0186086c7c2402f805e09b415242f784d60bdc288913687cf0d3c1f34a2f8c6e18fc19a42fd85be0bf4197492f86b62a3a1f0c3e1125d26b61358c5c931b46bc27748c584d60c1462e44878c060c1424348938c5629ca3cdc9b915dd139e3158c5086eb006401683751671062e00b842b0b56062c275898d031613ac27346618a923f0a0c5c6610c12005c15b818b09d61514854840f0ab919863048bef0317151400b842b031616ae1fc80af09b30b845d243f9965a2f22138c3bb077a42a2129d21d1189062e0c58fc304e1005e2a2801683a70fe42d5401788562bf400b82530b06308c16f8667198e172426c80af21ae3ccc0798b6103a5136633382fb177233d2129c42b002e094c60344c7831a03cc553425384a6005c17d830108562bf416f825d08b3029c646911484a710ac16f86091542005a0e9c1d30b36197a092c5571b61005e2158afd024a005c30484eb08b2094a253cbdf0f21118e8718aa72485094e86b80af1e6603cc6538013056a118c36483c51c6e4062092c125002e129c8fc8252894f10ac037896d160e3f0c52d8c491479094e4d68497176a297a0e9c5cb1eb104960e984eb03ca2bf42bd862b002e182409285c709c6094c18f855705ca40f45d489bf22ee129c703412595fa15ec2638ac10249131e0e98609002e2bf427582b508c610448e482f90179094e2ed8b2883a72bf400b81d3002e138c12941d3898e074c3cd8c7f09b1094e12984c79f86062a129c79b231a29f426c417f81e2486a00bc42b15fa05fc00b832b1126132c1294017885618243308017098e12dc21380a705520f4a330c7bb0cda0b7c3e485c304a612dc57744c78f7619b42098cbf0cc1094e3dd841319e105fe21587bb15fa1824275817f015e3ccc12981a915dd094e86b866d1282103c461855d098e29ec04c417f95fa10ac0bf844f081e26d423482531f86300c52f4253889e300c552417f885619b416f82530c221e0c89886fd09e22b940bf8a3f23ca216451782ed24dd2b962158afd0c1213ac33682df0f92103c2ae8a7b856a36c2129c42b0cda0b7c304825302fe2a7a129ca7b0c161e243438252953f0ad41894a3f947a47e451f4a6f967e2a92129c42b0cda2bf42bd8253153e16ba449c89314dd2ade0198f7294df1eec4a08ae51a792166599885919bd26b64d68ab68f4329bc5a99122815b0b646048683078602340568cef0f42181a0bcc1791b512b363c48687247902a662e80a9159931fe6a08a9f8b0e331253eca9f18fe29f269ac1d10dd134662948a6899f309ac6704ce993720332670cc5d225e3022669c2e5049a1a12539c4e3133928062948a1a93c7013c4f149ad9f8629ca432c0e50835139e4328e131f862a321e1c4e713590ebe1e183ae91271eec44947a181be1e82035ca0100d5301e30482df0cce301a113c427044e1cf264fc18d01e62d82603c2b506692a863338aa081ff03fc6034c9b84ca099c4b9459f8b3e2e9a61ac49f13bd271e24b89c697e712744874be98bda2b9a5f3d14906612f7e6b98e3a97832da45e04bb59f862a925d9ce7b073640ea5d4c95714163f0c4b84b9da1be0d3a167c26b1b7a0b3a5c4c5910b5d2d9615c90a896af25b47a1897096a72fa42134a6f85be383a519ca6f247e0a82213c4271ac91dde17f8776945f28bc5b48a329693153c5ca400f85b2003a59ec2410d812cae881856e964f1d1c4d04a23811a288c6ef4b198002023414f8dde961b42fc066430986120332383c1b1037a08ca106c707234e083257ece0912552be61b381b284d309a47ed4acf932212444c9492b9382243e24989d28fa7153c48744238846108449544e1959e05620ffc57903fe1f4c2704a91a00e3f3c09c8e84885710ac24a849f13a515ce20783e2854b180c152923f0cbd05b60b68f57001515c62b8857309ce0f8a544cbcf0cbd05960b281a70352197a543c2d302fa1a0a38cc7191eca399409a8fb894f3030c7bc47eb868e1faa48dc35706b6246a482c591211523b648288ec90d3138c2cf860110d215c4586923093c7150457e48ed91d61244476467d8cfa051409d8e408cfb39a409e8fbc86230b3418882cd034e43fa051c67d026a028a499c9e3126638c2538c1431d6d249e7338a712029) (ReplayFast.packedGroup 6 0x18742bc83488dab17f42a687ed0a051b3e2a086b58c1a1e2434386ab876e422a353c3651b251a8612690828d3f2c1c8a9469b8b22150490a4679a4c226ba2fbce590732396a2eec543122e24da2dbcc470b4f376c1cd8dce8b3334ac21d4565a05240941cd8e7281df180c16c80ee8a03199c84241918a9a0642216c47310810d164dc8cc1060a299a145c81f002d034e2fd8e2b0dbe178431484db16fe034c1b88345172a1fb4886828b0fd50d165a7913d085a43e4001920a8393136c8a984b10391034e5bf85fb1c561b7c332861f1372178431485811e821ccc3f6800301a62bbc1a244df8bf611ea26bc28d025913261cf8f9e89632d9c280440789be1412202c959127a075c4c142cd8c821724166434d8b160d320c4c79d1511056e8f4815a81930b5c8a440538312014c07080c881bb037400943e18c12138457e43d195462bf21a4c4db09fe1ccc29f42bf81b232cc01e83d0854716047a08e2d0a7e017492d429f85d229920cfc19f1cc507b6175921e8337096c0f281ed053e0a8c10482bf1f86066c127895c857f0824151829f03da1ba449d42098546381c10482bf049e0bbe2488946857f0afc15181ed053e258c7e18948857f07b414f85eb19a90a8e12d829705460ae480742a385460a5c12d82b90282051409d8f891d561e1c7ec42a3852e0a7c12d82b920fa041483d429f83da321c02785450537260c29389d683db2d640f28f4f04b6066e15c9032832700040468cfb053e20520b7c25d145d055e2c8858b141903261fe806d18e102768048407013a3a240648fd102661e347c040c9813a3a240648f81028241541e3840700fd032604e8e89080e1d3a04ec09d00e2051482a8405027e3e043ff80c902ae04540d5816b2002415c07880d7154e413c01f812d054617fc8718c0d08f211ec793840f03260f8c829415780e20f82064c07119961ffa04ec071080a415c09f8f810ffe03c406b85dd0ba2066c793803903da09fc14d904d154e413c15f80c920a229cc2589057032e035c0b7904d20ae018404e90451376055a064c0f11a8635140958ccb019240040b7819320a60d243ee902b0ed2411215fc0f1154e413c01c8071072a368c36390f91996414c3bc900102d6064a0f6c071027e3e048f487fe813b13248268039010a01842038abf0e3e464434a9193013a08f4109825d2095066e038813f1f021b543ff4157857e021c0f682bf010e055c0cd86b505dd101680484051d111326553904e8963332c800443f89fa23ba203c0e51d12402406383e0880b1ffc09f92411f010f863ff813f0efe3e021eccca3194219021a6c4d506990de60e889b286d314ec5244353a27a2d3c21642c18bee0bac2c8921e848308142c582c10aca1c0c2db8240859319ac2a987c684831e7c63e41e78dd2079c12042458eca2a6a120c919099212c2107c61d210d079e0e88d0c83bf079412d9036832317f430f40cb91b20206083896080c706ac4944045961a1692004c5d30b0200247d684ff06d20fec3198045010208ca022c3f30022240468583e88013174c618863306761604004823507f632d2004c6330b0213f459c804500122d4411940098676084c8d591690d72004475a869f0d4219cc35391c30322036c35980090ac2101c120869a808b160427e8b390676032c657862b07d6031c0c780450062490c59d9159235606bc49c86b923861a8c34f86a10ce618bc35786a70d660b2445981e701b6018c92786aa808b160427e8b3903be0cec10981e1008a46ac0c780c70ba617548b486b906a60044353869f0d4219cc1bd8811035e24e48e1867901b61be410789210d35011627e833b07d630548e183cf0d721acc2cc86cb0d463ad434f80670816011412287730ce50cee19d90d705c2336c07980af0b02118a19dc0af05c2137419d82e121ae336c0798cbd217e13f41f081e086772e947d640a9804e02a20e7c2e9015e073c38791310dfa2ccc82c8cde839f483c1268cdb1792052c0e743118b0223c2159c5e309ad09262f185050c62177a0eec10b06f1070e2ae870483270cec1f7840514c6027a061c3950721028e05180c314f104c6304804f002e0aca05bc3d9062101968e483308067007c03e83e90c5218ac2d381dd0262007c03e85d30b9618ac018803300ca41ac05b9101169a1b2c29b86a3073210fa032c01f00fa077434d86b30492019409886a10d9e1a9c203869f1ea219cc8dc81c30ac244f40c9821310451b3e35985d30b9618ac00f803100660f3c8808b4d0d9614dc35185ad087f0e5c255877b0d59077601981fa8263007c03e803303f618a431585a70d36174c2e586290c5618b401886b3087e142429b837b06921b2c008906b16c204c4350869f236a077223ec60915f22bf21eac2df0bc618a433383d487b30db40ac8fa6862315fc62a915511590b4e2c38a648153137461885e305b2316c23e8cef0b520b4c05483d906221b3c44946218bfa1882007c58109ba003c0ac4b0789b615342fe9147241503fe01380fe878723141e14aa184d60b3e83f82ce949b013c56e4a4989e232524a7c5810bc643f21b8c60509b603ac867836d241636841b848ff91fe2bf214bc94f135107860f081df0069073615785ff0571000e0e682970a3a0a2c0014013831a06240798012875f0ebc6c949438a9a3eb2252c0170029))) (q (q (ReplayFast.packedGroup 6 0xb744148c4110a20bec16642c78f060684134821f002e1e0485d86fd01060b1c41e88bf118217b42778851091a0f5417284a70aea02bc45a849910e50f563248ea907a913be04380890e4912363de849f11050f562c38d030fe50b1e0d08c83012a2102134c2dd043e005c3b0808b0112159c2b4925118a616ec2de87f30b0e09a446082c70cda22ec24c88790676126c3e242c799063582134c7430dfa021c04580890cce18046ea865d09460b9417d848d058e21320d0c21f002e1e0c3b086fd010e022c04481a10ace494462987f30b0e0f5441e880d118209a4333860116f621421eac76118a6161c04492510fe6022c2b485bd0ace2bf42e787fd0dfa199c1ea86010cba0b9417d8b6b09dd173e40b880307aa173a0d0c1a10e63221c24888a68343021c4cc81a08e37124440541a18f9a087c00b87830dfa31040d088a3109a2bf416b880f10810686248849515fa15ec44185e303421ed236cc6d90fb11bfe4b68c4110a51b663e687830dfa310440f87d48d87087c045808918721be2356c21f044a19361d586108c83209c24888208b1b128c622421f843e163424a849f10fd17d64538c67112d16363dc84910f6913be3d6849f108d087e277821f10810b0612782c088b717fc55043f581121b6c10e43e587ea31c217ac0a502ba033210fc0870116022410f82f507ca400c0be8f87201a116c0a0907487cb231c64185e10cd202641f242f58bc219a44638c8301320f9417a445b8cd2320c23985f4843f022c04280890ee2087c16d87e108b61244413445b8216124422d884c843f19a43e6858d0fc21274085845b1002210c62b80850112042c10f845b10a1163684a86690bc21f3432088030b1a21ac249887e8c831274248887118ae2eec45145f5918e17845db80990bea2184443888310d630f41ac854721d117d60458089093a21744398c7310ed173e24f87a48b1b15ec62b8887110602140448c3d0db22e0a2baca470b923172277c8ab0922222222dc6ff18811016275832d8c12066a15ecca705790cae1f185748593045400087a91f3508166488c930c8103e60098114817b04549008b4f16f2002404c4081810210aa058cbcf099d0206195808108be115c4da845b081e24aa040c0b1121e0202058c49d01030204195912d12be25e44e082650bf2048c2108aa90e7e112c2518941138d02062f0866b017a0b2404c808103ca0b7c08d912d0656056c2e080b101f2048c7e68fd7128e08641fe8f0a81f307944c38973127a1014102902e816319ac2f08bbb13ad0206195842105920cb4058808101f11116091840481f344b419682df0236056c020811701e60ff479940b18cd6178405e912d06560b7c0ad8bbb10ea25a44c189410162128c32640818cd60204164801b05be178407c921b16c20cc21efc40f10810cb616f80138362004a164c6ad0096452a05ec2df0cd6315c16480bc8657274424889e0863b354c8a142bd85ae43fc5b782d083431cf442040e383621d7411b40bd90c61ab2040c0bd225a256489688570102204405e80e3017a258424e849712ce103c4af40e3936a258c091837f08be030c7f991e91f4903265bc9200817b19ac87580bd0192204404085391a961bb43438b88817b19ac875912d01c6154c4c1912d0cd6204406490eb12fa02f42c883550a72188c2f284d309de26343a8875321761c6c3b68ea9034216c41728445049a3ff419682d71935038e8968081102202f442b90db108225dc42d811521de25f2064c8110cd643ac07185530da6188c04080c9141602f41aa85390b96178415e917b12ae02644a642bd91ce282c6a78d5309dd038e420808110b6038c08a8f9681c71b4c42f40c98da644b44c440bd8da644b406480bd24da2bec42d831c817b19ac87580e30aa602f2071c0c9225a260c0648811010219ac896832b057a038c202432b85ba101440240e38cd6188c2e5912d136e210442d84a08193204433590eb0c4603242a9884110b6360c13280e30e62251c19587a681c7127c46d8421093a17d446b832b0175032633586230b9a17442e790eb0bc2439405ec66b0c46173442b858d017a1b0c07183df04b902f633586d310ae163431185cd225a205424080bd01920cd22c6c9b50722163240aca2f0a092046420885b10ae279442d8857124612545d740819022205404048119022236440ac8410216216c24f88ce9023216c42047ff80662cea3f5c8db093e27423e3c5450a82278c0918be08f3f2efc5e1478d833a01023c3c945049e267a0cfc19f1f6d19461b781f10ca11dee516801714611d664b6822510f91d3e60f892c8dc703ac55b461f88e619a42a9861f039a43aa36ac2e109cd140e027860c878717b4151c7850df507ee26d854d10920a8c28186d50dc607ea07fc2ad07d102a605480ff0785042615187588197032c084810b119d0d1653383450a3a1d3a3bcc47322c11dce471849f13b1159650e856481ff199c07f43af875e2b223b4c39509651d962a285ae891f123c55b44d781f6135a272c4e51b5d1d6626d89428597069c16542478c7e091a003c007189d1d3e3018dfc8e3f0e543ac40d38a9a034a382c30d0c5600cc5e544d185d21342381c5ed05d61c0a151c54d160e03ac151913c8e07089434246f9809e27a2152c2ad054903fe16e82fb01fd0f0e19d83c28693) (ReplayFast.packedGroup 6 0x153c7f084db072605ec89483b1075218945ca8e4517b238a46cb87ef14e905ee7f08b2a806b00d42c383ab104903f66d980fd01ea3fa409a8f9a8227136c7f085790d4e0caa01ac54f07260ec41d590a88053181426d826b0c5a178c7e940238c0a207c135905f0a3e157412d89b50052008c22440298aba129c4da881f08de1464135853915fa15fc0d98355006a023c0148b1105aa044c14e84710c221e2439490ed074d00d62ae846f15fa06cc1b6851908fa18b4135860520be07e401a89cb06062bf4577884080ab0fcc2b7402389d6147c0fc905f0c0a09ac3168b4f1a3a488c0fb802303c629f401b8055151e12cc06a8eb91d760ce421c83f102f61a741b144b3827e249a224cd1d0891129e316826b19720c14277446f903e2d6412d895508de0b9440f85390cf111be2ae8d8b04d632e43028d8909b6272c13582d5219211ba224cd8b169e07dc01188f886b3181443343119aba3002152c359125d083e31086371c59077632181dc8353069c0d48e3e805f07744f881fb13f20c4406989f3005e12641ca89f9072207ec1888543134a278422f837f054a096c17c820e854b2594331862904de231446e8993020e1bac59982e50dce38fc66084a30891083e1079088805f27e40fd8311005e0b94182896513f226944e9899304ce2aa4152870f05f20c62188c9f90bf6489c3d7854d13c212642278965094e25fa0fdc96503f607744f841fb93f2020424c839503f612cc188897e8967126422789e1094f09942fc812313a61084554873f089a0dfc4f94311855a0bfc01741dd83ba274a152ce09147e10aa0eec1dd054a0c444fc42a5893227e42a382a5062a0be424c835b0a8e27e43238e0709e90a9654c84a714a5077615289a513a62594040844f0932381c0ee42a5934a274c4fc82a512fe126424b835b0a8e13ac4f789f9010217ec24c83950c521b5c4db836f1756048c4f044a988d60772253c24f09e229243878b86868b26e41a2449b8102489a24cc49910810a9e6fc82a6893310b44da44818c1a1e0c89891e5121510b62078afc87ff0b6c1ee43f59fc22e3a1f1cb2516ed0f568f290ab15790c4624e849f138a28fc46e42fb885a0202017c6630bf6197c01781fd14650be6483894a858f38ac42042c585b64252161cb9d07c5086655486ef0d621cfc39c8980842f085c10c821b1ac5085e68b82171a3509a65b6872b043240ca12bd21b0229087e0de81b105ba07ac35e8a2f046d06f61ef8afc809b0b7436f866b1b36367c04091110b9a113c0268335065e095c172821f05861d540de8fad1ba614ec13442c389023eb4259421f85ba19ac8888d9b0b960204525821f08e626dc3288bb7062d087e16e866b2222292c19782e5009a02042278d9f0dbe09a4100809d0a1a14ec422821f1ba509a64c28a1113ce27f40918cff095216fc3a0404d85ba19ac8888a4b1fd20cd480e825704d243c402681331f3509a616e866b2222292c364421f8622168a10ec589142507b60e883e083cf275457e415d85f2057471d41a196a2140204dc5f30f2d022e64e8c0f027a31ea044c0af16b9021e4b68a9311ee2acc540809b143d021631f83ff098e3c3a007c21f001e1e0c04285030bd61f9a042c00f0f06087c3e885ed0df5020e2d689e8801f0214041821f04d2003c46282fa801f022c04381d1010a09a4604800f058a020c10f860901120f5430681a118ca1e7a0d0c1a1049a079c2c3883503da2232044c0ad0115021e041821f010e0b1c8988089104237e441a4089810a020c898821f118a1be428190b5105d021e04486fd22620684043821d0586310440c42c7858e1244042913104d219044628df9107502260448502858f12440419131043e19044588df90df220ea162c08501160b140568268858b124424e8870843b206c6fc883081131bf48988087011216e416282771035020e37e808b0106087404283f510d60b1c42384990152220a24cc21f07ea0874435818b009e02143c587151042087c69a849887eb0874042878b0e2a44c424883f5093607442538641093e09f468a87b8894f1244438449b892221c424888a30933022c10f81a104d233e40c543f589220214438808b010602a413440858fc21c6c04283f50341087624e87e083cf022c2be85708117022c0f38877093a221a0f3c21d043e08940f3408b843a087c112808b03cf126461e408b843e068418a8015010e022c25388cb03ce22dc33286ad114e1e0c37e87430dfe225c2c6913283cf087c112821d12da3f0c40981e709361f020f3c21f044a08740f381a0894f087c0d08315002a021c37c87830e86022c2fa421d843a1fda24cc7630f0a193210ec21d043e068418a80150d861ff210ec4a70fe61ab43c186fd043e022410e85e90dfd08762b385e3094e1fcc35687830db6087c0d08085011208742f4881317020b641ee88b7093612643e0833b10ed159e25387f3043e02242f488be89df09ac6df924705aa18e46f1870a894f1ab43c184a7043e068418a8015060a09a2253c6ad0f061cc43b08c530b0e2e9c42041a1843e068437d821f03420f54246c04f0c990f5610f85ed0bd620e217dc6f90ff90b1e620882084d31bf432082c7188209a2163c6fd108e31043204269892221320d0c7830dfa1f6410f86d9002e068413482c7129e199c1098b811906)) (q (ReplayFast.packedGroup 6 0x180c30085fb0bca170c05e8afd022606843fa81db03e6074427041f383f215044f381f317f507e6305878303e744c424882a683b7103c13d41a1817a029c0d085e505461dbc11288ed216606e20d0c841022606cc57e8d6b017a01ac33286010bca1734314826f01520f840d081d109221202089cafd017a180c0c58e19017a180c57e818b064602f403584550b86180c42081b315fa1794332818b03b61f943c587150f021bcc3c186fd0abe447c08981f30fea37740a6c14d05ce2cf414141f380d602f457e86030316306a0edc0a709222d1a0dec8fd093a12440eb8a4e817b17ec5c78841081e21040de81b30bf6199430186010b9a170c26f80b10af2138402882b5017a13320dec1f90bf6180450781bd136a076c870806b072211ec0f941f98bf627aa0f9c453215d06ce30181b303db029c00a41b38bf601ac0d981e389222aca0d9c5fb00d6180c0d9849115ed06ce2fd806b036612445eb41b38bf61804507821d04ca17ec3008a0f136201ac2f2849109322fe42a1837f095d01ae2fd89dd00d62bf207ec60d0f061e248988687036501ae07e80a7108201ac30189a1002a199430085e50b9a170c0f3860d0f061e24898868703e61fd40f681b383c647940d941f58c1a1e043798783226207d450c8809146e352c0a68283008e2cf20fac60d0f121a1c85941f380d6029c2f285cd0c02079c07e89a10c1a1e2434390b311d9078e3558a1881fb210403586650c0618042fd85e50c52084c13781f3014e00542af81e303fe0f84158809d03a203f4306878322621e9c207855b20d208346fc896081fb00541f08e050a8203f20f9c8410c521994035826f0bf60f02035c5fb13ba07d439b8603014e17940f9860f0f0607d400a88410cca18042e1842b037a1b544da854900d613c4192406b80d629620f9c603014e005442086650b8607e421586d5037a20244da866103e507e647e81f58c06062c4eb41e78a7215042a58b4116bd078e2e685d118ba195c62d41e196da09a42928f30839318a416141a18a722d041c3419385be1162053c0a7108105ee59184911639058616f8c9f1e65029e053842b0f760584304817b034237940578afc82f70c041e9416188561eec57e8aef0cce0c048e482ba814f10ac17f8d1110821eec6bb881f1372301457e82df2392097461680a72422166a0aac629173a4562089c10f1e7903f64c289ab13ce265c0e88df90dce1bcc44040dd8b0213748658915144a31b206dd05b10f6103417582650e2a1bc43448319063637e488780db032e03f204bc5531c5500d632181e10f121a1c9064029873e0e647684023812e2bf401a837101ba207c30482b90c12008c01440978c0a136c06e80970bc609ac16c85810226013c0aa8afd067621041ee8e21135a0b943f58793218212b40b0849f11b905862c58bb082ab18b42f1832701520d3a089c035107d037606e811309b6181424687890d0e1e0c898804f15fa15fc56791e503a21414420816102aa05ec85989a482f721043c587150922064c4d0920f12062b120aac0dd15fa0cec177815482c344c459981030dfa0b7c4078b5d07ee297442c415581ba2bf419d894a81bb044c06e81548013002404a41559322236424687832262041c59940dd893e124446e4035806a058426d81e70a9e3f8408980dd0c5a09ac1a98cb881bb12343c1913103a247940aa846d01b905568f28b0b093a2c2206ec48d0f0644c40e8804f169e09dc90085b9233207448f2827d2472242416f80dd030e332c4994035822612343c1913109b6079c0e891e51fc200d404b8154806b0eac2a7804f0c0a16041d784ab09b61a9c0e480350bc6267451290f503ea013c255860905721b1404a847882c300d418a8bda80a31af402885048227210457e811302c20b940bd854f03e6078c26d8605009e2d5c3e990c312e1078e0b0857f022605ec2a781f305ca013c2718b5682f7058426d8605009e182447f817b03e6078c371920b051e11ec85441e3822605840bd81f305ca013c0f1896d1e8623d20f1c4db0bc618143158579117a12c43f68299166905ee089816105ca136c302804f1fc200d4147852f0b0e430447a4161864a3f840f9857f0226136c302848d0f0242ec02781d906760dc4537817b12da1f4c0f184e302c1078e4b284ad09222a5a0bdc89f244209346bb82f9095a2b92089c48d0f121a1c027811302f62e9a089c2ff0cca18a408981d904de24ea0f0c04f13d227b428141c998622bf20d9cdf9054e124455d419384260be4248908c82f7161c2d74113809e180c4208665151a18442948a83021b1244542400f801e0d42080c00f041501ce007807281fb003c44840b9801e19c2043c00f22b500d62a78605058e00d402783f4806b153c7f084db0bc618146d9803502f6139408980fd041e2d2456486551f5a0d9431f819319da2ae44ce810101ea091c87f8f9b01720f9c0438b7d021903f6089854f02f600d40d983bb04e2189407e889b08ae222a07ec54f02f6044c01a81b306d60d9426d8bcd03ee3b0c2728db30bc6181467680fd133906ce26d8e4509fe0d645ec863f0dbe41f43bb8b5882f705ec2a78db309b6178c30283890a5622a40d98579217e26cc0f081c88367153c7f09129214a153c7f0839509b613ac1da83a91d862e54722909b1c520d8479d417b806a) (q (ReplayFast.packedGroup 6 0x49c1ca81db192e31ec01f82b50032323c13f8293027632220edc5e10bc601645bc8127078a006431e86350572076c8b3833083b7050c664415d824e178c61b8c47078a2de461f815d182606046078435087a48fc62141818bc603220aec5e3088610d40648c0e824f26d482f815d0bc62adc87c405980b2369402ec05d0032178c31e863b03ca2adc1bb83fb0465016600c85e30bc23624615803f024e36c42ae8557078a0e542848dab00b202746ac868b231245e46b340598c7a18d431d80590286081209dc23b0fae3562093c5e10bc6088c420840f044a28244ee835d139d0066093813b0032178c2f081eb0446311a09dc13b0032417c6da81808277006482f8019136a178409d8ddb073a11ec6f6413b803226d42f083a5073e11ec6eb407180e204ec2d34181803226d42f0883308f6372c1d18dec82ff00fc01e8d2682bb16dc09dc13b030230da09dc399073e30ca093c01920bd00ae2f185e10445006609380190056023439a8cfa80b3016417841378bc202ca093c63d0856004c215813b026e049c60e8ceb02ba07d2093c12708562bf40f1817f03b607720f1c5e1081e02ca0eec5e31bf5076e0d2891f0922471a0d2c961092225920bfc3c521ae342461f817f0272332209dc63d20ca2e9209bc13b026d05fe31e8ccb02fd04ee6158cf70c7a18d431d81db027e069410280f104ad04de67b863d0c6a18ec61581db027e1dfc10241278276049c1128db0824f049c09d85e1056a013c68781dd0c7a18d431d812b0efe006c1ec9109027e311a093c13b00be178412685e30c7a18d431d9207026e0ad4190804f091a370c68787890d0e049c08a83d90f660dcc0ee81ad1be219147e241278bc20ad40278d0f0c7a049c90d81a503b9049e2f082b5009e343c09381dd83ba333a09bc05f1b62013c216813682bb33ac2f082b50c7a04fc0f18c85034a049c12b413b96a207e490380e70c7a18d412e813b043e0cbc0d581da8277178c2f089dd190e042c7a392070b9218f415a832103fe3f7c10580f9022a079c0ae81ed16661bbc39c813b1952306409e820c8277178408581ed16661bbc39c85e30276304c0a2820d941227ac2768bdc8277178409d8139187e11e42078b8e8417178c2f089dd190e042c6408c7b027630445fb8c9c83ff178415a863d034a049c90d858e83f3178431e86350c76343c6d881dd056a333c0d281272436045450a83d883eb078c09f877f190905d631e86350c76311c687813f02720f640ba8cce83e7013c15a41ef8a663d1a0f6c5e1133504de31e8635065e06bc6d685e30bc204da0f3c5e303ce304c60c8c1d184a30420f3c5e303c632a46758135184a32020f1c5e3027e04e463d80c91959076e0ed8cba83bb18f431a863b027204cc623910707b1076e615813919ed07562f08f46837b3d3c64241b384ca09e489882eb0dea34ba0d0c62d058905361278be4824b164452441138246194c37b85d8821f162c07e40b79e2a036a049c2b31081009616d818d030e024c0af822103a2009405b40fd8f32453a077c2e1039d01ae4b080ef0dbe14e423989d703ba178433280fd13a210940358c6513b6121c26a897b04ca17e47fe884f03e101ae36f87e30bc219940358629085602644638345138207244ed8b630cf63f8a07ec47316a903be4eb831512c2251c0f2825b049e075c819405f9082017c21582e10f5603f44dc80ef14cd03f6035842b00be03f433281ed0daa029c632862904de182415b812481fb19940f686d5014e3194314826f0c120adc0c487c7197503be053860901dd03b617089a706de2a9c645405f8856029c035805f01da119c112860d0f0644c40878113029a03f40d08a691bf2062c0de41a1814e119c30686650fbe14a45a3414d8cca0752089c0a701da0894233860d0cca044a087c665158e14a451440fd893211a40f681a1014e119c306878322620f54275878b0e2a1e0437986fd0abe2b2c08780fd1472053452140fd8cca14a44d240ed8366017c0f680a703b6124407684dd01fa150443481e708fd03f6275805f014e26840f6855f0cca01ac30680fd0a52289c21681f483b7017c2f585ed09222b620d9c05f03da10ac0d0849101db017c0f68665014e01ac4d081b30bd603b456f8a57153a093c21486090a721e7c464859f03de0b941f140ed80be062c2a2860d01da1e0a0d9ca51152e1f7c5d141a18bc615e41ff405f80d6017c33283050cba161c24687890d0e013c05385b103420bbc17c41a1836610ac02f82db091a013c33280a700d618a47e1852913422cdc2488c5703b5017e0d081e3036612343c19131009e029c0f98b3304ce07e402f849914da294c23484311b9a008c535405f814e013c24681a10366078c0f981f904ce124452d805f0046296202fc48d0f061d84027805f090636e20fcc66500d614a447d89a083e7199403584850a5226842488b0e83c7068457e90bf0f35076e246804f014e34645a341b3891a013c33280a700d606cc24881d594022a120d9c06b03aa26820d0c0a7065903b619288fd09e203b2089c06b134214a4529410d88f62d9205ec40f06e901ae05e8325017a01ac08685fb03c5043605e806b0c0604340c58491155904362f28601014e2104332806b036602f4314810d04de0762086c10d09222abc3678a1a817b06cc03588410cca) (ReplayFast.packedGroup 6 0x1e9c0b580770d2e46440648e7080bb00ac1d48c37067e100c01f8c1d0032309c1ca800d07d60fec60580a10d2e1a4c8c88717195639c41ed8c4b0a12335a015c02b0019010e00685e30bc2088c01f80190c7a18ec117804280b330742768c32808701642c3844f007e18ec0218ac300c2017463c83e5003e15ca030c00d0c7a171431a863b00c2013c4ab8ab500ce0b9416640678bc6178455a868f002e1dec1768a3a80c317844aa404380860ec40068001007e00642f185c30c6a178402f865f03363d3c18a8beb1a3630746948ceb1a2e34cc06780e1047201840cb8409010e017600c821718c6316410a8c5e80b30ec400685390bc6171c2e185e100b1010e1d8800d0a72178c2e385c30bc2010c02cc52d1e8d010e01f80190bc618f431a85e10c761afc198822f0335003e078800d80860e5400683c5188e00fc1dd8049003236746ac868b0e3a003c2f08059099611e202cc3b1078a376c1dd8dcf06720e5431e86350bc218ec6f8840907060e042848447199e06ac3bf83d900b216a402f882d19ce11e202cc1ab0b86172431a808b0cb60a746538118801b010c01f85e30bc200346f68d31076604a42ab400d80ce010c007803f001a01e406883bd009202e41ca81010d161c748c480e9072a006402c8d911a7e363c19c80d480b30e547fc805d1a920ce473886b7070635446ab840b012201646af40b9807e010c0078067001a01e406883bd009202e434583950203051400c8d5919e502e600c863d0c7608bc1de83950e3a03a405c8d6d1ae21adc19c8e711afa0e0c6ba81af0816024467384bd1b0903a61ca8d291a4e0ce473886b7070634b4699840b0122016469c40b98e3a01841ca8019038204046c88d8f0672221405c844301d21f2c65b4101872a178c2f080d90472085403a86910dca095418a820881a30e5400c8d9d1a6e0f346ed80d9007a01d4345871d1ce2379c068876680f300340338043072a00fc00c83b30752367469b804901b201d4345868d23121a547fc8d5b1b020afc2af891d00f237dc2b08de680f300641d98d9d0f8612d41f580a118e900360338043072a00fc00c863d0c6a18ec284807907660ea46a38d9d0092036403a868d0e1200340b48de7003e0cdc87183d9086e0d7c1f583ef18ea08bc6384079808604041e68509001e04dc207807903fa022c2d4890d17fd0406284812680cf010c2168137187d010e00785e30c7a18d42f0863b00861574687813f02720f646d89237199d010e2f185e10aba311a007c00f0086311c1e2905e8087003c00c804300ce0e541e28d9d01b22f5434886e50262343a033d05f1b62006431e86350bc248d202ec0191b223fe46a64043801e00fc2f185e1020a34da007c05d0a1200fc09a8043072a003c60e8d371a520ef40248d270672019c345871d23120e0c2058d390a3a344c8bc8d1680cf00646ac8d1a801f003c0218c47077a30cc02e8135186e00646138129072a14240338c211ff21b3439386b71ce222146218c3b088611440488c13082a04ea033cc37077a30cc19c8067185e0e54284851d1896102c1c191910032309c0a181011831003e0218395026a00642f1863d0c6a178401e800f1b2236ec06c80750d221b941988d010efa0822007c043001e0ef40ba400f807a018402e8135008604a41ca850900320f340a08db71b1e036403a868b23123fe46a4851d1ba2102c0078cfc8283050400c814519e5050619c803d072a14242e186350bc2036403a868b0e3a462435b8e7107060e1420584430882114420a911301aa050428e865d08c2285a0a0cd511aae32c4048813b835a0332094c3950a1200646f68c3f1b32375c1de803d01b2372c03a83390d161c748c48383081637bc28e8d5501ab06fc34c4043826a00fc2f185e1136a04ec021855d1bd9010e4da803f0032178c0a08c27185e30dc11e8067072e30cc1b783f307f60fac61d8c0b0806010c06a821b0252050e0ca8c18828326d400c85e30c7a178431d83a1073a37246c8836f07f608dc635821b0e3d04ee60e8d29073a34c209ac1350bc617841d9855c826b311c6f681451a1d03466c0855f057d030e12980a080e3006406c80d118c5017600c81271b3a311c01f8d3701b2370c02e80490bc618f431a85e11a1e0cc403880c30d221b9419982130335030e0618074826300646ce81311b8501c600c8d9d01b201c403a86910dca04c64258d80824f178c2f08556809305fc6198049183901762f185e102ea0ef42aa403f80ba00fa045c4bf0b3901660d78ce7097900fe02c808b007e14e400c85e30b8e170c31a85e11e8e10ac2998d0b05760ae2078c5e303a903262848f46807f03240458127076230fc6e5803f193a48040788cc90272342201fc03f072a178c2f08f47085614240988135199104c600c8d990c7a071c0ad8d5504fe04ea064c0c90302303c0a08c188193178c06481450286320208ec1311c25022e093863d0c6a18ec04583b30762311c6f6811d07b24804078813d199d0476093808b07660ec46f68143188d022e09383950c7a18d431d815d0116373c6ed803f067204740ed83d8838f00642f1863d0c76071c5a281e483b704fc687411d803236742f18c251ab648046ac80e90d1a08a46c0408b824e178c1e28b7903b6480408e81350115076e2f180c90bc2178c02c85570a12))))) (q (q (q (ReplayFast.packedGroup 6 0x75c420866900f201ec08584a904fa26d437684730e5a015c03b85ff1c56079417c825b0a7240d4219911880f7019c0308baf0b220da203cc04300ce075c5de89b50952274a02bc057227d01de275806700c20bcc0928af280e700bc57840679082252c0398077136a0034033802f008619a421586d500c210ac4fa86810a8e162c1a68513138901de021807300ce11cc53f842b05c2018403b82e505d2116c4c9407780e6019c02185ff1c5614e45de806110aa27ca033c06708560b8402183150856056c23982af0eaa0f2420f4067801a010c334842b05c20184321831500ee019c04c8bbb04060c3443184c480cf003403b80430cd210ac36a89b500c2019c1758ad50a222bd2033c9b500c2019c57a8ae90a8e17c43a5406780c201e4089806680f32e7c24e8b9280ef0034021866908561b540308bf115e2044c5e84073801a01843218315008610ac275802f108219a4039826f0676160430f8c4d0e0901ce275802f00c228a4529810b03662982038c395008610ac062857f23fa03ac55e869f15e6150c390406180c227e2017c073129610ac017833b00e100be420807314d200bc47e842b05c2010c33481cf007e2c8a039c841008619a4215806113f227c403985390a9a27cc2f78591120a05343b5899321760b6c13581a123fa33942bc806680e7010c33485ff012e084c21589e113a617c470491fd06e2264c4f98591029901864208643005f00bc021405d85ca0b4a021c9f700be010c4fa89f7008608944fc805d002a2b3424640399812334c01c400f85d2003c7ff404380ba27dc030897f134a17b44b283c30f32010c3818f1520b6036c2d6838c80c301844f88073085601d619d8afc80e7252c4fb805d00e601744d24073833612343c48687009e1aaa030c05d09d6066c03081d100ba10ac1fc8071938a12744e9406192ca28144fb405d93ee018400b80a713f201744a58a4d12c9017600689f700c2029c4fc842b00de27d41458a4713ee018400b804f085601740e88cbd170901be00b804f069a2bf2030c42b13e2024c030406795622ec2030c9f7014e27e4112842b05be21043368b6913e901764fb80a713f22594917899280b30b7c4b6822500de19b45b440578dce42ec5cc887a80930d6c4da40478aa617fc715404380be27e201fc00d109d00f600487a68077162c43e874901f900e600a82d905a202b434182f50f4d00ae13c80198dce44c485d870f15161922007c5e72182481491786850b2a011c10a86c0801b003431e80f90032010c007802b001a178c31e86350bc218ec1e483b5230e3d1c6ed8ccf0b2e0f6200cc00d00860f24021800f0056003400c85e30c7a18d42f0863b01f203941da80e3230e066c7a38db107b22c7c0658d770aed003e2f185e10076157401d8039005600342f185c70b8617841e583b90aae14dc0078daa807700ac00c803f007a00ec6f7403f8bc211ec2f185e100ad00e62f185e1007200fc0248057844637b2024d05f007f00341e48039005637bc00c803b9b3216b46f640398072003407284cb165d00e60068bf7007600340728cc91bd600e41da807a807337b40158def1bae461c01c403b801a03941e4807f001900e6223850b13cd00ae00685e30c7a18ec015870703c900ae01d8103007200ac2f08a15001a17840d88b5d057100ee006863d01f218ec00c863d007608dc01c85e30bc206f201dc1b1001900e602f85870072128c01f80490cde00ec1b94049805617840f9403f807e010e05f800c807f00f4015803b022a32742f1811d00760454006863d0c6a18ec1e483d8807b0f1c006403b801a18f400940399082003431a8bf7099d00ae00685e30b8e170c2f0802b07920ed46d881ef001a00ac1e48db1077e36941e38dab03ee00ec68f402b8bc617840e1400f85260ad2006c03f001a010c007802b187e016401c402b80860034007803f003200ac6cc8d1b1b1e00ee27680398bc61784298402b8056178401c842d016500e60158395007e003c02480d9001a01d43459189008614e41e68d31007216b46f7891d0abe0afc6bc4039807e010c698800d0bc617846aa8f470a123fe2007c043007200ec0078de08077015c1f980610f4d003e0158043007230fc00c8d99007e34c401e83a91bae003444a8509001d00e601583a900320174033803900e2035c6794039807e003401583a90bc600e420c806700ba00ec01e8073028a340201dc3a91a5201cc01d8aa7190901ce2f185e101922252038c03f001a00642f185e11b22346c01e80c90e4500e6033805d007e003401583a9072a000400c85e30bc20fac20783fb082201c40c780391b22346c01e87230a76091201cc07100ee34a462c8403007201cc44a83d7047e08f4284843d1a72348c4868d3280ef00f46ac868b0d1a1c5c34a80a118d62254201833f0a12142c1ed8cd718ed019e02e802b072a00fc00c806707d60fcc1fd8d2d1b2a030c637406780ba019c02b81451a09019e02e803f00560e543d38071003205ac0308d2d1b2a31bc5ea921d00ed01862f1863d068637d40c6405d8bc618f402e8c3b0686015c1f98df5031a1e9a02ec05d001a0064613802b00860ea400085390c6a01840708fe70f2a1074066816b0426130c60c84cf048606bc617406180ba00ac1d48c37007e307400c8c27072a00342f185e11816) (ReplayFast.packedGroup 6 0xe6c56082152085025604b8095042a3a941cb8ea0812f39fc10a8e9e812b3a041cb8e8280cf124c4a24045833a3852006ce150d72000489e8b4f1a3a17ec3148bff096e04ac02090f5012d000631486690132019c04c8001001a2de404a9145198206bc022812b09b203a2006c0951982000470a80990bf619a42c084fd00f635fc052841316721004184800c814b0254314866904de160403d87790002385466086d30102106c1858291022a1e3204ac0450132000436985fb0c5219a404a8659014a06442c0826f00f6169448a90bf1316104c06a80d90da20a3402040a5812a196425b80010132011455b8b79025603a41708de510da181a04ac0010cd2133a022c09900021ae470a4001813211cc35e80990c5217ec33484cb1056451403384d9022a000404a80bd1372034c52a8045122a137420980d5014a0a245ba40bd822a2d8c035c2af16e9000604c86290cd2019c26c811508e6132c2fd80ed019226d406180010c3a02f420d80e716b601ac066913316c62dd2066c165023e246c4938a7d027e3ae205ec4cb013218a4334806709b217ec23980c9018603b401f8583017a0332061c62906de269c061803f0b0602f43cd8274800311cc4da80010f66151c08a85fb099620ac36f91bd1265000608a809908e6132c07689b5000238c47d1839b1f51000600085fb099619a404c847301da18a403380eb007e03363cd8165019903ae3148067022a26d46c38b7903e2058c07540eda28a0e446da90f90a3614847228ab6814b17ec3148b63137202aa04cc0a501ce029404c808104c1026605284730836026413040cd822a2d8c23989b50bf6305408f800d1eee03b4066861d16e903b62ee89b4814b029411640eb8a8e05b4470406b80d62682074c1150081033608a8932814b03342398153148a029407480990bf619a43cd8189055e0c5a074c0cd01cb11cc80d40a588e6029451f841a819b29145ff84b701c20332071c67d052a0c445fe8243033e0df43f4839d1c01037e33e831117fa090c8138fc1027a39b206dcb1323c90036006815481b300340e440d5801a0d3a068c00d0da9000e0068002819300340e540c5801a0d2a061c00d19b902e600684e6816700343e440ad801a1cf2055c00d0ff102860068bba813300346634097801a1f72049c00d0e890246006875e811700341ee4089801a0262043c00d1261021600680f480f700346264079801a223a03bc00d1b8d019e006822a80ab00341a34043801a177a017d2391212042c4794025804a00bc2158841001a005457e857f0e7a17542e585d30bae074c1244025800e12444bd8025005e0894003849100ee1e0485d842b10822bf40ac82b31342416c2c38054804b00bc11289b5000e124403b878b0e2a1e0c37e91310db62bf4215833b217e017c0218a5f154a2b9c56585ed1082040c15989a105ce019c1278b2105ca009203bc05f13d22fa4306407380be3882021c05f154a37e4573403992ea1ad449e402f808626d4017860903160dbc01c846906b601ca01cc9b50086152403d89e90f0242ec3c187530bce062c0178077002a021403c8a77106e2b4c2be81730dd213440e880391575021630489b50086152403d89e90f021bcc3c1913103160dbc01782b700be01dc1758085054a423c1c5841a810b0bac2f38d4b0bb204cc5f6407b8086062c02f89b50a9219d43088783237644c424e8ad7215a2a5203cc05f14ee2b9c56e8a2680ef26d4021802f13420d6c234860903160dbc039c2b71741019e2a59164808700bc4da84710086001c2488a9c8087017c03387810de61e0c898804300e62b7c29189a080e7017c0338783226242b4191404380be01ca017c9b50086005c053802f00e72bfc2938bc4805f005c23880a700ce1e0c898802f000e124456f8f3d02062104006801715be0b7c05380670f061bf43368187029647740bd8dd911fa15ec1128bc0805f1ecc0178d4b08e9019e630872e80c30034042873c80b71244003404b95fa0034523866d05ba160c0448099015e35ec02d8b4303d208d2021c01712d100be54e8d4b15bd001e01789a513a6127442089c5001a010c040842b089e019c335804b136a07ec3218007177647f45568af1175a2f4457682652242042c09182191a95001e03082df10c619ac03b8313000e01ca03bc5c1136e160c05780ed0066490a003c00d0642058400383fd063d01ce0068d772392109c3ff80ab04620ca2030c2df10c619ac62b833b000e0c4c19087fe809710ac021806700c2012c335807305ee0ab417e884105be19ac62b8c4f084e2edc03c407393e20034215804300ce018402582ad0cd60bf417b82df00e60cd41138840809703fc025807c80e70794039806100860ab4215866b05fa0bdc03b8c4f084e01e606f87a080ef019c20b40739c0e010c03082ad1a420bdc215866b05fa0b7c0c9816f023501c6170886280cf010c4208473010201864d2802f805e259202bc543136900be02188410cd2015c0178077177a26d403080730a9a0644310834900e1018603b884100ae00bc033806105d601e445290ac80f3010c3348bad03221884127874d06922ec203bc057005e019c0308077175e0b0456d407780ae00bc03b897e80e3019c0388bf480ef042c03090ad0dce42ec0d9905b0b222f4a02bc0670426018418a804309d6)) (q (ReplayFast.packedGroup 6 0x1b8200ac00f001a00544208017004f0a6c4b4401785ae18b440787a6802b003c420800d002a0a6c33691fd15f90056053800d12d225c415980588013003c05380090082009c501822523f227fa004c00f014e239c3d188df0bce002446c8015044a47e447240158b02137462d88f101ba161c2a7833d1369003e00b8039006a005c03a800f119e23441e1879900be239c38180b720b61e2c041400f806a005c00a805f186a157c006802b12b2014c4b98225001d014e006855f022202a4250402b80560edc5468b1680570bac13283c300561c440bc4035802e00d401cc95d12ea00e44da80250a960a1a01cc01507a2074425d911e806b005c00a8035127a093c02f897b1312179c34d898500a626d42a5803880a73f845204035834a017c562826505d61c0c015810b1379005e00a800d0c1225a44fd89830336099400689a9085617b417080d10cca282c02982eb003209dc0e8857d0b25003602d8bf3006a0154252801700be00344d08ad3172222bc2c885871a062e2a01ac05b00be003402a8bf31722017458a8035171a162c14f87a700de268201ac0350b0e01aa01acbf3001a017c5c880351716340c02a405d80be2e4401a8b8b0bce12343c2805505b209ac0878b8d135a017468140299082024c01440739666234a006c00d031612343c180550b0601cc057808704d6435c081853503a22a1c6bd815f08c5021e0c5848d0f060154039800d2262036c56740738196062c24687832262003459980550b0621040398b1b010e024c0dc408780aa062c24687832262003413c804f04c614d40e88b330f161c543c48687163633840038495092248f4492400d83b200342d58054801b021c315800d00a9021e0c5804f091a1e0c3a9896d0eb2074402a8cbd0f121a1c02f923d08b901de16f80b280ab101400b848d0f0242ec3c187610ea6013c13f80a7062a015403b84d510fa2c042f3858b14421b7463e82730346071433f8489000d01de02a8953000e101400b8afd0af618ac027807700aa210405686e9092a23a203bc055080a005c0538b010bce207c49f893b1892251a02ac077080a210400b804f091a1e0c278875315fa01543ac862b0af602b40ec405589d6101400b8afd009e12343c184f11082029c580858b12da18ac2bd8007015a015203bc405002e01ae24687890d0e1d92015c5e700562262029c9e90f0242ec05b878a80971eec28b8d0715dd01161ab89b480872104020c075009500de24889dc805b11cc040402985b2164a006c8410007160c03b4001800611cc4da80010bf618a4265882b001a00a4461811521c605ac87c90f5008200b413f8045010a010c5538c0d022e0a2414c8037151e23e457580c1013901162fd8003099620ac020802d0052438c87a8913118600048a2800d08e626d400380450f62014c28a81e516321e6c0f8895b0a8e0292029c00308e600a487184cb228a43d4020802d008a1ec42fd882b000243e408a816b1226230c00689b50c5229542af856b09d215b403c911d0306100420d80cf00a62a3c53d88f90f1e2baa029c9b50c3a1da40f8895a808b176c3148cb909ba2952020c0290006438c87a8115099645142fd882b08e60004314830705b60684692805315de0b2c021856b14aa136c2c2402d8052000c87190f508e643e426591450bf618a4334802d0bb6010404890d509f214fc0354041822a132c4158629008203cc108804500cf18fc029404580f202b40c1830b0802106a020c115105635bc6068f0f042205842008700805b02140218117003a09d2014c42b0006132c2fd882b08e626d400080070c5200b42098067011a1e540a9902d07fa1e6c5778939034206a40628b750c3a24cc2b28029074604fc264402d808a17ec00184cb085600b4000882b001a11cc3148669008203944328d87226606340c2863f117235bc661910d01aa021c5ba87190c3a0a5c92f8932808317ec00184cb085600b407280410319021e7a0806b922a2952014c06b0052122c2fb402980523b62035cecf07323b52022c5fb0006132c215802d105611cc022841300ce02340a9879b127201aa033c1850502023c57740458bf6000c265842b000220ac006847301ca21940c6818505b622e46b78b4f0145010616d8b70805b1eec67880e116b9003607382a904b1000e24d802d1c2a000c1a083ad21f1000e3698e15005a26e42fd8629000604ac05584d7003600c427b8087081e0dda001c04519821b4c70a802d0f7e26e400680810002001c2fd86290986010407b80030556066408a816b077a1e5412c89b501be124c0714055892a02ea022ce15005a0ef436982891c2a00b48de800d010200042fd89b90c52096c4da80550f7e010418880f715ca010c22f84f714462bbc8e2402d80ce385436980810826011412882af005a33a2022c08100020114033841304be103c4da874f000e12444de4067808a00340408001000e19a404b81910ef226d41c8825b0e9e025403340978da6025c2c38cc1237a00040228081000e096c18884930f0d025e04086d31c2a0abc4dc80970766094449a90e30f19025e00380010102385429c80670da6003412d8099055e025c4da841519d1029624989c88133377c3e787db14921fc204bc0450e9e003404ac095012e026410a903f073a410204cd06d073a2b0204bc0950742) (ReplayFast.packedGroup 6 0x2542674009818a01da001c0030b2500060008008808f011c00440d78342002206ac00315c9034e00189bc819f000c0e640cd80060a5a064c00303bd031600188a08187244400440c194fe002205fc621001102f60018b26816f2d8c00440b5976e0022059c003165902be0018b30815b000c14240ab9c5a0022054c8c70011029e3698008814b38ac00440a380060e2a04fcbbd0011027684a80088137189c004409988e6002204bc61b0011025633480088127185400440918bfe0022047c5fd0011023600189a8810b000c4d0408180062352039c003061d01ae001830c80d3153400440618aa2002202ac0031355013e2a98008809b1874004404b8c460022021c0090cd2010429c8e2b0049010600f80350eda13c44a380d113b6162c1a6806f138100d6001801f0b6a48f44de80d113b500c600180090cd226840168031144e336485940318c9e03440188ae2805b0024012853b005900c62c5864f069a01bc569402f80060aba016cbbd15c1007e00588d8802b000c4d1401380062572008c1af0981003e55387b70012184c27b80848017258408a88410f4e000c0048107134206d4000866913be00144c8803f04b626f47b240039082002402d800b0102187400a802d0006003c1b78011008204540f889d7004a3e8a008c031001f0024001805b002a002c00082ad005e19ac4ef897b13a217cc6a586ed0dce1e9c34390bb0de60acc23289db003e263a001c009005a0054040800b0c3a0004261805b00220ab4017844f0cd6000c62b800f0afe0b5c009867b13be25ec4ec8991028e16440b8809a80070024040800b0c3a0044001803180120794016801500b600bc4a389d703ae0094004802d0102002c30e82ad1efe47a42798a9080270024040800b0c3a004484a80ad040e004c005401f8b1601aa005c0730012012c0218115006a00bc005804f005a015404e8061059201347cd80690a1e3e4c0b48031091e04b47be801f088a3d22034c8e313fa06dc4c240618012013c1e28080809f00240258043022a00d404087fb1f2600dc3b9400b80120bdc027800a80ab00d4100404b93a2010c713403580860b8c004803510de002a01ac009009601546cf85390c3221bc021802f022a0184024849f1f2245ec466803506dd01860048043022a0bdc16b804b0cd6292c33d8f4880ab002430c80431b05012e00a80431c1a00ba005c009008602044208015099604545fb804b002e002c60b8316801700240218115002a02045fb8e251852201c0058f6701ae132c7cc819709860c540bb813903763d2435d8695013e0fac8868d870255012e7cc86c721f23e540188167113a001a021c04300120b7c3358bd9066900be0178324806700dc7c9402f8012020433581d905be013c23b886300961874156801102b6315c030802f0066256a025c00905be022c0259094809f0bec004400f809e00242bf88491c5a003c583404f801221240844045801200044204035801204544db80bf011900ce004896105be19ac024804512d2315c4af402f804a25a2009c0090102187430b844f055a236446888df119e09940008e2b11ce236c2f9812308422aa435886f50e7e0524232844d0896234c1bd8055094600d46664011801202043168629000e00cc23984b90022045400986af1d6a1684017815106e5004e0048081078e00ca008c6330026002488880330c66056c0038629010211cc25c862f0ce604cc2d090e319a200448ea875a8067002431986290c5a444404784ab0122010c01986a5009e1a8c3ca806881230454046408f801219ac0f58be700fd023606585a0806700242e986312222172c6cd808d09fe0dec01986330086218c0f286cb079e2cec873814e811b002439980808117218c1f44087892228f2041c1570496284203bceb721260164029909121b6423a03acebf2132017484f4073802a2102037c4d50b5e158c3b683ed16e5005e00b8f9080d719242d982e50d41019612787151f39003e89e800e80130024003401f82d24374018801f0d51017e762909d00ba428a015c4d31039005e712805d1f25005606581030cda2d7416f87bb0082061c070802b002a44e400d8aef016900560818b5d01c202b41fe8015005a106a00ac0150216005a02ec39b136901661ce89b480ab0e7c4da4053874226d2027c399136900f623589b480730e5c4da403786fe26d201ac81f057900ae0d38064804f329463e40258a8e26d2011c2eb12f900260048036802f00244b7401580122772007c57f06ce101a004d26d0011003603988ce801310ac004800d0c1221040078969002a26a40cd88fd05c212343c587150f121a1c3c19131009e003406d80af0b0626540458a0b002e48f450340178f2244bc4d64015801a003c4208009009e029c16f866d14162bf403b8b69140d003e4208009001e001c159866d05be029c027849113b62da44ef400f95fa21042078009004618242ad8009009e20fc0864009801e002400a801710820b7c05386090cda2a7a00bc00f0012076400b80a71936009401387a6804b26d4012854b03a209dc85586f123f62622013c0a71fc22c0c11280cb1131005e0068026802b003c3048015108200f400b8003022a0ad40658c92802b010c0074009801e003400a802b02d6010400489fa8057005400788410c5a000c3d34017801a))) (q (q (ReplayFast.packedGroup 5 0x193c2f8802b01ae00b4571857900622b7a016c02d0c9e035c04a855f006615fc29e40338c9e2b7c0508584805b193c3168095007e02d40548ad315be2b8c016802f8b1601ba015c0ad15762ccc373913121761c3c3248c7d1d52141c2c38ae315c2340c5134029808a2b12011c57d00510086218842f063a09e200ec27f0021002616780088037025c00440178126002200ac04d0011002e00588ea802701144ef4011805e0022007c009022a033c01780cb001e210400f849f119e0044052809f008e14e4471802b11c10046004821317b2093c00f849f007a3e2c0268f8d00ae004447184db0f4e433c2bf87ed06da472c0554011807a084c24f88e1119e02ec02484230b31003e042849f0101002602280111082030c29c800901322b1400a80170ab20fa400780cb016a2f64009810b13b202144a380d30b22006a009c96b002624ec2c8824f00372aac389400f802221040048099158a005400b83e90186156400d801d001e0484871875702b20e3c2d1815700bd00765ec800901323e243fd80550066035200dc3e91082002404a858104de045426585a900f23c0c0318316802b002404c8095017e005400d89d712d2042c00e82e1011602245cb401d8022030c004809917b203346c58f8909e6003c8718eab20ee017487c90788037025400880c30a72016c0208960802b007c71380090022032c08a8099018600547be801f012a113c2108d830092127424f843b11ae02ec39d803f0de2003200bc011012201fc03e80c7003a006c0fe812b160a01cc1504011802202dc096879d23d2329c00880fb002e0b540628eb71f1e04fc8094017825e00460088840802b1af455b843f21f2005a008c00917ee0c5c0048bf7002200240008ac509960084671804b00460052008c00100d6035c051800900222b1404c80b300da338c0338b7502be001c0be9201095a07844a440098012210404a809b01820f24058841e8013210406d809b001206745e7841e801300245ec808f00a200e4029803700ab2544127805480a7002406a4039807241ea028c00917b2023c1c8805101aa41e2028c08f0722428402c804b895a001a004c0db00a2012c6538009011e01640538bcf025a47a407d8de90b522b4478180c514e101463ce804b883e002600483c901b9002604780091082025404d804b0ab217342c08050801302cc047839100a621041f4809501ba15641378c2909fa13ec053823705b201ac004405380a601d2047c08f01b2012a02cc0a7158900e601c805920ee44ec75540dd81362102039c26b00e5014e06e8ebb00a6425a06ec03900b23ae206dc0c11081036604a884080ef) (ReplayFast.packedGroup 4 0x32f400f80cb000a127c47188d3001a17bc26982670dce008433f4005811a265400288e080030074022805b0001001e32585f11291000656280010012006c29c8085003e25ec069894712c232644c882db04d601943ba8034800321040008ac50012006c29c8011034a001c56782d9007e02e4007884100022b1424e89d7005e276a007c979139227344e1826b001d001e4208001158a001c04384910926021407789c0802321040008ac50012006c0348581002201ec00f849f119e020446988e304da16445cd4011801201a4027801b01a202d42d180830d661af469d400f8be200ea004c009008a069408580110122004c42080a50032003c0698025012a251c01391fd1255009e04289910e8e099c1208c9906f2276a00cc009034a042c4958009034a042c08190d7003d004e00481a50216004a007c00f0ced00260d2800900b60212004c05b0052002400c8947132228d4283401990820074014802b0122009c0048841003a00a40158091014a011400f89d1132202f403882e10be22ccc04e801909550026420801d005200ac0488009004e035c00f40278b02002e02189d6801309ac04880a501a6009400580d705b615e400482e506321c3c3869131217609e42dc802713b5002e007800a804b034c4eb8a2b004a0322015c04515b2)) (q (ReplayFast.packedGroup 2 0x1a002c04f00160014515400b93ae001624b840f137d000e0228ac5000207440048017000a003402d801f05c2105c00585810005003600081d100b632f400f4005808a0024030804f000a020c1ef853900b627044eb806f13b500160028009003603443d34005800207440118009009e01840228ac50a72) (q (ReplayFast.packedGroup 1 0x27648fe85ef0b2205344c8400180120004022800315fa00146fd8ac50036005429c81d7145601240858497093e31a44df80bb0f3201dc05084a3015e) (ReplayFast.packedGroup 0 0x34a002400d8045158a000c57e800100d2016c042801f128e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29729 : (runProg 6 (evenMask 217) (s29729,get4 s29729 0) p29729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h46 h56 h64 h76 h80 h84 h85 h87 h90 h103 h104 h106 h107 h109 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s29729 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4199,(R Z7322 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5176 u20 20) u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1975 u110 110),Z5842,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3055 121),(R Z6716 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4564 u106 106),Z7702,(R (R Z193 u76 76) u84 84)⟩,⟨Z1358,(R Z5338 u90 90),Z1358,Z1358⟩,⟨(R u46 Z2299 46),(R Z6110 u80 80),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3326,Z6799,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4958 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1589,Z5499,Z1589,Z1589⟩,⟨Z2608,(R Z6322 u80 80),Z2608,Z2608⟩,⟨Z3594,Z6900,Z3594,Z3594⟩⟩,⟨⟨Z686,(R (R Z5095 u20 20) u84 84),Z686,Z686⟩,⟨Z1787,Z5701,Z1787,Z1787⟩,⟨(R u126 Z2816 126),(R Z6486 u85 85),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3858,(R Z7097 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4275 u90 90) u106 106),(R Z7457 u80 80),(R u65 Z24 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5207 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z5978,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3119,(R Z6736 u85 85),Z3119,Z3119⟩⟩,⟨⟨Z270,(R Z4624 u109 109),(R Z7751 u28 28),Z270⟩,⟨Z1388,(R (R Z5378 u90 90) u106 106),Z1388,Z1388⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6162,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3384,(R Z6822 u85 85),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z499 12),(R Z5015 u106 106),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1637,(R Z5550 u106 106),Z1637,Z1637⟩,⟨Z2651,(R Z6364 u28 28),Z2651,Z2651⟩,⟨Z3645,(R Z6949 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,(R (R Z5754 u106 106) u107 107),Z1833,Z1833⟩,⟨(R (R Z2872 u103 103) u120 120),Z6532,(R (R Z2872 u103 103) u120 120),(R (R Z2872 u103 103) u120 120)⟩,⟨Z3966,Z7148,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4364,Z7542,(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R Z5237 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2197,Z6016,Z2197,Z2197⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6755,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4691,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5427,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u109 109),Z6202,(R (R (R Z2453 u103 103) u107 107) u109 109),(R (R (R Z2453 u103 103) u107 107) u109 109)⟩,⟨Z3491,(R Z6845 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5060 u20 20) u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1689 65),(R Z5616 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2671 56),Z6408,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3722,Z7039,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,(R Z5775 u106 106),Z1859,Z1859⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6592,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4107,(R Z7195 u80 80),Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4475 u106 106),(R Z7641 u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5277 u107 107) u109 109),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u12 Z2252 12),(R Z6056 u85 85),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3261,(R Z6779 u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4915 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u126 Z1546 126),(R Z5468 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z6264,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z6882,Z3546,Z3546⟩⟩,⟨⟨Z646,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z646,Z646⟩,⟨Z1735,(R Z5668 u106 106),Z1735,Z1735⟩,⟨Z2735,Z6448,Z2735,Z2735⟩,⟨Z3803,(R Z7069 u80 80),Z3803,Z3803⟩⟩,⟨⟨Z909,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z909,Z909⟩,⟨Z1903,(R Z5802 u107 107),Z1903,Z1903⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6658,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7250 u28 28),(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4221 u109 109),(R (R Z7413 u28 28) u80 80),(R u1 Z11 1)⟩,⟨Z1041,(R (R Z5181 u20 20) u84 84),Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z5871,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4583 u106 106),Z7716,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1368,(R (R Z5353 u90 90) u106 106),Z1368,Z1368⟩,⟨Z2306,Z6118,Z2306,Z2306⟩,⟨Z3339,(R Z6808 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z453 12),(R Z4969 u106 106),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1598,Z5510,Z1598,Z1598⟩,⟨Z2613,(R Z6334 u80 80),Z2613,Z2613⟩,⟨Z3610,Z6906,Z3610,Z3610⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5101 u20 20) u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1794,(R Z5711 u106 106),Z1794,Z1794⟩,⟨(R u56 Z2826 56),(R Z6494 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3862,(R Z7118 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4291 u90 90),(R Z7472 u80 80),(R u65 Z28 65)⟩,⟨Z1119,(R Z5214 u109 109),Z1119,Z1119⟩,⟨(R u57 Z2099 57),Z5988,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6740,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z289,(R Z4636 u109 109),(R Z7764 u28 28),Z289⟩,⟨Z1392,(R (R Z5383 u90 90) u107 107),Z1392,Z1392⟩,⟨Z2407,(R Z6174 u80 80),Z2407,Z2407⟩,⟨Z3390,(R Z6827 u85 85),Z3390,Z3390⟩⟩,⟨⟨(R Z540 u76 76),(R Z5020 u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1650,(R Z5565 u109 109),Z1650,Z1650⟩,⟨Z2657,Z6374,Z2657,Z2657⟩,⟨Z3656,(R (R Z6972 u28 28) u85 85),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5121 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1845 104),(R (R Z5760 u106 106) u107 107),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u120 120),(R Z6548 u28 28),(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z2876 u87 87) u103 103) u120 120)⟩,⟨(R Z4060 u90 90),Z7156,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4384 u106 106),(R Z7577 u85 85),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),(R Z5249 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,Z6024,Z2210,Z2210⟩,⟨(R (R Z3233 u61 61) u64 64),Z6760,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4716,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1476,Z5436,Z1476,Z1476⟩,⟨(R u46 Z2467 46),Z6218,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3503,Z6850,Z3503,Z3503⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1698 65),(R Z5628 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,Z6418,Z2680,Z2680⟩,⟨Z3754,(R Z7043 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5142 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1863 104),(R Z5781 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2953 121),Z6602,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4123 u20 20) u84 84),(R Z7203 u85 85),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4482 u109 109),(R (R Z7650 u28 28) u85 85),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5286 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z6072,Z2256,Z2256⟩,⟨(R u126 Z3302 126),(R Z6784 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,(R Z4921 u90 90),Z387,Z387⟩,⟨Z1557,(R (R Z5473 u107 107) u109 109),Z1557,Z1557⟩,⟨(R u121 Z2551 121),Z6292,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,Z6887,Z3564,Z3564⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1750,(R Z5673 u107 107),Z1750,Z1750⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6456 u28 28) u85 85),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,(R Z7073 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5161 u20 20) u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z5817 u109 109),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u57 Z3020 57),Z6672,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7255 u28 28),(R (R (R Z4156 u20 20) u84 84) u107 107),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4236,(R Z7440 u80 80),(R u1 Z16 1)⟩,⟨Z1049,(R (R Z5186 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u104 Z2069 104),Z5960,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6725,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4598 u107 107),(R Z7734 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1373,(R (R Z5365 u90 90) u109 109),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6130 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3357,Z6812,Z3357,Z3357⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4983 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1604 u87 87),Z5517,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2632,(R Z6348 u80 80),Z2632,Z2632⟩,⟨Z3616,Z6924,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5716 u106 106),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u56 Z2830 56),Z6506,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3875,(R Z7129 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4315,(R Z7510 u85 85),(R u65 Z32 65)⟩,⟨(R Z1125 u85 85),Z5220,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u46 Z2143 46),Z5996,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3197 126),Z6746,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z294,(R Z4647 u109 109),Z294,Z294⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5393 u90 90) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2425,Z6182,Z2425,Z2425⟩,⟨Z3433,Z6832,Z3433,Z3433⟩⟩,⟨⟨(R Z545 u107 107),(R Z5032 u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1656 u80 80),Z5580,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2662,Z6386,Z2662,Z2662⟩,⟨Z3666,(R Z6982 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5126 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u104 Z1849 104),(R (R Z5764 u106 106) u109 109),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6562 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,⟨Z4080,(R Z7178 u28 28),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4399,(R Z7590 u28 28),(R u65 Z65 65)⟩,⟨(R u56 Z1198 56),(R (R Z5268 u106 106) u107 107),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2243,Z6032,Z2243,Z2243⟩,⟨Z3245,Z6766,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4906 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1497 u85 85),(R Z5446 u109 109),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2507,Z6228,Z2507,Z2507⟩,⟨Z3519,Z6860,Z3519,Z3519⟩⟩,⟨⟨Z609,(R (R Z5068 u20 20) u84 84),Z609,Z609⟩,⟨(R u65 Z1704 65),Z5649,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2700,Z6426,Z2700,Z2700⟩,⟨Z3775,Z7050,Z3775,Z3775⟩⟩,⟨⟨Z864,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z864,Z864⟩,⟨Z1876,(R (R Z5790 u107 107) u109 109),Z1876,Z1876⟩,⟨(R u121 Z2957 121),Z6626,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4131 u20 20) u84 84),(R Z7217 u28 28),(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4523 u109 109),(R Z7669 u85 85),Z141⟩,⟨(R u121 Z1279 121),(R Z5291 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2262 12),Z6080,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3317,(R Z6789 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),Z4935,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1577,(R Z5482 u109 109),Z1577,Z1577⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6304 u80 80) u85 85),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3570,(R Z6891 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u46 Z656 46),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1760 u106 106),(R Z5680 u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2767 u85 85),(R Z6466 u85 85),(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3829,(R Z7078 u80 80),Z3829,Z3829⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u46 Z1942 46),(R Z5824 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3030 57),Z6702,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4168 u20 20) u84 84),Z7270,(R (R Z4168 u20 20) u84 84),(R (R Z4168 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4255 u90 90),(R (R Z7449 u28 28) u80 80),(R u65 Z20 65)⟩,⟨Z1082,(R (R Z5198 u90 90) u106 106),Z1082,Z1082⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z5970 u80 80),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z3114,Z6731,Z3114,Z3114⟩⟩,⟨⟨Z265,(R Z4614 u107 107),(R Z7744 u28 28),Z265⟩,⟨Z1378,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6144,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3376,(R Z6818 u85 85),Z3376,Z3376⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5004 u109 109),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5542 u106 106) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R Z6356 u85 85),Z2643,Z2643⟩,⟨Z3633,(R Z6938 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5111 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,(R Z5728 u109 109),Z1821,Z1821⟩,⟨Z2839,Z6518,Z2839,Z2839⟩,⟨Z3883,(R Z7134 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4335 u107 107),(R Z7523 u28 28),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),(R Z5227 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2154 46),Z6004,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3203 126),Z6751,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z298,Z4660,Z298,Z298⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5413 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u109 109),Z6192,(R (R (R Z2448 u103 103) u107 107) u109 109),(R (R (R Z2448 u103 103) u107 107) u109 109)⟩,⟨Z3469,(R Z6840 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z551 12),Z5047,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1663 1),(R Z5600 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6398,Z2666,Z2666⟩,⟨Z3713,(R Z6994 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5132 u20 20) u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1854,(R Z5770 u106 106),Z1854,Z1854⟩,⟨(R u57 Z2941 57),Z6572,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4091 u109 109),(R Z7191 u80 80),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4452,Z7608,(R u65 Z69 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5272 u106 106),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨Z3257,Z6771,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1535 126),(R (R Z5464 u106 106) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2524 57),(R Z6248 u85 85),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3527,Z6866,Z3527,Z3527⟩⟩,⟨⟨Z625,(R (R (R Z5073 u20 20) u84 84) u90 90),Z625,Z625⟩,⟨Z1724,(R (R Z5663 u106 106) u107 107),Z1724,Z1724⟩,⟨(R (R Z2715 u84 84) u120 120),Z6440,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3783,(R Z7058 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z884,(R (R (R Z5152 u20 20) u84 84) u106 106),Z884,Z884⟩,⟨Z1893,(R (R Z5795 u107 107) u109 109),Z1893,Z1893⟩,⟨(R u121 Z2961 121),Z6644,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4139 u20 20) u84 84),(R Z7238 u28 28),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4551,(R Z7690 u28 28),(R Z189 u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5319 u90 90) u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6100,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3322,Z6795,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),(R Z4951 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1582,(R Z5487 u109 109),Z1582,Z1582⟩,⟨Z2592,(R (R Z6312 u28 28) u80 80),Z2592,Z2592⟩,⟨Z3579,Z6895,Z3579,Z3579⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z5091 u20 20) u84 84),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1764 u106 106),Z5693,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 Z2803 126),(R Z6478 u85 85),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3835,(R Z7083 u85 85),Z3835,Z3835⟩⟩,⟨⟨Z958,(R (R (R Z5171 u20 20) u84 84) u109 109),Z958,Z958⟩,⟨(R u104 Z1962 104),(R Z5833 u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3034 57),Z6712,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4176 u20 20) u84 84),(R (R Z7297 u28 28) u80 80),(R (R Z4176 u20 20) u84 84),(R (R Z4176 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4215 u106 106),(R Z7337 u85 85),(R u1 Z6 1)⟩,⟨(R Z969 u87 87),(R (R Z5177 u20 20) u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1990 7),Z5852,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3057 121),Z6717,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z194,(R Z4567 u106 106),Z7705,Z194⟩,⟨(R Z1363 u28 28),(R (R Z5342 u90 90) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2300 46),(R Z6112 u80 80),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3331,Z6802,Z3331,Z3331⟩⟩,⟨⟨Z440,Z4960,Z440,Z440⟩,⟨Z1591,Z5502,Z1591,Z1591⟩,⟨Z2610,(R Z6324 u80 80),Z2610,Z2610⟩,⟨Z3596,(R Z6902 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z695,(R (R Z5096 u20 20) u84 84),Z695,Z695⟩,⟨Z1788,Z5704,Z1788,Z1788⟩,⟨(R u126 Z2818 126),(R Z6488 u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,Z7103,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4276 u90 90) u106 106),(R Z7461 u80 80),(R u65 Z25 65)⟩,⟨Z1113,Z5208,Z1113,Z1113⟩,⟨(R u57 Z2089 57),Z5980,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3120,Z6737,Z3120,Z3120⟩⟩,⟨⟨Z271,(R Z4627 u109 109),(R Z7753 u28 28),Z271⟩,⟨Z1389,(R (R Z5380 u90 90) u106 106),Z1389,Z1389⟩,⟨Z2401,Z6164,Z2401,Z2401⟩,⟨Z3385,(R Z6823 u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z503 12),(R Z5016 u106 106),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1639,(R Z5560 u109 109),Z1639,Z1639⟩,⟨Z2652,Z6366,Z2652,Z2652⟩,⟨Z3647,Z6955,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1834,(R (R Z5755 u106 106) u107 107),Z1834,Z1834⟩,⟨(R (R Z2873 u87 87) u120 120),(R Z6536 u28 28),(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩,⟨(R (R Z4052 u20 20) u84 84),Z7150,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4379,Z7548,(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R Z5239 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z6018,Z2198,Z2198⟩,⟨Z3211,Z6756,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z318 71),Z4696,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5430,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,Z6204,Z2454,Z2454⟩,⟨Z3498,(R Z6846 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5061 u20 20) u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1692 65),(R Z5618 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2672 56),(R Z6410 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3735,Z7040,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,(R Z5777 u106 106),Z1860,Z1860⟩,⟨(R u121 Z2949 121),Z6594,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4116,(R Z7198 u80 80),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4476 u106 106),(R (R Z7644 u28 28) u85 85),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1235,(R Z5278 u107 107),Z1235,Z1235⟩,⟨Z2253,Z6058,Z2253,Z2253⟩,⟨(R u126 Z3291 126),(R Z6780 u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4916 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1547 u90 90),(R Z5469 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2544 121),Z6268,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3548,Z6884,Z3548,Z3548⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1737,(R Z5670 u106 106),Z1737,Z1737⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6450 u85 85),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3805,(R (R Z7070 u80 80) u85 85),Z3805,Z3805⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5806 u107 107),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6660,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z7251 u28 28),(R (R (R Z4152 u20 20) u84 84) u106 106),(R (R (R Z4152 u20 20) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4223 u109 109),(R Z7419 u80 80),(R u1 Z13 1)⟩,⟨Z1044,(R (R Z5182 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5954,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6721 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4584 u106 106),Z7729,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1369,(R (R Z5354 u90 90) u107 107),Z1369,Z1369⟩,⟨Z2310,Z6120,Z2310,Z2310⟩,⟨Z3351,Z6809,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z456 12),(R Z4971 u109 109),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1600 u87 87),(R Z5511 u106 106),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2619,(R Z6336 u80 80),Z2619,Z2619⟩,⟨Z3613,Z6913,Z3613,Z3613⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5102 u20 20) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5712 u106 106),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u56 Z2827 56),(R Z6496 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3864,Z7124,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4294 u90 90),(R Z7491 u28 28),(R u65 Z29 65)⟩,⟨Z1121,Z5215,Z1121,Z1121⟩,⟨Z2105,(R Z5990 u28 28),Z2105,Z2105⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6741,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z291,(R Z4643 u109 109),(R Z7765 u28 28),Z291⟩,⟨Z1393,(R (R Z5390 u90 90) u109 109),Z1393,Z1393⟩,⟨Z2412,(R Z6176 u80 80),Z2412,Z2412⟩,⟨Z3425,(R Z6829 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5021 u107 107) u109 109),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1653 u80 80),Z5568,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2658,Z6376,Z2658,Z2658⟩,⟨Z3661,(R Z6976 u85 85),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5122 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1846,(R (R Z5761 u106 106) u109 109),Z1846,Z1846⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z6554 u28 28),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨Z4064,Z7168,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4390 u109 109),(R Z7578 u28 28),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),(R Z5250 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,Z6026,Z2212,Z2212⟩,⟨(R (R Z3234 u61 61) u64 64),Z6761,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4719,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1485,Z5439,Z1485,Z1485⟩,⟨(R u104 Z2485 104),Z6220,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3505,Z6852,Z3505,Z3505⟩⟩,⟨⟨Z599,(R (R (R Z5065 u20 20) u84 84) u109 109),Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z5631 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2683 56),Z6420,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3756,Z7045,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5143 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1864,(R Z5784 u106 106),Z1864,Z1864⟩,⟨(R u121 Z2954 121),Z6614,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7204,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4515 u106 106),(R Z7659 u85 85),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5287 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u12 Z2257 12),Z6074,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3303 126),(R Z6785 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4927 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1560,(R Z5474 u107 107),Z1560,Z1560⟩,⟨Z2560,(R Z6294 u80 80),Z2560,Z2560⟩,⟨Z3566,Z6888,Z3566,Z3566⟩⟩,⟨⟨Z652,(R (R (R Z5083 u20 20) u84 84) u90 90),Z652,Z652⟩,⟨Z1754,(R Z5676 u107 107),Z1754,Z1754⟩,⟨Z2746,(R Z6460 u85 85),Z2746,Z2746⟩,⟨Z3826,(R Z7074 u80 80),Z3826,Z3826⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R Z5819 u109 109),Z1924,Z1924⟩,⟨(R u57 Z3021 57),Z6690,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R (R Z4158 u20 20) u84 84) u109 109),(R Z7256 u28 28),(R (R (R Z4158 u20 20) u84 84) u109 109),(R (R (R Z4158 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4239,(R (R Z7444 u28 28) u80 80),(R u1 Z17 1)⟩,⟨Z1076,(R (R Z5188 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u104 Z2071 104),Z5962,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3105,Z6727,Z3105,Z3105⟩⟩,⟨⟨Z247,(R Z4600 u107 107),(R Z7737 u28 28),Z247⟩,⟨Z1375,(R Z5371 u90 90),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6132 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3372,Z6814,Z3372,Z3372⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4987,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1605 u87 87),Z5520,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2634,Z6350,Z2634,Z2634⟩,⟨Z3617,Z6925,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5717 u107 107) u109 109),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u56 Z2833 56),Z6508,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3880,(R Z7130 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4322,(R Z7512 u28 28),(R u65 Z33 65)⟩,⟨(R Z1126 u85 85),Z5221,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u46 Z2147 46),Z5998,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3199 126),Z6748,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z295,(R Z4648 u109 109),Z295,Z295⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5395 u90 90) u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2426,Z6184,Z2426,Z2426⟩,⟨Z3443,Z6835,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z547 12),(R Z5034 u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1657 u80 80),Z5582,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2663,Z6390,Z2663,Z2663⟩,⟨Z3670,Z6988,Z3670,Z3670⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5127 u20 20) u84 84),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u104 Z1850 104),(R (R Z5766 u106 106) u109 109),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z6564 u28 28),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,⟨(R Z4082 u106 106),Z7179,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4407,(R Z7591 u28 28),(R u65 Z66 65)⟩,⟨(R u56 Z1202 56),(R (R Z5269 u106 106) u109 109),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2244,Z6036,Z2244,Z2244⟩,⟨Z3246,(R Z6767 u85 85),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4907 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1498 u85 85),(R Z5454 u106 106),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2509 57),Z6232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z6861,Z3521,Z3521⟩⟩,⟨⟨Z620,(R (R Z5069 u20 20) u84 84),Z620,Z620⟩,⟨Z1706,(R Z5653 u106 106),Z1706,Z1706⟩,⟨Z2706,Z6428,Z2706,Z2706⟩,⟨Z3776,Z7051,Z3776,Z3776⟩⟩,⟨⟨Z869,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z869,Z869⟩,⟨Z1879,(R (R Z5791 u107 107) u109 109),Z1879,Z1879⟩,⟨(R u121 Z2958 121),Z6628,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4132 u20 20) u84 84),Z7223,(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4531,(R Z7672 u85 85),(R u12 Z152 12)⟩,⟨(R u121 Z1280 121),Z5297,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2285,Z6092,Z2285,Z2285⟩,⟨Z3318,(R Z6791 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),(R Z4938 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1578,(R Z5483 u109 109),Z1578,Z1578⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6306 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3572,Z6892,Z3572,Z3572⟩⟩,⟨⟨Z657,(R (R Z5088 u20 20) u84 84),Z657,Z657⟩,⟨Z1761,(R Z5683 u109 109),Z1761,Z1761⟩,⟨(R Z2769 u85 85),(R Z6468 u85 85),(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3830,(R Z7079 u80 80),Z3830,Z3830⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5167 u20 20) u84 84) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1951 104),(R Z5827 u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3031 57),Z6704,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4171 u20 20) u84 84),Z7274,(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4259 u90 90),(R (R Z7450 u28 28) u80 80),(R u65 Z21 65)⟩,⟨Z1088,(R (R Z5200 u90 90) u109 109),Z1088,Z1088⟩,⟨(R (R u104 (R Z2079 u103 103) 104) u120 120),(R Z5972 u80 80),(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R u104 (R Z2079 u103 103) 104) u120 120)⟩,⟨Z3115,Z6732,Z3115,Z3115⟩⟩,⟨⟨Z267,(R Z4616 u107 107),(R Z7746 u28 28),Z267⟩,⟨Z1379,(R (R Z5375 u90 90) u106 106),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6148,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3378,(R (R Z6819 u28 28) u85 85),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z5006,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5543 u106 106) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z6358,Z2645,Z2645⟩,⟨Z3641,(R Z6939 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5113 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R Z5730 u109 109),Z1822,Z1822⟩,⟨Z2840,Z6524,Z2840,Z2840⟩,⟨Z3884,(R Z7135 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4339 u109 109),(R Z7524 u28 28),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),Z5229,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2160 u58 58),Z6006,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3204 126),(R Z6752 u85 85),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4671,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1447,(R Z5421 u106 106),Z1447,Z1447⟩,⟨(R (R (R Z2449 u103 103) u107 107) u109 109),(R Z6194 u28 28),(R (R (R Z2449 u103 103) u107 107) u109 109),(R (R (R Z2449 u103 103) u107 107) u109 109)⟩,⟨Z3470,(R Z6841 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1666 1),(R (R Z5608 u106 106) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2667 56),Z6400,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3715,(R Z6999 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z782,(R (R Z5133 u20 20) u84 84),Z782,Z782⟩,⟨(R u104 Z1855 104),(R Z5772 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z2945 57),Z6574,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4092 u109 109),(R (R Z7192 u28 28) u80 80),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4464,Z7628,(R u65 Z70 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5273 u106 106),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u12 Z2249 12),Z6048,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3258,Z6772,Z3258,Z3258⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1536 126),(R (R Z5465 u106 106) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2535 121),Z6252,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z6868,Z3528,Z3528⟩⟩,⟨⟨Z626,(R (R (R Z5074 u20 20) u84 84) u90 90),Z626,Z626⟩,⟨Z1726,(R (R Z5664 u106 106) u109 109),Z1726,Z1726⟩,⟨(R (R Z2717 u84 84) u120 120),Z6442,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3784,Z7060,Z3784,Z3784⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5153 u20 20) u84 84) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1894,(R Z5796 u107 107),Z1894,Z1894⟩,⟨(R u121 Z2962 121),Z6646,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4140 u20 20) u84 84),Z7244,(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4554 u106 106) u107 107),(R Z7693 u28 28),(R Z190 u84 84)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5326 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6102,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3323,(R Z6796 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),Z4952,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1583,Z5493,Z1583,Z1583⟩,⟨Z2598,(R Z6316 u80 80),Z2598,Z2598⟩,⟨Z3589,Z6897,Z3589,Z3589⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1765,Z5696,Z1765,Z1765⟩,⟨(R u126 Z2806 126),(R Z6480 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3837,Z7084,Z3837,Z3837⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5172 u20 20) u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u104 Z1963 104),(R Z5834 u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3045 121),Z6713,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4184 u20 20) u84 84),(R Z7298 u80 80),(R (R Z4184 u20 20) u84 84),(R (R Z4184 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4216 u106 106),(R Z7407 u80 80),(R u1 Z7 1)⟩,⟨Z1032,(R (R Z5178 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z6718,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4570 u106 106),Z7708,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5344 u90 90) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2302 46),Z6114,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3333,Z6804,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z443 12),Z4965,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1592,Z5504,Z1592,Z1592⟩,⟨Z2611,(R Z6326 u80 80),Z2611,Z2611⟩,⟨Z3608,Z6903,Z3608,Z3608⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5097 u20 20) u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1789,(R (R Z5709 u106 106) u109 109),Z1789,Z1789⟩,⟨(R Z2821 u120 120),(R Z6490 u85 85),(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z3860,(R Z7107 u85 85),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4278 u90 90) u107 107),(R Z7466 u80 80),(R u65 Z26 65)⟩,⟨Z1114,Z5209,Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z5984 u85 85),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3121,(R Z6738 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z287,(R Z4632 u109 109),(R Z7757 u28 28),Z287⟩,⟨Z1390,(R (R Z5381 u90 90) u106 106),Z1390,Z1390⟩,⟨Z2402,Z6168,Z2402,Z2402⟩,⟨Z3386,(R Z6825 u85 85),Z3386,Z3386⟩⟩,⟨⟨Z519,(R Z5017 u106 106),Z519,Z519⟩,⟨Z1641,(R Z5561 u109 109),Z1641,Z1641⟩,⟨Z2655,Z6368,Z2655,Z2655⟩,⟨Z3649,Z6957,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1838,(R (R Z5757 u106 106) u107 107),Z1838,Z1838⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),(R Z6538 u28 28),(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩,⟨Z4055,Z7154,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4380,(R (R Z7568 u28 28) u85 85),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),Z5246,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z6020,Z2200,Z2200⟩,⟨Z3231,Z6757,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z319 71),Z4704,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5433 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),Z6208,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3500,(R Z6847 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5062 u20 20) u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1694 65),(R Z5625 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2677 56),(R Z6412 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3752,(R Z7041 u85 85),Z3752,Z3752⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1861 104),(R Z5778 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u121 Z2950 121),Z6596,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4119,(R Z7199 u80 80),Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4478 u107 107),(R (R Z7645 u28 28) u85 85),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5283 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6060,Z2254,Z2254⟩,⟨(R u126 Z3293 126),(R Z6782 u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4917 u20 20) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1553,(R Z5471 u106 106),Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z6272,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z6885,Z3550,Z3550⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1741,(R Z5671 u106 106),Z1741,Z1741⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6452 u85 85),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3806,(R Z7071 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z5810 u107 107),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7253 u28 28),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4231,(R (R Z7428 u80 80) u85 85),(R u1 Z14 1)⟩,⟨Z1046,(R (R Z5183 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5956,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6722,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4587 u106 106),Z7732,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1370,(R (R Z5355 u90 90) u109 109),Z1370,Z1370⟩,⟨(R Z2321 u61 61),(R Z6124 u85 85),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z6810,Z3352,Z3352⟩⟩,⟨⟨Z459,Z4975,Z459,Z459⟩,⟨(R Z1601 u87 87),(R Z5512 u107 107),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2620,(R Z6340 u80 80),Z2620,Z2620⟩,⟨Z3614,(R Z6920 u85 85),Z3614,Z3614⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5103 u20 20) u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1814 u103 103),(R Z5713 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2828 56),Z6500,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3866,Z7126,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4308 u90 90),(R (R Z7502 u28 28) u85 85),(R u65 Z30 65)⟩,⟨(R Z1123 u85 85),Z5216,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z5992 u28 28),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6744,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z292,(R Z4644 u109 109),(R Z7768 u28 28),Z292⟩,⟨Z1427,(R (R Z5391 u90 90) u109 109),Z1427,Z1427⟩,⟨Z2413,Z6178,Z2413,Z2413⟩,⟨Z3427,Z6830,Z3427,Z3427⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5022 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1654,Z5573,Z1654,Z1654⟩,⟨Z2660,Z6378,Z2660,Z2660⟩,⟨Z3663,(R Z6978 u85 85),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5123 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1847,(R (R Z5762 u106 106) u109 109),Z1847,Z1847⟩,⟨(R u56 Z2885 56),(R Z6558 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z4067,Z7170,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4391 u109 109),(R Z7588 u28 28),(R u65 Z63 65)⟩,⟨Z1182,(R Z5258 u106 106),Z1182,Z1182⟩,⟨Z2213,Z6028,Z2213,Z2213⟩,⟨(R (R Z3235 u61 61) u64 64),Z6762,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z4904 u20 20) u84 84),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R Z1495 u85 85),Z5442,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u104 Z2497 104),Z6224,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3506,Z6855,Z3506,Z3506⟩⟩,⟨⟨Z602,(R (R Z5066 u20 20) u84 84),Z602,Z602⟩,⟨(R u65 Z1701 65),Z5637,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,Z6422,Z2694,Z2694⟩,⟨Z3757,Z7046,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5144 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1868,(R Z5785 u106 106),Z1868,Z1868⟩,⟨(R u121 Z2955 121),Z6620,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),Z7211,(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4516 u106 106),(R Z7660 u85 85),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5288 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2258 12),Z6076,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3306 126),(R Z6786 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4929 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1566,(R Z5475 u107 107),Z1566,Z1566⟩,⟨Z2576,(R Z6296 u80 80),Z2576,Z2576⟩,⟨Z3568,(R Z6889 u85 85),Z3568,Z3568⟩⟩,⟨⟨Z653,(R (R (R Z5084 u20 20) u84 84) u90 90),Z653,Z653⟩,⟨Z1757,(R Z5678 u107 107),Z1757,Z1757⟩,⟨Z2757,(R Z6462 u85 85),Z2757,Z2757⟩,⟨Z3827,(R Z7075 u80 80),Z3827,Z3827⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u46 Z1929 46),(R Z5821 u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3022 57),Z6694,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4160 u20 20) u84 84) u109 109),Z7261,(R (R (R Z4160 u20 20) u84 84) u109 109),(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,(R (R Z7445 u28 28) u80 80),(R u1 Z18 1)⟩,⟨Z1077,(R (R Z5189 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u104 Z2074 104),Z5964,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3106,Z6729,Z3106,Z3106⟩⟩,⟨⟨Z262,(R Z4604 u107 107),(R Z7738 u28 28),Z262⟩,⟨Z1376,(R Z5372 u90 90),Z1376,Z1376⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6136,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3373,Z6815,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4990,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1606,(R Z5532 u106 106),Z1606,Z1606⟩,⟨Z2640,Z6352,Z2640,Z2640⟩,⟨Z3619,(R (R Z6934 u80 80) u85 85),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5109 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,(R Z5725 u109 109),Z1818,Z1818⟩,⟨(R u56 Z2834 56),Z6510,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3881,(R Z7131 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4331 u106 106),Z7518,(R u65 Z34 65)⟩,⟨(R Z1127 u85 85),Z5222,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u46 Z2149 46),Z6000,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3200 126),(R Z6749 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z296,Z4651,Z296,Z296⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5396 u90 90) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2427,(R Z6188 u85 85),Z2427,Z2427⟩,⟨Z3446,Z6837,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z548 12),(R Z5035 u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1658 u80 80),Z5583,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2664,Z6392,Z2664,Z2664⟩,⟨Z3703,Z6990,Z3703,Z3703⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u104 Z1851 104),(R (R Z5767 u106 106) u109 109),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R Z6568 u28 28),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩,⟨(R Z4083 u106 106),(R Z7188 u80 80),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4416,(R Z7593 u28 28),(R u65 Z67 65)⟩,⟨(R Z1203 u20 20),(R Z5270 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2245,Z6040,Z2245,Z2245⟩,⟨Z3254,(R Z6769 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4908 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1499 u85 85),(R Z5456 u109 109),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2512 57),(R Z6236 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z6863,Z3522,Z3522⟩⟩,⟨⟨Z621,(R (R Z5071 u20 20) u84 84),Z621,Z621⟩,⟨Z1712,(R Z5655 u109 109),Z1712,Z1712⟩,⟨(R Z2713 u120 120),Z6434,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3778,(R Z7053 u80 80),Z3778,Z3778⟩⟩,⟨⟨Z873,(R (R (R Z5150 u20 20) u84 84) u106 106),Z873,Z873⟩,⟨Z1885,(R (R Z5792 u107 107) u109 109),Z1885,Z1885⟩,⟨(R u121 Z2959 121),Z6632,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4135 u20 20) u84 84),(R Z7227 u85 85),(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4536,(R Z7674 u85 85),(R Z164 u20 20)⟩,⟨(R Z1282 u90 90),Z5308,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6094,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3319,Z6793,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),(R Z4946 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1579,(R Z5484 u109 109),Z1579,Z1579⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6308 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3574,Z6893,Z3574,Z3574⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z5089 u20 20) u84 84),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1762 u106 106),(R Z5686 u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2770 u85 85),(R Z6470 u85 85),(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3832,(R Z7080 u80 80),Z3832,Z3832⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5168 u20 20) u84 84) u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1954 104),(R Z5828 u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3032 57),Z6708,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4172 u20 20) u84 84),Z7288,(R (R Z4172 u20 20) u84 84),(R (R Z4172 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4266 u90 90),(R (R Z7451 u28 28) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5201 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z5974,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨Z3117,(R Z6733 u80 80),Z3117,Z3117⟩⟩,⟨⟨Z268,(R Z4618 u107 107),(R Z7747 u28 28),Z268⟩,⟨Z1384,(R (R Z5376 u90 90) u106 106),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6154,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3380,(R Z6820 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z493,(R (R Z5013 u106 106) u109 109),Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5545 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6360,Z2646,Z2646⟩,⟨Z3642,(R Z6940 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5114 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R Z5731 u109 109),Z1827,Z1827⟩,⟨Z2851,Z6526,Z2851,Z2851⟩,⟨Z3885,(R Z7136 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4347,(R Z7529 u28 28),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),Z5231,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z6008,Z2194,Z2194⟩,⟨(R u126 Z3206 126),Z6753,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4676,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1458,(R Z5423 u109 109),Z1458,Z1458⟩,⟨(R (R Z2451 u103 103) u109 109),(R Z6196 u28 28),(R (R Z2451 u103 103) u109 109),(R (R Z2451 u103 103) u109 109)⟩,⟨Z3472,(R Z6842 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5058 u20 20) u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1668 1),(R (R Z5609 u106 106) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2668,(R Z6404 u85 85),Z2668,Z2668⟩,⟨Z3716,Z7037,Z3716,Z3716⟩⟩,⟨⟨Z811,(R (R Z5134 u20 20) u84 84),Z811,Z811⟩,⟨(R u104 Z1856 104),(R Z5773 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u57 Z2946 57),Z6576,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4099,(R Z7193 u80 80),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4471,(R (R Z7633 u28 28) u85 85),(R u65 Z71 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5275 u106 106),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2250,Z6052,Z2250,Z2250⟩,⟨Z3259,Z6773,Z3259,Z3259⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1541 126),(R Z5466 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2538 121),(R Z6256 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3530,Z6871,Z3530,Z3530⟩⟩,⟨⟨Z628,(R (R (R Z5075 u20 20) u84 84) u90 90),Z628,Z628⟩,⟨Z1729,(R Z5665 u106 106),Z1729,Z1729⟩,⟨(R (R Z2718 u84 84) u120 120),Z6444,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3789,Z7061,Z3789,Z3789⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1895,(R Z5800 u107 107),Z1895,Z1895⟩,⟨(R u121 Z2963 121),Z6650,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4146 u20 20) u84 84),(R Z7248 u28 28),(R (R Z4146 u20 20) u84 84),(R (R Z4146 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4556 u106 106) u107 107),(R Z7695 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5330 u90 90) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6104,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3324,Z6797,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z428 65),Z4955,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1585,Z5494,Z1585,Z1585⟩,⟨Z2602,(R Z6318 u80 80),Z2602,Z2602⟩,⟨Z3591,Z6898,Z3591,Z3591⟩⟩,⟨⟨Z683,(R (R (R Z5093 u20 20) u84 84) u107 107),Z683,Z683⟩,⟨Z1771,Z5698,Z1771,Z1771⟩,⟨(R u126 Z2807 126),(R Z6482 u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3839,(R Z7085 u28 28),Z3839,Z3839⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5173 u20 20) u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u104 Z1966 104),(R Z5837 u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3046 121),Z6714,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4187 u20 20) u84 84),(R Z7299 u80 80),(R (R Z4187 u20 20) u84 84),(R (R Z4187 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4218 u107 107),(R Z7409 u80 80),(R u1 Z10 1)⟩,⟨Z1038,(R (R Z5179 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z5868,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3069 u107 107),(R Z6719 u85 85),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4575 u106 106),Z7714,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5345 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2304 46),Z6116,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3335,(R Z6806 u85 85),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z452 12),Z4968,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1595,Z5505,Z1595,Z1595⟩,⟨Z2612,(R Z6328 u80 80),Z2612,Z2612⟩,⟨Z3609,(R Z6905 u85 85),Z3609,Z3609⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5098 u20 20) u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1791,(R Z5710 u106 106),Z1791,Z1791⟩,⟨Z2825,(R Z6492 u85 85),Z2825,Z2825⟩,⟨Z3861,(R Z7112 u85 85),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4283 u90 90) u109 109),(R Z7470 u80 80),(R u65 Z27 65)⟩,⟨Z1118,(R Z5212 u106 106),Z1118,Z1118⟩,⟨(R u57 Z2097 57),Z5986,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3123,Z6739,Z3123,Z3123⟩⟩,⟨⟨Z288,(R Z4635 u109 109),(R Z7763 u28 28),Z288⟩,⟨Z1391,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1391,Z1391⟩,⟨Z2404,Z6172,Z2404,Z2404⟩,⟨Z3388,(R Z6826 u85 85),Z3388,Z3388⟩⟩,⟨⟨Z531,(R Z5019 u106 106),Z531,Z531⟩,⟨Z1643,(R Z5562 u109 109),Z1643,Z1643⟩,⟨Z2656,Z6370,Z2656,Z2656⟩,⟨Z3651,(R Z6961 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5120 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1844 u40 40),(R (R Z5759 u106 106) u107 107),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u120 120),(R Z6544 u28 28),(R (R (R Z2875 u87 87) u103 103) u120 120),(R (R (R Z2875 u87 87) u103 103) u120 120)⟩,⟨(R Z4058 u90 90),Z7155,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4383 u106 106),(R Z7571 u85 85),(R u1 Z43 1)⟩,⟨(R u7 Z1146 7),(R Z5248 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z6022,Z2207,Z2207⟩,⟨(R (R Z3232 u61 61) u64 64),Z6758,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4708,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1473 u61 61),(R Z5435 u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2461,Z6212,Z2461,Z2461⟩,⟨Z3501,Z6849,Z3501,Z3501⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1695 65),(R Z5626 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2678 56),Z6416,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3753,Z7042,Z3753,Z3753⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5141 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1862 104),(R Z5779 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2951 121),Z6600,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4121 u20 20) u84 84),(R Z7200 u80 80),(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4480 u107 107),(R (R Z7648 u28 28) u85 85),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5285 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2255 12),Z6068,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3294 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4920 u20 20) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1554,(R Z5472 u106 106),Z1554,Z1554⟩,⟨(R u121 Z2550 121),Z6284,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,(R Z6886 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1744,(R (R Z5672 u107 107) u109 109),Z1744,Z1744⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6454 u28 28) u85 85),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3821,(R (R Z7072 u28 28) u80 80),Z3821,Z3821⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u109 109),(R Z5816 u107 107),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z3019 57),Z6666,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7254 u28 28),(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4232,(R (R Z7434 u28 28) u80 80),(R u1 Z15 1)⟩,⟨Z1047,(R (R Z5185 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u104 Z2067 104),Z5958,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6724,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4590 u107 107) u109 109),(R Z7733 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,(R (R Z5363 u90 90) u106 106),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6126,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3353,Z6811,Z3353,Z3353⟩⟩,⟨⟨Z460,(R Z4981 u106 106),Z460,Z460⟩,⟨(R Z1603 u87 87),(R Z5513 u109 109),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2623,(R Z6342 u80 80),Z2623,Z2623⟩,⟨Z3615,(R Z6922 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z705,(R (R Z5104 u20 20) u84 84),Z705,Z705⟩,⟨(R Z1815 u107 107),(R Z5715 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2829 56),Z6502,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3868,(R Z7128 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4311 u90 90),(R Z7508 u85 85),(R u65 Z31 65)⟩,⟨(R Z1124 u85 85),Z5218,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u46 Z2141 46),Z5994,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3195 126),Z6745,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z293,(R Z4646 u109 109),Z7828,Z293⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5392 u90 90) u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2418,Z6180,Z2418,Z2418⟩,⟨Z3428,Z6831,Z3428,Z3428⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5029 u109 109),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1655 u80 80),Z5577,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2661,Z6380,Z2661,Z2661⟩,⟨Z3665,(R Z6980 u85 85),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5125 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1848,(R (R Z5763 u106 106) u109 109),Z1848,Z1848⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R Z6560 u28 28),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩,⟨Z4076,(R Z7173 u80 80),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4392 u109 109),(R Z7589 u28 28),(R u65 Z64 65)⟩,⟨(R u56 Z1197 56),(R Z5260 u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨Z3244,(R Z6764 u80 80),Z3244,Z3244⟩⟩,⟨⟨Z334,(R (R (R Z4905 u20 20) u84 84) u90 90),Z334,Z334⟩,⟨Z1496,(R Z5444 u106 106),Z1496,Z1496⟩,⟨(R (R Z2503 u80 80) u110 110),Z6226,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3517,Z6857,Z3517,Z3517⟩⟩,⟨⟨Z605,(R (R Z5067 u20 20) u84 84),Z605,Z605⟩,⟨(R u65 Z1703 65),Z5648,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,Z6424,Z2695,Z2695⟩,⟨Z3763,Z7049,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5146 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R (R Z5789 u107 107) u109 109),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z6622,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),Z7213,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4518 u107 107),(R Z7663 u85 85),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5290 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2261 12),Z6078,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3315 u120 120),(R Z6787 u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4933,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1574,(R Z5481 u109 109),Z1574,Z1574⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6300 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3569,Z6890,Z3569,Z3569⟩⟩,⟨⟨Z654,(R (R (R Z5086 u20 20) u84 84) u90 90),Z654,Z654⟩,⟨(R Z1759 u106 106),(R Z5679 u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2766,(R Z6464 u85 85),Z2766,Z2766⟩,⟨Z3828,(R Z7076 u80 80),Z3828,Z3828⟩⟩,⟨⟨Z917,(R (R (R Z5165 u20 20) u84 84) u109 109),Z917,Z917⟩,⟨Z1931,(R Z5822 u109 109),Z1931,Z1931⟩,⟨(R u57 Z3029 57),Z6698,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4162 u20 20) u84 84),Z7268,(R (R Z4162 u20 20) u84 84),(R (R Z4162 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4251,(R (R Z7446 u28 28) u80 80),(R u65 Z19 65)⟩,⟨Z1079,(R (R Z5192 u20 20) u84 84),Z1079,Z1079⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),Z5968,(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨Z3107,Z6730,Z3107,Z3107⟩⟩,⟨⟨Z263,(R Z4607 u107 107),(R Z7741 u28 28),Z263⟩,⟨Z1377,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1377,Z1377⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6138,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3375,Z6817,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4997,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1614,Z5538,Z1614,Z1614⟩,⟨Z2642,(R Z6354 u85 85),Z2642,Z2642⟩,⟨Z3620,(R (R Z6936 u28 28) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5110 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R Z5726 u109 109),Z1820,Z1820⟩,⟨Z2836,Z6512,Z2836,Z2836⟩,⟨Z3882,(R Z7133 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z35,(R Z4332 u106 106),Z7520,Z35⟩,⟨Z1128,(R Z5225 u106 106),Z1128,Z1128⟩,⟨Z2151,Z6002,Z2151,Z2151⟩,⟨(R u126 Z3201 126),Z6750,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z297,Z4659,Z297,Z297⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5402 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2437,Z6190,Z2437,Z2437⟩,⟨Z3447,(R Z6839 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z550 12),Z5042,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1659,(R Z5598 u106 106),Z1659,Z1659⟩,⟨Z2665,Z6394,Z2665,Z2665⟩,⟨Z3712,(R Z6993 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1852,(R Z5768 u106 106),Z1852,Z1852⟩,⟨(R u57 Z2939 57),Z6570,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4084 u106 106),(R Z7189 u80 80),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4434 u107 107),(R Z7594 u28 28),(R u65 Z68 65)⟩,⟨Z1222,(R Z5271 u106 106),Z1222,Z1222⟩,⟨(R u12 Z2246 12),(R Z6044 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3255,Z6770,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4910 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1530 126),Z5463,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2518 57),Z6244,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z6865,Z3524,Z3524⟩⟩,⟨⟨Z623,(R (R Z5072 u20 20) u84 84),Z623,Z623⟩,⟨Z1723,Z5656,Z1723,Z1723⟩,⟨(R (R Z2714 u84 84) u120 120),Z6438,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,(R Z7056 u85 85),Z3780,Z3780⟩⟩,⟨⟨Z882,(R (R (R Z5151 u20 20) u84 84) u106 106),Z882,Z882⟩,⟨Z1888,(R (R Z5794 u107 107) u109 109),Z1888,Z1888⟩,⟨(R u121 Z2960 121),Z6638,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4136 u20 20) u84 84),(R Z7234 u85 85),(R (R Z4136 u20 20) u84 84),(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4539,(R Z7689 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5317 u90 90) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6098,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3320,(R Z6794 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z422 65),(R Z4950 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1580,(R Z5486 u109 109),Z1580,Z1580⟩,⟨Z2589,(R (R Z6310 u28 28) u80 80),Z2589,Z2589⟩,⟨Z3575,Z6894,Z3575,Z3575⟩⟩,⟨⟨Z663,(R (R Z5090 u20 20) u84 84),Z663,Z663⟩,⟨(R Z1763 u106 106),Z5691,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2771 u85 85),(R Z6472 u85 85),(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3833,(R Z7081 u80 80),Z3833,Z3833⟩⟩,⟨⟨Z943,(R (R (R Z5170 u20 20) u84 84) u109 109),Z943,Z943⟩,⟨Z1957,(R Z5831 u109 109),Z1957,Z1957⟩,⟨(R u57 Z3033 57),Z6710,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4175 u20 20) u84 84),(R (R Z7295 u80 80) u85 85),(R (R Z4175 u20 20) u84 84),(R (R Z4175 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4274 u90 90) u106 106),(R (R Z7452 u28 28) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5206 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),Z5976,(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,⟨Z3118,Z6735,Z3118,Z3118⟩⟩,⟨⟨Z269,(R Z4622 u109 109),(R Z7750 u28 28),Z269⟩,⟨Z1386,(R (R Z5377 u90 90) u106 106),Z1386,Z1386⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6160,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3382,(R Z6821 u85 85),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z496 12),(R Z5014 u106 106),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1633,(R Z5547 u106 106),Z1633,Z1633⟩,⟨Z2649,(R Z6362 u28 28),Z2649,Z2649⟩,⟨Z3644,(R Z6942 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5116 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1828,(R (R (R Z5753 u106 106) u107 107) u109 109),Z1828,Z1828⟩,⟨Z2862,Z6528,Z2862,Z2862⟩,⟨Z3886,Z7145,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4352,Z7539,(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),Z5234,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z6014,Z2196,Z2196⟩,⟨(R u126 Z3208 126),(R Z6754 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4679,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1461,Z5426,Z1461,Z1461⟩,⟨(R (R Z2452 u103 103) u107 107),Z6200,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3489,(R Z6844 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5059 u20 20) u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1672 1),(R Z5613 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,Z6406,Z2669,Z2669⟩,⟨Z3718,(R Z7038 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5136 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1857 104),(R Z5774 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2947 57),Z6580,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4104,(R Z7194 u80 80),Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z88,(R Z4474 u106 106),(R Z7639 u85 85),Z88⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5276 u106 106),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u12 Z2251 12),(R Z6054 u85 85),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3260,Z6778,Z3260,Z3260⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4914 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1542 126),(R Z5467 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2541 121),Z6260,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z6879,Z3545,Z3545⟩⟩,⟨⟨Z631,(R (R (R Z5077 u20 20) u84 84) u90 90),Z631,Z631⟩,⟨Z1734,(R Z5667 u106 106),Z1734,Z1734⟩,⟨Z2719,Z6446,Z2719,Z2719⟩,⟨Z3801,Z7067,Z3801,Z3801⟩⟩,⟨⟨Z897,(R (R (R Z5156 u20 20) u84 84) u106 106),Z897,Z897⟩,⟨Z1897,(R Z5801 u107 107),Z1897,Z1897⟩,⟨(R u121 Z2964 121),Z6652,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7249 u28 28),(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4559 u106 106) u109 109),(R Z7696 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1341,(R Z5333 u90 90),Z1341,Z1341⟩,⟨(R u46 Z2297 46),Z6108,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3325,Z6798,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),(R Z4956 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1586,Z5498,Z1586,Z1586⟩,⟨Z2607,(R Z6320 u80 80),Z2607,Z2607⟩,⟨Z3593,Z6899,Z3593,Z3593⟩⟩,⟨⟨Z684,(R (R (R Z5094 u20 20) u84 84) u109 109),Z684,Z684⟩,⟨Z1773,Z5700,Z1773,Z1773⟩,⟨(R u126 Z2815 126),(R Z6484 u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,Z7093,Z3854,Z3854⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5174 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,Z5841,Z1969,Z1969⟩,⟨(R u121 Z3048 121),Z6715,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4188 u20 20) u84 84),(R Z7300 u80 80),(R (R Z4188 u20 20) u84 84),(R (R Z4188 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29729 ok29729)
