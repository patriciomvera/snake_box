import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35853 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 8560054952304818077732) (lf 90117)) (node (lf 90068884532267570048622602) (lf 109957874253864) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979639883) (lf 9150620994035402981440) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307900137643) (lf 134701986136112) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 352267) (lf 94567328546860) (lf 127555697705030) (lf 352267)) (node (lf 1450033) (lf 8265006130714777223212) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1035951066443448416) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 1130534362850115672) (lf 2056439) (lf 2056439))) (node (node (lf 1269907) (lf 1117009265149542484) (lf 1269907) (lf 1269907)) (node (lf 11585104749883086422042) (lf 981894675969933364) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12691900407449987481672) (lf 909804098797781004) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 17249018049) (lf 101164197134344) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 9150566931048665137180) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 128655075131446) (lf 1613893) (lf 1613893)) (node (lf 59930430971973) (lf 16443621486) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178801) (lf 999881586957139990) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3482023) (lf 8781695104366632828964) (lf 1204359)) (node (lf 8633913991695749628042) (lf 1008926169741606952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456770) (lf 9150593976835685220424) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 892973) (lf 114361558327376) (lf 892973) (lf 892973))) (node (node (lf 95118293049477) (lf 11543085067) (lf 8560226106682844512324) (lf 95118293049477)) (node (lf 3691421747) (lf 8265096202707324796972) (lf 3691421747) (lf 3691421747)) (node (lf 941365585509941392) (lf 137999850315814) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007253) (lf 5682272789415183171592) (lf 2007253) (lf 2007253))) (node (node (lf 3691241495) (lf 128649974808587) (lf 3691241495) (lf 3691241495)) (node (lf 12684992669) (lf 1008926169741606964) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844703002698) (lf 1130500273559961622) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3383707) (lf 1044909887320539144) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 981879282806915112) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 109963645616186) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777123) (lf 1130514568150859812) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277119) (lf 114360215797796) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 8560262118987189125158) (lf 4630814725)) (node (lf 130304007577765) (lf 1117021358502264872) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531337228) (lf 9150593979034708475980) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1076488969238724782) (lf 138001863196740) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187975) (lf 100064618643510) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 11543543852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 101164197568520) (lf 1744981) (lf 1744981)) (node (lf 141303956300009) (lf 127552476479496) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85232590957989897410068490) (lf 16644137080) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299327646) (lf 8486340043499488362550) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025195727) (lf 137999044624410) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 107761535320076) (lf 3326223) (lf 3326223))) (node (node (lf 11544076420) (lf 136347495333928) (lf 11544076420) (lf 11544076420)) (node (lf 57729796874311) (lf 9150593969139103825978) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274569) (lf 134701315047462) (lf 7047274569) (lf 7047274569)) (node (lf 3490121) (lf 13557497930) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 1116978478823964700) (lf 8781623053369664536624) (lf 1122439)) (node (lf 4228243499) (lf 6863008545114027376684) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 126458065109076) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 138004279394374) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 109957874253835) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 981886979388424244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060287918230) (lf 1130534357481406472) (lf 122060287918230) (lf 122060287918230)) (node (lf 2056427) (lf 7969741112153366380552) (lf 2056427) (lf 2056427))) (node (node (lf 156132597514252) (lf 8043618171436002656284) (lf 156132597514252) (lf 156132597514252)) (node (lf 9445602264933595545776) (lf 8634031089679745056822) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345441489) (lf 2056376) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 972878683977744396) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663461) (lf 102261292744744) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035269) (lf 112163071557696) (lf 128107132035269) (lf 128107132035269)) (node (lf 16644907238) (lf 138000118366250) (lf 16644907238) (lf 16644907238)) (node (lf 3539285) (lf 118761215164496) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548871) (lf 3539301) (lf 7453277329477995986980) (lf 548871)) (node (lf 129204361732267) (lf 954875276826345512) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385855918090) (lf 7822338331533634011208) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224444023324234498250) (lf 1103496269726875696) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1400971) (lf 900814492534374444) (lf 972891881070067792) (lf 1400971)) (node (lf 3288702993) (lf 7527172396562072010796) (lf 3288702993) (lf 3288702993)) (node (lf 6510223437) (lf 128657893703776) (lf 6510223437) (lf 6510223437)) (node (lf 2056419) (lf 1130534363923857512) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 119853479051275) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 1117002666804314164) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 1130517865075179532) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 999900281473581064) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 123155772080156) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 7822284280641524072506) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 1103475378200330276) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 7674611231267590848538) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3391859) (lf 8560081975002093977638) (lf 1335435)) (node (lf 24741897609229) (lf 1117012562409111592) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058123378647646346) (lf 9150620998433449492552) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726093) (lf 134705745166440) (lf 15906726093) (lf 15906726093))) (node (node (lf 6346382602072256233604) (lf 109955995041803) (lf 972891874627551302) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 116559775957036) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1130485978969063432) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 8191029983444245594120) (lf 7986798647) (lf 7986798647))) (node (node (lf 819742003734659206) (lf 819211) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893935505438) (lf 123152013983796) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066907) (lf 1130514567211335702) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 8560226073697495678984) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 1053936877918584872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 9150503897146556252218) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526567) (lf 1130525563267301412) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440961) (lf 12349390886) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 8560081977201117233194) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 837764092583641132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 1117004865827799116) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976913) (lf 1103500669115629636) (lf 7449976913) (lf 7449976913))) (node (node (lf 1302667) (lf 981886979388424203) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 136350985551916) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531287650886656068) (lf 1130511267736879112) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 141303956185305) (lf 828752500516749320) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 120407060603027) (lf 1116978477548240924) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 7379562420672666271798) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 1130534358689366042) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 828752500785184780) (lf 3408153) (lf 3408153))) (node (node (lf 88859811084653856798556166) (lf 954863182198259752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 12483067962) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032805) (lf 1103496269055787046) (lf 8121032805) (lf 8121032805)) (node (lf 3260747) (lf 15973417070) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2751602697) (lf 94567328481320) (lf 936853188446388286) (lf 2751602697)) (node (lf 7449600047) (lf 8264961094718503436332) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 1008926170010091610) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 1130517869235929162) (lf 1007715) (lf 1007715))) (node (node (lf 5436219409) (lf 13422878792) (lf 5436219409) (lf 5436219409)) (node (lf 12886417590) (lf 12482723892) (lf 12886417590) (lf 12886417590)) (node (lf 135254830104726) (lf 1103472078054785036) (lf 135254830104726) (lf 135254830104726)) (node (lf 208915397509228) (lf 765686708141637640) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 12684861595) (lf 102265050841116) (lf 12684861595) (lf 12684861595)) (node (lf 1153027620096901296) (lf 9150566945342316298294) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589668560) (lf 16845930564) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326247) (lf 12349259798) (lf 3326247) (lf 3326247))) (node (node (lf 57727649128487) (lf 12482723880) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668971721) (lf 116561118134336) (lf 128107668971721) (lf 128107668971721)) (node (lf 16644907208) (lf 1130522265135022122) (lf 16644907208) (lf 16644907208)) (node (lf 3440987) (lf 127558247841886) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 855785095276511268) (lf 548899)) (node (lf 102816082649251) (lf 1035940071326973992) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206509478091) (lf 112163608428616) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444022773874507946) (lf 1103512762401538096) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 80999653353768227677749252) (lf 981879282806915083) (lf 1071975470918910040) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 8633977040986658373676) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 15435874404) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 6272523563778688778248) (lf 1859763) (lf 1859763))) (node (node (lf 14295474323) (lf 14630469643) (lf 14295474323) (lf 14295474323)) (node (lf 9224227824150619963546) (lf 1035940071326974004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904298930389) (lf 1130534357749841932) (lf 136904298930389) (lf 136904298930389)) (node (lf 3252619) (lf 882780298453483528) (lf 3252619) (lf 3252619))) (node (node (lf 6644097059) (lf 128653330300956) (lf 6644097059) (lf 6644097059)) (node (lf 117111478853827) (lf 8633941019886220738618) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 1130500274499485732) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 8560172040397571784730) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3424633) (lf 1044936279760633894) (lf 1597603)) (node (lf 11068532857727317475340) (lf 1117015860944044072) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921869) (lf 136352864600136) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 138001460543550) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 126453166161972) (lf 8781695125257353756746) (lf 7527046286980775231620)) (node (lf 837769598262853778) (lf 119858310889516) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698586323) (lf 1103472077786349576) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 90169080578056) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 15435874315) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 136347495727156) (lf 106115691405487) (lf 106115691405487)) (node (lf 1126021967331868826) (lf 1130534358420930582) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244301) (lf 7969669056758351577100) (lf 3244301) (lf 3244301))) (node (node (lf 55528894308389) (lf 102258474123304) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347334) (lf 116560715481146) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108013067185963174) (lf 1130534359360454692) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 85770967089180) (lf 101166881488944) (lf 1351813)) (node (lf 8707709974640019669132) (lf 954857684640104492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 126457528238156) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449747505) (lf 1103512763743715396) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433735) (lf 1116994971498381370) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 954863182198259764) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070630109380) (lf 1130514566271811592) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812360920) (lf 7969732104954111623176) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120409073868947) (lf 1008892084880834588) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421881) (lf 109963377180726) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018385) (lf 16845684774) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 7453250294686092181516) (lf 3277083) (lf 3277083))) (node (node (lf 100617059360931) (lf 1053942375476805672) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166948361) (lf 136351925076026) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738601) (lf 1103509463195516966) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490125) (lf 127556100358206) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79174032212100) (lf 9328951336) (lf 107764488126532) (lf 79174032212100)) (node (lf 16040468655) (lf 7379535393577343860780) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 1117012562409193562) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 1103512764146368586) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 1053954470104891403) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 981890277923356724) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288981) (lf 1130496974353940492) (lf 6510288981) (lf 6510288981)) (node (lf 2105589) (lf 7010555456314998652936) (lf 2105589) (lf 2105589))) (node (node (lf 2080595991) (lf 9150449837458353291292) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 8634085132875273601078) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 16845979722) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 7674584207470803320854) (lf 3195179) (lf 3195179))) (node (node (lf 57727112224777) (lf 981890277923356712) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874766045380) (lf 119859653066816) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 61030076801067) (lf 1130534359763107882) (lf 61030076801067) (lf 61030076801067)) (node (lf 3277151) (lf 747687702794911780) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 7969876235535350530084) (lf 1204357)) (node (lf 6862972516324592599178) (lf 116554944118824) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416439491) (lf 8265123239698251857992) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742797) (lf 12349038662) (lf 7315742797) (lf 7315742797))) (node (node (lf 112709673787525) (lf 94564711235595) (lf 972885277557702724) (lf 112709673787525)) (node (lf 864788446912544912) (lf 8486421102795223040044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 128658296356966) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 630578719320277000) (lf 958565) (lf 958565))) (node (node (lf 14228275332) (lf 1053965465221333003) (lf 14228275332) (lf 14228275332)) (node (lf 12685107373) (lf 1035944469373550644) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1103472078725873686) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 8560172030501967134728) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 837764092583575592) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853765) (lf 8265042167208377647162) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808365639) (lf 1103489671851704356) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473723) (lf 91270471270436) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 8560199068592405823526) (lf 2483101701)) (node (lf 130304007577771) (lf 136347495727144) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162573) (lf 9150539935839179931724) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411994831) (lf 1130525565012131902) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385035) (lf 1138740) (lf 8781695132953935151192) (lf 385035)) (node (lf 1499191) (lf 123156845821996) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 1130496974085505032) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164312) (lf 107761266884616) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738740763) (lf 15704342539) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309487) (lf 1117021358502264884) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 1130496975293464602) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 7453178237092054122508) (lf 3211535) (lf 3211535))) (node (node (lf 11544076450) (lf 119852807651368) (lf 11544076450) (lf 11544076450)) (node (lf 48933166964805) (lf 8634058113476532584506) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274597) (lf 138001058676774) (lf 7047274597) (lf 7047274597)) (node (lf 3227975) (lf 127555160834096) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 981870486713761803) (lf 7969876242132420296752) (lf 73735)) (node (lf 3288719399) (lf 1035922479140732972) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697804) (lf 119860995244116) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7047094321) (lf 138002668585030) (lf 7047094321) (lf 7047094321))) (node (node (lf 1695919) (lf 12885426187) (lf 1695919) (lf 1695919)) (node (lf 135802505322647) (lf 12214255668) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967054487) (lf 1130525561388253192) (lf 14967054487) (lf 14967054487)) (node (lf 2056315) (lf 6494001586253917896712) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 819740900799725596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197744817) (lf 8486421108292781178934) (lf 141300197744817) (lf 141300197744817)) (node (lf 193520556769360) (lf 11812167728) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473693) (lf 7969786150348663422988) (lf 3473693) (lf 3473693))) (node (node (lf 1035923583015338118) (lf 918836583665713192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 9150485886046581620800) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 1130500274902138922) (lf 7047028777) (lf 7047028777)) (node (lf 3391829) (lf 127556503011396) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109960827576454) (lf 136348770959400) (lf 111063023042630) (lf 109960827576454)) (node (lf 12819226791) (lf 9150422824656682041388) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 126458467762266) (lf 14966972619) (lf 14966972619)) (node (lf 2056437) (lf 1044949471014486096) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 116554944118795) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 1053947873035026484) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 882782501033508876) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007229) (lf 8560081958509419560968) (lf 2007229) (lf 2007229))) (node (node (lf 6375596055) (lf 9150485866255372320796) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1116992771199893558) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 16443490398) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 7674638250666331865110) (lf 3440941) (lf 3440941))) (node (node (lf 1400875) (lf 1116998268757737512) (lf 1400875) (lf 1400875)) (node (lf 1044953874766045320) (lf 123158187999296) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 109412288167125515646877738) (lf 1103486374122078256) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490145) (lf 8781397866791225835556) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 828759099465662500) (lf 155653)) (node (lf 90068884532266470469812234) (lf 1035937872303685672) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 58829979607107) (lf 126456722931776) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962027) (lf 138000521019440) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 614411) (lf 819749699241558060) (lf 130854232637510) (lf 614411)) (node (lf 35737416605737) (lf 864785693166534700) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465225) (lf 1117015860944076896) (lf 5436465225) (lf 5436465225)) (node (lf 2023651) (lf 1103509466953613406) (lf 2023651) (lf 2023651))) (node (node (lf 1466515) (lf 14227767303) (lf 1466515) (lf 1466515)) (node (lf 105016045559963) (lf 1008916274136809524) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272277) (lf 1130514566540247052) (lf 15101272277) (lf 15101272277)) (node (lf 17248821441) (lf 909828288926007304) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819095703) (lf 119857237147676) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150531) (lf 136351656640566) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 16846274670) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 111061009776666) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3506545) (lf 828759099599880230) (lf 1335431)) (node (lf 1417261) (lf 119853479051304) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 123158724870216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 138002669437008) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093893) (lf 100064618266676) (lf 8560289157077627813956) (lf 112710479093893)) (node (lf 3959857203) (lf 954857685714108460) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 138001460928574) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 7231799291609604079624) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 128652189450340) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1053962166686400564) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002650) (lf 138001058545686) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178761) (lf 1071931485487415304) (lf 3178761) (lf 3178761))) (node (node (lf 15235080355) (lf 1008900880973791272) (lf 15235080355) (lf 15235080355)) (node (lf 954873085387358340) (lf 8265060181606887161914) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608643239) (lf 1103496268921569316) (lf 128108608643239) (lf 128108608643239)) (node (lf 3350935) (lf 118758262374436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 8781695105466144456742) (lf 9463472261)) (node (lf 130304007577741) (lf 15704342568) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 123158993305676) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344681134) (lf 1103496271069052996) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1302673) (lf 1116992772206690358) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 126455380754476) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544308436063486623812) (lf 138001058430984) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303956299993) (lf 6125057697579801018376) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 102815008792731) (lf 85765396955164) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299262110) (lf 8633913996089433210934) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195679) (lf 909811795379175450) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 111060070252556) (lf 3162391) (lf 3162391))) (node (node (lf 1368103) (lf 426024) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 123157785346106) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274537) (lf 137999849930790) (lf 7047274537) (lf 7047274537)) (node (lf 3162443) (lf 13960151120) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 10469212171) (lf 8781695110963702595632) (lf 1237127)) (node (lf 7449468971) (lf 7527091331768779194412) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 9150639019429028773972) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 134706147213382) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1053952273028038728) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 102261292744756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621060246) (lf 1130485979237498892) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056411) (lf 8560036922513145774088) (lf 2056411) (lf 2056411))) (node (node (lf 156132597514252) (lf 8264979100320919928860) (lf 156132597514252) (lf 156132597514252)) (node (lf 1153027620231151800) (lf 9150539923744552026166) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564909264) (lf 16443228222) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211559) (lf 1044936278015803404) (lf 3211559) (lf 3211559))) (node (node (lf 22542605918217) (lf 1035930175722176552) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 954868680830386240) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638249672) (lf 909820591472197674) (lf 15638249672) (lf 15638249672)) (node (lf 3178841) (lf 127557308317776) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 7969786163542802956324) (lf 286731)) (node (lf 102815948431523) (lf 981896874993221672) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 8265060189303468556360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498218) (lf 1130517867491098672) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1663115) (lf 900814492802809900) (lf 999913478834339920) (lf 1663115)) (node (lf 4362477609) (lf 7822320301741961707564) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 136354475212896) (lf 6510223433) (lf 6510223433)) (node (lf 2056403) (lf 5534653800828964536328) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 1053962166686400523) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 13422362676) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950553) (lf 1130525561656688652) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 1044936277747367944) (lf 3195139) (lf 3195139))) (node (node (lf 2617548835) (lf 1116978477548732444) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 8043645209526441345082) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678058756990325784612) (lf 1130496975964553252) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473717) (lf 7674638252865355120666) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3252619) (lf 8781442903887011250214) (lf 1597579)) (node (lf 26941055082509) (lf 14630469672) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478159274122) (lf 126457259802696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 127555697860712) (lf 15906726061) (lf 15906726061))) (node (node (lf 7526974222789667537028) (lf 119852807651339) (lf 1044949469739221062) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 8486484153190006341676) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 1130488177992351752) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 6051225685288554807304) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972877321) (lf 1138788) (lf 5972877321) (lf 5972877321)) (node (lf 11732417495893667069982) (lf 1053965465221333044) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245001371) (lf 1103496267982045206) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 8781587002582412951560) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1116987273641295912) (lf 1351717) (lf 1351717)) (node (lf 12027628456416746422278) (lf 112162668904506) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365787996386) (lf 1103509463061299236) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3473729) (lf 114360350015526) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155205) (lf 3539325) (lf 972878685991010346) (lf 1155205)) (node (lf 8707709976289488486564) (lf 864785690750517292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 13691027532) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976881) (lf 1130522266879852612) (lf 7449976881) (lf 7449976881))) (node (node (lf 1433739) (lf 981886982677020730) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 837769590141796404) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368595) (lf 134699301781512) (lf 14564368595) (lf 14564368595)) (node (lf 141303956185273) (lf 7010501413119470108680) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073885339) (lf 9150359765465805717532) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 7527136373262611120182) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 16443015204) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 7969732107153134878732) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120682653817520134) (lf 1008906378532012072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852101) (lf 8634112156672061128762) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258185) (lf 1130517866820010022) (lf 7047258185) (lf 7047258185)) (node (lf 3375437) (lf 114361960628286) (lf 3375437) (lf 3375437)))) (node (node (node (lf 40134926016521) (lf 9328558120) (lf 972881985465417790) (lf 40134926016521)) (node (lf 11879702699) (lf 819749696892747820) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 8634085152666482901082) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 1130522267282505802) (lf 1007699) (lf 1007699))) (node (node (lf 9731940489) (lf 13422362635) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 900825483422728244) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 1130493675819008012) (lf 1777753) (lf 1777753)) (node (lf 2105595) (lf 7674611221371986198536) (lf 2105595) (lf 2105595))) (node (node (lf 12684861581) (lf 7822284264148849655836) (lf 12684861581) (lf 12684861581)) (node (lf 1597507) (lf 119858981978166) (lf 1597507) (lf 1597507)) (node (lf 140752589619408) (lf 2007110) (lf 140752589619408) (lf 140752589619408)) (node (lf 3408169) (lf 107762206408726) (lf 3408169) (lf 3408169))) (node (node (lf 57727112241161) (lf 900825483422728232) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013001) (lf 8265123235300205346880) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 1130525563669954602) (lf 1925227) (lf 1925227)) (node (lf 3473755) (lf 130857453863016) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 936849888569327652) (lf 77978150488493595035746308)) (node (lf 129204361715875) (lf 1117004865827602472) (lf 129204361715875) (lf 129204361715875)) (node (lf 120410282221763) (lf 8634031099575349706824) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941613) (lf 1130534360165761072) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 1008900883591462956) (lf 1071984267011932264) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 109962706092076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573321) (lf 1117021358502264932) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 828739306377019400) (lf 1728691) (lf 1728691))) (node (node (lf 14295474309) (lf 14630871130) (lf 14295474309) (lf 14295474309)) (node (lf 9224218816401005428890) (lf 13690830900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762026697) (lf 1130488178931875862) (lf 136903762026697) (lf 136903762026697)) (node (lf 3285391) (lf 7453367386077380771848) (lf 3285391) (lf 3285391))) (node (node (lf 3422904355) (lf 136349911810076) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289283) (lf 9150449853951027707962) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 134702523777060) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359035) (lf 7674755346455666966554) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 1071957877524906022) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 15033172008) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928551710789) (lf 8265096220299510841420) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960551) (lf 1130514569895690302) (lf 7449960551) (lf 7449960551))) (node (node (lf 139275) (lf 136348770959412) (lf 8560262142076933308496) (lf 139275)) (node (lf 1387172460461703204) (lf 1008900881242652716) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14295916739) (lf 1130493675550572552) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 91268592222216) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029859676187) (lf 15436177510) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691405471) (lf 819252) (lf 106115691405471) (lf 106115691405471)) (node (lf 1126021967331803290) (lf 16845586458) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293453) (lf 6125012663782550487052) (lf 3293453) (lf 3293453))) (node (node (lf 55528894341157) (lf 105557411659816) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 8265123232001670463546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365787996326) (lf 1130496976098770982) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3227973) (lf 107763548586026) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 85765396856843) (lf 972878686393663536) (lf 1613957)) (node (lf 8707709976289488437388) (lf 981879282806980652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 9150639015030982262860) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726417) (lf 1130534361507938372) (lf 7315726417) (lf 7315726417))) (node (node (lf 1695879) (lf 12482723851) (lf 1695879) (lf 1695879)) (node (lf 105015642841239) (lf 981884780365135924) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967054547) (lf 1103496267042521096) (lf 14967054547) (lf 14967054547)) (node (lf 9445854497302812360888) (lf 8560027915313891016712) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6862900449933387776138) (lf 1116978477548339228) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691421873) (lf 7822338321638029361206) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457315920) (lf 16845717546) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375389) (lf 7969759128750899150860) (lf 3375389) (lf 3375389))) (node (node (lf 127005875298467) (lf 12214255656) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 8043681241621995257920) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139051561) (lf 1130531060959739942) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539277) (lf 13153910852) (lf 3539277) (lf 3539277)))) (node (node (node (lf 900799099506311300) (lf 126453166161960) (lf 936856486981271620) (lf 900799099506311300)) (node (lf 11745452199) (lf 8043618180232095678508) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 14630551642) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 1130534361910591562) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 1117004867103031372) (lf 14026940553) (lf 14026940553)) (node (lf 16644571321) (lf 1008911876090232884) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865737) (lf 1103478675124649996) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 792708305905909768) (lf 2105581) (lf 2105581))) (node (node (lf 4228112411) (lf 105563585773596) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 123157516910646) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 16443375696) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 7969732112650693017622) (lf 3244331) (lf 3244331))) (node (node (lf 57727649128457) (lf 1008911876090232872) (lf 57727649128457) (lf 57727649128457)) (node (lf 972891882211803272) (lf 1008911876358930496) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076604459) (lf 134702523875376) (lf 61030076604459) (lf 61030076604459)) (node (lf 3318163) (lf 7674593222366639472676) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 7969930278730879074340) (lf 1335429)) (node (lf 8633859947400709554314) (lf 1053958868151468072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 981894676641169480) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315742765) (lf 16845832262) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293082253) (lf 1053936877918584843) (lf 1044942872669372484) (lf 95118293082253)) (node (lf 105564995960976) (lf 8633995055385167888428) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085524113) (lf 136354877866086) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 7453115184498247565320) (lf 958549) (lf 958549))) (node (node (lf 116558702723204) (lf 1053965467436007520) (lf 116558702723204) (lf 116558702723204)) (node (lf 12685107357) (lf 1053958868151468084) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905947) (lf 1130493676490096662) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 909801896486158344) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 864785690750451752) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 900822186766958650) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780423) (lf 134701180829732) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506491) (lf 96768029491236) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 8781559997477323096102) (lf 4630585349)) (node (lf 95119232770189) (lf 819240) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 116561923440716) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407411994799) (lf 1130531062570352702) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385055) (lf 918834388602028086) (lf 385055) (lf 385055)) (node (lf 34638307680295) (lf 1035922479141126188) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 1103478674856214536) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583272) (lf 9127378952) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85231410240267290920763402) (lf 15704612970) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 15704342580) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034767) (lf 1130500273828397082) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 8781343810401557757964) (lf 3244303) (lf 3244303))) (node (node (lf 94569074278532) (lf 123151745187880) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259987013) (lf 9150566947541339553850) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 1130507971215212582) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293511) (lf 12752191550) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 1008892084880637963) (lf 7969930285327948841008) (lf 188423)) (node (lf 4228259887) (lf 1053936877918650412) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 123159530176596) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657385143260479568) (lf 138003205521478) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7600842271574581133446) (lf 12886040640) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 864793387331960884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577667223) (lf 1103509461182251016) (lf 16577667223) (lf 16577667223)) (node (lf 1007723) (lf 828753600028393480) (lf 1007723) (lf 1007723))) (node (node (lf 8043618172539877081226) (lf 8486322014807327686684) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171377) (lf 8633995060882726027318) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025179345) (lf 16845766704) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 8560081960708442816524) (lf 3490077) (lf 3490077))) (node (node (lf 1035927981061849222) (lf 954865381221548072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 109964048269376) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 138001058709546) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424597) (lf 13959299142) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138699) (lf 1105960) (lf 114361557975110) (lf 1138699)) (node (lf 16040452263) (lf 102266124582956) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 9150639022727563657306) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 1103512764549021776) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 1053958868151468043) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 12885426228) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288969) (lf 134699570216972) (lf 6510288969) (lf 6510288969)) (node (lf 1941693) (lf 8781442887394336833544) (lf 1941693) (lf 1941693))) (node (node (lf 6375858207) (lf 109961632350236) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 12214632502) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 16846143582) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 7969786155846221561878) (lf 3457325) (lf 3457325))) (node (node (lf 58827831877675) (lf 12885426216) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1053947873035321408) (lf 1663051) (lf 1663051)) (node (lf 131407546245347) (lf 1130507971886301232) (lf 131407546245347) (lf 131407546245347)) (node (lf 3514795) (lf 6494019616045590200356) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 7010555471708161441828) (lf 286725)) (node (lf 90068884532267569981440010) (lf 1117002666804314152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 128655746220096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 1103492971191943216) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155211) (lf 819749699509993516) (lf 936859785516154954) (lf 1155211)) (node (lf 3288703017) (lf 9150449846254446313516) (lf 3288703017) (lf 3288703017)) (node (lf 53331750395977) (lf 15033204832) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 1130534363252768862) (lf 2023635) (lf 2023635))) (node (node (lf 1728659) (lf 14228185172) (lf 1728659) (lf 1728659)) (node (lf 105015911276715) (lf 109957874253876) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 1103496267310956556) (lf 14564368585) (lf 14564368585)) (node (lf 141303889002688) (lf 936849886690279432) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14966579351) (lf 1008892085149630492) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 7379562422871689527354) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162274341) (lf 1103473179177041956) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375413) (lf 118757591285786) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3539313) (lf 792724798580326438) (lf 1597575)) (node (lf 26941055131685) (lf 1035947767908483112) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 1117002666804543560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693613) (lf 118759604838488) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835717) (lf 105562444922932) (lf 1044946171204288582) (lf 112711552835717)) (node (lf 3959873587) (lf 8634031084182186917932) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322158224) (lf 138002266234954) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 7453160220494521352200) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 136348770959460) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 1117012562409111604) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696389844702937114) (lf 1130507970141470742) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211529) (lf 7674755336560062316552) (lf 3211529) (lf 3211529))) (node (node (lf 12013887651) (lf 94564711235624) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 918836585276473402) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726957799) (lf 1130517866685792292) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375425) (lf 127554355527716) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122437) (lf 3441021) (lf 828759099868315690) (lf 1122437)) (node (lf 103915460010125) (lf 16643981352) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 1035940071327170636) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407076245678) (lf 936856482887630916) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 900822184887795723) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 9150638997438796218412) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531287650886656082) (lf 1130507969201946632) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 141303956299961) (lf 6272631650169745866760) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 120407194837147) (lf 954848888546983964) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144030826654) (lf 9150422830154240180278) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321423) (lf 1130514567479771162) (lf 15101321423) (lf 15101321423)) (node (lf 3227927) (lf 118756651761676) (lf 3227927) (lf 3227927))) (node (node (lf 56628540153895) (lf 837769590141796392) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745223) (lf 1053944574500438074) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500754985) (lf 1103492970520854566) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195211) (lf 14497022040) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 94567060045864) (lf 882809992917844030) (lf 1368199)) (node (lf 4228243495) (lf 7822239236948668891180) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 128657088397396) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 138004682096710) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 1053952271081603083) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 1035930175722176564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254427451542) (lf 693631316683603980) (lf 135254427451542) (lf 135254427451542)) (node (lf 2056379) (lf 8781397851398063046664) (lf 2056379) (lf 2056379))) (node (node (lf 19059154956) (lf 8633913981795782049820) (lf 19059154956) (lf 19059154956)) (node (lf 1153027620231151792) (lf 116560447045686) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123709958062288) (lf 16845881406) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227943) (lf 7969876222341210996748) (lf 3227943) (lf 3227943))) (node (node (lf 57727112241189) (lf 1053944574500093992) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 8634031095177303195712) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355080093896) (lf 1130514568553513002) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359067) (lf 122060286967896) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 8560081973902582349860) (lf 286739)) (node (lf 129204227498147) (lf 1008918473160097832) (lf 129204227498147) (lf 129204227498147)) (node (lf 113813212455107) (lf 918844281857867848) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224444023324234301610) (lf 1130525564072607792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 918828887084204043) (lf 1044949475108126800) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 8043681230626878980140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 101553310987325458780586000) (lf 1053968763756265572) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 76974940848136) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 1117012563684425818) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 954875276826345524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885001) (lf 1103509461450686476) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 1071957875511640072) (lf 3219847) (lf 3219847))) (node (node (lf 2885984291) (lf 10469802012) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 8265006138411358617658) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 1103478676735262756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506485) (lf 101165405093914) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3375481) (lf 101166210400294) (lf 1335443)) (node (lf 11068532859376786292772) (lf 123152013983784) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679437) (lf 9150639012831959007304) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 138004280049768) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 123154362794036) (lf 1044953867785797702) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 8634058105779951190060) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 16442785800) (lf 6107586579) (lf 6107586579)) (node (lf 2040055) (lf 828747002958528520) (lf 2040055) (lf 2040055))) (node (node (lf 18791202838) (lf 1117019160485757030) (lf 18791202838) (lf 18791202838)) (node (lf 11732412989545260630046) (lf 15033172020) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410684874907) (lf 1130517865746268182) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 8560262102494514708488) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 11543085096) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 8265096210403906191418) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 1044925281758674980) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506497) (lf 118758396592166) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 1044936280029069354) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 900814488306352172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 8634112166567665778764) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449944145) (lf 1130525565414785092) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695883) (lf 102261292744715) (lf 1695883) (lf 1695883)) (node (lf 135802505339063) (lf 900819985864507444) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916741) (lf 137997836664840) (lf 14295916741) (lf 14295916741)) (node (lf 141303956054201) (lf 738665110377365512) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120407194820755) (lf 864776894657495068) (lf 120407194820755) (lf 120407194820755)) (node (lf 21475369022) (lf 105565330604086) (lf 21475369022) (lf 21475369022)) (node (lf 1008928926708908190) (lf 16845668388) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522841) (lf 8560027917512914272268) (lf 3522841) (lf 3522841))) (node (node (lf 88859811120685952419553286) (lf 100062269456424) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729796874309) (lf 126456320278586) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258153) (lf 1130522264866586662) (lf 7047258153) (lf 7047258153)) (node (lf 3440973) (lf 118760007204926) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4899282953) (lf 105562176487464) (lf 1044939579503476798) (lf 4899282953)) (node (lf 11879702695) (lf 8633895976193365557292) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 9150593986731289870426) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 1130525565817438282) (lf 1007667) (lf 1007667))) (node (node (lf 11879456909) (lf 13422911560) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 918839882200645684) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332425) (lf 1130494775330652172) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056429) (lf 7969759126551875895304) (lf 2056429) (lf 2056429))) (node (node (lf 103364630364300) (lf 8265006121918684200988) (lf 103364630364300) (lf 103364630364300)) (node (lf 4765294659) (lf 1008906378800791606) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 2056262) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 127553416003606) (lf 3457321) (lf 3457321))) (node (node (lf 26940786647049) (lf 918839882200645672) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 981890278594658368) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030211084331) (lf 1103509463463952426) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490139) (lf 6494001601647080685604) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 972878685588357156) (lf 1106053)) (node (lf 129205167055019) (lf 13690830888) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 9150539933640156676168) (lf 129206375243971) (lf 129206375243971)) (node (lf 893035) (lf 104465953677374) (lf 893035) (lf 893035))) (node (node (lf 81000834017446539126980612) (lf 1008900880973791243) (lf 8781695118660283990078) (lf 81000834017446539126980612)) (node (lf 105564995961004) (lf 8265060173910305767468) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 15704342628) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056518695862450) (lf 7010393326728413020168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10470178948) (lf 123152013983755) (lf 10470178948) (lf 10470178948)) (node (lf 9224227823600260169882) (lf 1008922871206674484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930377) (lf 16442900502) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293443) (lf 7674728314962298044424) (lf 3293443) (lf 3293443))) (node (node (lf 6644129827) (lf 94561490010152) (lf 6644129827) (lf 6644129827)) (node (lf 117111747322053) (lf 105565599039546) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616103) (lf 138001058660388) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391803) (lf 8560226083593100328986) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3473785) (lf 7969876236634862157862) (lf 1089541)) (node (lf 97318390292645) (lf 126450683117608) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 954875277900152908) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960527) (lf 1103496270666399806) (lf 7449960527) (lf 7449960527))) (node (node (lf 385041) (lf 1105972) (lf 8781623070961850581072) (lf 385041)) (node (lf 169332575739954) (lf 8634085127377715462188) (lf 169332575739954) (lf 169332575739954)) (node (lf 14295916691) (lf 1103473177297993736) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 96766150443016) (lf 2023607) (lf 2023607))) (node (node (lf 50029725442067) (lf 1117021359509012586) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691372719) (lf 1117019159478976564) (lf 106115691372719) (lf 106115691372719)) (node (lf 1126020317460381850) (lf 1130494776270176282) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326221) (lf 6272586616372495335436) (lf 3326221) (lf 3326221))) (node (node (lf 88255274378863047984037892) (lf 112155286732840) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 981886980059775034) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 1103478676869480486) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162439) (lf 12349472816) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 819740903148535836) (lf 1044936280431722544) (lf 13221798021)) (node (lf 1433647) (lf 1008900880973856812) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 128656551526476) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726385) (lf 138002265882694) (lf 7315726385) (lf 7315726385))) (node (node (lf 1433759) (lf 12483387450) (lf 1433759) (lf 1433759)) (node (lf 100617327796375) (lf 1008906378532012084) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564352151) (lf 1130517864806744072) (lf 14564352151) (lf 14564352151)) (node (lf 9445854497302812229816) (lf 8781388844198808289288) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043492070650799079562) (lf 10469408796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 8265060179407863906358) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818520) (lf 11812118576) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391773) (lf 8560054939110678544396) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 864793387331960872) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333810761) (lf 900825485301841984) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032777) (lf 1130534359494672422) (lf 8121032777) (lf 8121032777)) (node (lf 3178833) (lf 114362363281476) (lf 3178833) (lf 3178833)))) (node (node (node (lf 900799099506311300) (lf 128649974317067) (lf 972885284000301124) (lf 900799099506311300)) (node (lf 12819226795) (lf 837764095402262572) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 8634112174264247173210) (lf 14966989007) (lf 14966989007)) (node (lf 111830139851395718072385586) (lf 1130525566220091472) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 13690830859) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 105559827677236) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 1130500272888872972) (lf 5973385289) (lf 5973385289)) (node (lf 2105533) (lf 7674638242969750470664) (lf 2105533) (lf 2105533))) (node (node (lf 6375596059) (lf 7822320292945868685340) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1035927976699265078) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 16846028880) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 7969741119849947774998) (lf 3309867) (lf 3309867))) (node (node (lf 10920940892388331929636) (lf 105559827677224) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1044949476249731208) (lf 8486511185782886891584) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 109412288176133265261609034) (lf 101166881923120) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408225) (lf 7969741127546529169444) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 8560226089090658467876) (lf 1597573)) (node (lf 8633913991695816810634) (lf 1117009263874179112) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314800843) (lf 8634058121173113978952) (lf 129207314800843) (lf 129207314800843)) (node (lf 893029) (lf 138002266783818) (lf 893029) (lf 893029))) (node (node (lf 112710479126669) (lf 1116987274916986924) (lf 8560199085085080240196) (lf 112710479126669)) (node (lf 105564995944592) (lf 9150503889449974857772) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322191048) (lf 136355146301546) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958517) (lf 7674476113383164837896) (lf 958517) (lf 958517))) (node (node (lf 14228357252) (lf 15033491552) (lf 14228357252) (lf 14228357252)) (node (lf 12953559213) (lf 1117009263874179124) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 1130496975025029142) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 936823494653034504) (lf 3482023) (lf 3482023))) (node (node (lf 15235063971) (lf 918828887084204072) (lf 15235063971) (lf 15235063971)) (node (lf 954875284611965122) (lf 8633977048683239768122) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 61029808136231) (lf 137999715713060) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522875) (lf 12349374500) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 7969930279830390702118) (lf 2483134469)) (node (lf 130303739125901) (lf 1117019159478976552) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531386380) (lf 1008918473428697164) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407344877774) (lf 1130534361105285182) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 81605370723245044590002182) (lf 954863185621057590) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 1053936877919043628) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 1130500272620437512) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 114358336749576) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590831888008332066826) (lf 16644104312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7084410014100092207262) (lf 16643981364) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1576312102422429726) (lf 1130507970409906202) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3260687) (lf 93467883945996) (lf 3260687) (lf 3260687))) (node (node (lf 11074289796) (lf 6711312424) (lf 11074289796) (lf 11074289796)) (node (lf 40136939708425) (lf 119859250413626) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498665) (lf 1103489671985922086) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342663) (lf 13154844740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 85770967482396) (lf 8560226095687728234544) (lf 319495)) (node (lf 7449485359) (lf 1116987273641361452) (lf 7449485359) (lf 7449485359)) (node (lf 1062963875027648652) (lf 1117009263874310228) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657385143260479536) (lf 138003608223814) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1187857) (lf 954873081225707592) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 918836583665713204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005335) (lf 1130531058946473992) (lf 14967005335) (lf 14967005335)) (node (lf 1007707) (lf 747672309632122888) (lf 1007707) (lf 1007707))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 112162400469046) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490649) (lf 2007224) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522845) (lf 882806691430170636) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981531652230) (lf 981886979388424232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485861384) (lf 8265060184905422045248) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915977) (lf 1130507971483648042) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473749) (lf 14496235590) (lf 3473749) (lf 3473749)))) (node (node (node (lf 106507) (lf 327691) (lf 118759604551750) (lf 106507)) (node (lf 16040583343) (lf 7822284272944942678060) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 128657491050586) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 1130534362313244752) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 1117009264881107028) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909034) (lf 918844280247222324) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120967257) (lf 137998105100300) (lf 8120967257) (lf 8120967257)) (node (lf 1153058959936815292) (lf 855785093397463048) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10671579287) (lf 954848889621086236) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8634112154473037873206) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 16443572328) (lf 15772442787) (lf 15772442787)) (node (lf 3506477) (lf 936831191234428950) (lf 3506477) (lf 3506477))) (node (node (lf 90067113590792198824411146) (lf 918844280247222312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 1116998268758032448) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407546245291) (lf 1103489672657010736) (lf 131407546245291) (lf 131407546245291)) (node (lf 3539297) (lf 828755800930730020) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 792723699068698660) (lf 548869)) (node (lf 102816082665643) (lf 13422362664) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 136352327729216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 1130514568956166192) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1269899) (lf 837764092583575563) (lf 1071967774337515594) (lf 1269899)) (node (lf 4362477613) (lf 105564659515436) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 126458870415456) (lf 5436448841) (lf 5436448841)) (node (lf 2023603) (lf 1103512766159634536) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 14227767307) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 1053952271081603124) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885013) (lf 936825696562053132) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 972878683709308936) (lf 3162371) (lf 3162371))) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 7527136375461634375738) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 1130494776941264932) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391797) (lf 6493992588950267789338) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3359091) (lf 7969786164642314584102) (lf 1204363)) (node (lf 26941055131661) (lf 1053962166686400552) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456714) (lf 13422592072) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315497005) (lf 138003608961118) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552966797) (lf 109960223064116) (lf 1071967769371164742) (lf 112711552966797)) (node (lf 12550856883) (lf 9150539918246993887276) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229187940496) (lf 1130480481410842632) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147447) (lf 7674521149379438624776) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282224791) (lf 1106020) (lf 12282224791) (lf 12282224791)) (node (lf 96111964126363120197550110) (lf 14630469684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12765696388194831515674) (lf 137998776188950) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227913) (lf 7969930263337716285448) (lf 3227913) (lf 3227913))) (node (node (lf 15235113123) (lf 1035922479140667432) (lf 15235113123) (lf 15235113123)) (node (lf 954875284611965060) (lf 8633995063081749282874) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407277777063) (lf 1103500666968145956) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408193) (lf 96768163708966) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 7969786166841337839658) (lf 11074084997)) (node (lf 130303739076749) (lf 819749693805723692) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1053954470105088076) (lf 114912724082829) (lf 114912724082829)) (node (lf 1076488969238724782) (lf 1130517868833275972) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695889) (lf 954865381221548043) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 128654404042796) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531287650685304900) (lf 1103489669972656136) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 136905775456441) (lf 6493992579054663139336) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102814874558611) (lf 1008892084880736284) (lf 102814874558611) (lf 102814874558611)) (node (lf 860289795624386718) (lf 102266795671606) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321375) (lf 1130525562596212762) (lf 15101321375) (lf 15101321375)) (node (lf 3293463) (lf 6493992581253686394892) (lf 3293463) (lf 3293463))) (node (node (lf 88858040197222780681601030) (lf 918834384642424872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 1116994970223149114) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273269289) (lf 1130514568285077542) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244363) (lf 15570763880) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 94560953106443) (lf 104465953243198) (lf 1122313)) (node (lf 7449468967) (lf 8043600165833586163756) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 136353669906516) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 1103496271471706186) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 1117002668079775816) (lf 5435957257) (lf 5435957257)) (node (lf 136902151184567) (lf 1053944574500094004) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830153878) (lf 16845471756) (lf 135254830153878) (lf 135254830153878)) (node (lf 1007725) (lf 7010528434717234380808) (lf 1007725) (lf 1007725))) (node (node (lf 10537361549) (lf 9150422815860589019164) (lf 10537361549) (lf 10537361549)) (node (lf 1153027620231119024) (lf 8486484158687564480566) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668568) (lf 16443277380) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309863) (lf 8560262104693537964044) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663433) (lf 1116994970222805032) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 9150539929242110165056) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093896) (lf 1130517867088445482) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391835) (lf 127557845188696) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 8781442902787499622436) (lf 548883)) (node (lf 129205167038635) (lf 112156897542184) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 9150503904843137646664) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224435015574619766954) (lf 1103509463866605616) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 42334217805837) (lf 954857684640038923) (lf 1044953873154637912) (lf 42334217805837)) (node (lf 106114751783085) (lf 8265042159511796252716) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858317001) (lf 1117019159478976612) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 6051162634893771505672) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 14630838362) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 112156897542196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622493385) (lf 1103512759985618956) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227907) (lf 855758700689211400) (lf 3227907) (lf 3227907))) (node (node (lf 2886000675) (lf 126454307012636) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342723) (lf 864793389747929146) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076773038304034852) (lf 792723702625468452) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522869) (lf 936849887898239002) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3408249) (lf 972878685722574886) (lf 1597587)) (node (lf 11068532859376786292748) (lf 1053965465221333032) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388921925) (lf 128656283091016) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307833036972) (lf 1130511271360757822) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7527046286980976582794) (lf 123154631229492) (lf 1071984262045827142) (lf 7527046286980976582794)) (node (lf 12550824083) (lf 9150566939844758159404) (lf 12550824083) (lf 12550824083)) (node (lf 1745107) (lf 16845438984) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 693629114103578632) (lf 16712130743) (lf 16712130743))) (node (node (lf 18791202824) (lf 15436144742) (lf 18791202824) (lf 18791202824)) (node (lf 106115691405495) (lf 126450683117620) (lf 106115691405495) (lf 106115691405495)) (node (lf 1126021967331868874) (lf 1130525562327777302) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195149) (lf 8781695088973470040072) (lf 3195149) (lf 3195149))) (node (node (lf 55528357437477) (lf 100059182432296) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736542807803314182) (lf 954865382295502906) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071984270166999206) (lf 1103512761596231716) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3522881) (lf 127554489745446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 774704900767711243) (lf 855785096081817648) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 918828887084269612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 9150621000632472748108) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944113) (lf 1103509465208782916) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302663) (lf 1053944574500093963) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 918834384642424884) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368581) (lf 1103492968507588616) (lf 14564368581) (lf 14564368581)) (node (lf 136904835801273) (lf 7674584199774221926408) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120409073901723) (lf 900805692213329948) (lf 120409073901723) (lf 120409073901723)) (node (lf 21475369008) (lf 8633977046484216512566) (lf 21475369008) (lf 21475369008)) (node (lf 1843297) (lf 16443031590) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 828755799320117260) (lf 3195163) (lf 3195163))) (node (node (lf 88859811120685952352403462) (lf 1035927976698888232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 128655343566906) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 1130525563401519142) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457357) (lf 122058542137406) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605864921497911300) (lf 112155286634507) (lf 1071961177267748926) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 100067101294636) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 1053962166686482522) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 1103509465611436106) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 112159246549068) (lf 14026940557) (lf 14026940557)) (node (lf 16644513974) (lf 954868679756480564) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769429) (lf 1103475376589717516) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056381) (lf 828759097586614280) (lf 2056381) (lf 2056381))) (node (node (lf 1302559) (lf 864776897073512476) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 8486511180285328752694) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 16443326538) (lf 6913040483) (lf 6913040483)) (node (lf 3522857) (lf 6493992586751244533782) (lf 3522857) (lf 3522857))) (node (node (lf 57727649128485) (lf 954868679756480552) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906121) (lf 8486484164185122619456) (lf 128107668906121) (lf 128107668906121)) (node (lf 59930564976683) (lf 1130531061228175402) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539291) (lf 828753601907441700) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 1044936279626416164) (lf 1138821)) (node (lf 129205167022243) (lf 1008922871206674472) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 116561655005256) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742821) (lf 138001461477438) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017453136398098442) (lf 1008900883859898412) (lf 936856480001867844) (lf 81000834017453136398098442)) (node (lf 97318457409680) (lf 918828888695078956) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724066449) (lf 16643981412) (lf 114912724066449) (lf 114912724066449)) (node (lf 991349) (lf 7231754255613330292744) (lf 991349) (lf 991349))) (node (node (lf 14228357266) (lf 1053965467167572064) (lf 14228357266) (lf 14228357266)) (node (lf 12953559227) (lf 116554944118836) (lf 12953559227) (lf 12953559227)) (node (lf 1117015867454554312) (lf 16845553686) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3318163) (lf 7969876220142187741192) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 819749693805658152) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 8043681238323460374586) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273252903) (lf 1130507971080994852) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 8781587012478017601562) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3506553) (lf 909818389160575014) (lf 872488965)) (node (lf 97318390292621) (lf 128649974808616) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 8486457149184428113996) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960495) (lf 1130517868430622782) (lf 7449960495) (lf 7449960495))) (node (node (lf 647185) (lf 425995) (lf 8781695128555888640080) (lf 647185)) (node (lf 169332575739940) (lf 9150593961442522431532) (lf 169332575739940) (lf 169332575739940)) (node (lf 1794259) (lf 1130494775062216712) (lf 1794259) (lf 1794259)) (node (lf 2039929) (lf 12349145096) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 1117021359777448042) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 15435874356) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956382669815962) (lf 765696607303057434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 693631313126834188) (lf 3162383) (lf 3162383))) (node (node (lf 94569074278532) (lf 116553870114856) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 8486484160886587736122) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1130500274633703462) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 118759067680816) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 918820090991050763) (lf 1071957878195994672) (lf 1105927)) (node (lf 3288719403) (lf 94564711301164) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697860) (lf 136353133035596) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315529777) (lf 134704133701702) (lf 7315529777) (lf 7315529777))) (node (node (lf 1695903) (lf 954868679756480523) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 100062269456436) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716441) (lf 1130522262853320712) (lf 16577716441) (lf 16577716441)) (node (lf 9187586568371679461560) (lf 6272640657369000624136) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043618172539944263818) (lf 7527091322972686172188) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197744825) (lf 918834386253217846) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556818512) (lf 16443113520) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440925) (lf 828759097855049740) (lf 3440925) (lf 3440925))) (node (node (lf 819750800901554310) (lf 900822184887795752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852041) (lf 8633977051981774651456) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032745) (lf 1103478677137915946) (lf 8121032745) (lf 8121032745)) (node (lf 3375445) (lf 118760409858116) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109960357789828) (lf 136348502523944) (lf 1044942878038360132) (lf 109960357789828)) (node (lf 16040452267) (lf 8633913990591875072044) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 9150621008329054142554) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 1103509466014089296) (lf 2023669) (lf 2023669))) (node (node (lf 936845489248239752) (lf 981901273039798283) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 34638576115739) (lf 1035933474257109044) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901717) (lf 1130507969470382092) (lf 8120901717) (lf 8120901717)) (node (lf 2007277) (lf 7969786148149640167432) (lf 2007277) (lf 2007277))) (node (node (lf 4228112407) (lf 8265042150715703230492) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1053942375477182518) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 16846094424) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 792716002487304214) (lf 3375405) (lf 3375405))) (node (node (lf 10920940892388331913224) (lf 1053947873035026472) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1044953874296242312) (lf 8634085138372831739968) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 109412288176133265261609002) (lf 138001058758704) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440993) (lf 8560036937906308562980) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 8560262117887677497380) (lf 1138823)) (node (lf 8633913990596238000266) (lf 14227767336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 119860189937736) (lf 129207314768067) (lf 129207314768067)) (node (lf 893005) (lf 134704134553680) (lf 893005) (lf 893005))) (node (node (lf 112711552868493) (lf 11543830572) (lf 7969930296323065118788) (lf 112711552868493)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 137998105485324) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 7969624018563054534664) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 15033171979) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 14227767348) (lf 12953559197) (lf 12953559197)) (node (lf 50033349713947) (lf 1103478675795738646) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 972852292208869384) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 9150485882748046737466) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 1103492970386636836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244351) (lf 107763145932836) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 8560226090190170095654) (lf 4630618117)) (node (lf 97318390243469) (lf 15435874344) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 8486511192379956658252) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407344877742) (lf 134703328313412) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1187979) (lf 981884780365135883) (lf 1187979) (lf 1187979)) (node (lf 65425170161703) (lf 1116987273641754668) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569875) (lf 134702523547656) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988130267224) (lf 118756383326216) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85232590957989897477251082) (lf 16643981323) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299327662) (lf 7084387493895012302902) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321435) (lf 1130511268944838682) (lf 15101321435) (lf 15101321435)) (node (lf 3293455) (lf 12349177868) (lf 3293455) (lf 3293455))) (node (node (lf 94569074278532) (lf 128649974415400) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 1008908577824047162) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032807) (lf 1130511269750145062) (lf 8121032807) (lf 8121032807)) (node (lf 3408201) (lf 1507398) (lf 3408201) (lf 3408201)))) (node (node (node (lf 581639) (lf 1116978478555529244) (lf 8560262124484747264048) (lf 581639)) (node (lf 3154468903) (lf 11543150636) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 14227898452) (lf 1695823) (lf 1695823)) (node (lf 1657384043480219696) (lf 134705744511046) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1140957193) (lf 954873077803057163) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 954865381221548084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254830153938) (lf 1103512759717183496) (lf 135254830153938) (lf 135254830153938)) (node (lf 1007675) (lf 7674593206973476683784) (lf 1007675) (lf 1007675))) (node (node (lf 19059154970) (lf 7084387479601361141788) (lf 19059154970) (lf 19059154970)) (node (lf 869299194305118384) (lf 8486457137089800208438) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345490641) (lf 1507451) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 936849886958714892) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 1008908577555300392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013061) (lf 918839883811356736) (lf 119311039013061) (lf 119311039013061)) (node (lf 136355080093896) (lf 1130511270018580522) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490133) (lf 15570108486) (lf 3490133) (lf 3490133)))) (node (node (node (lf 221195) (lf 1138728) (lf 122058139484230) (lf 221195)) (node (lf 8781505959783715651750) (lf 8043645201829859950636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065200842) (lf 136354072559706) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007219) (lf 1103509466550960216) (lf 2007219) (lf 2007219))) (node (node (lf 1237139) (lf 1117009263874179083) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957909018) (lf 954873077803057204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120901705) (lf 1103492968776024076) (lf 8120901705) (lf 8120901705)) (node (lf 17249018081) (lf 882806691161735176) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095707) (lf 116558702215196) (lf 12819095707) (lf 12819095707)) (node (lf 1017928978064244931) (lf 126456051843126) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1053968771877191842) (lf 15570264168) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3522861) (lf 972859988790263830) (lf 3522861) (lf 3522861))) (node (node (lf 90068884478223274941366282) (lf 954873077803057192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 12885721152) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307900334251) (lf 1130511270421233712) (lf 130307900334251) (lf 130307900334251)) (node (lf 3375461) (lf 7969759141945038684196) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p35853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8e3b1883d0ee145768ae8764a36301748cf51af8e6e20ec39651798dca2f3268dc47322f11c66235846f1ca91c5e3de80bd0e321d02384c7610ece1c2438b87230f76346a388c7110e7602f28d6c6511bcd46ae05e87370e761c2438887230f72346e68d806ea35302f41d6873b234f20ac3dc51a580ba017c6e151a384ba19446e58e59233e11bc3b387170f760ec28d0c1890441467e0c781c8a33b16748ce5179810a1b8c3709178a33b0dc41d9519b80ba1b9437081c722d606246ec82750441348e2378e0282b7021c0ad40f981f203ec8c08d38827b360c09e8d231ac143e602390f8a32f19447115195808a01c28c2c08b08e6036a691d18922f609e403286e50dc61b84164834703ae032406b818702fe00c40cb842b1ab6354c6b88d23044a089c675515d90561cea09ed18f027937de05e873b0e221d1409147838e2e1e0a69dc17102ea34ba68dc0070759344e03f80811a7104f613c86ef0dd61b9409e8343068e0b241b4474390761d0a09ecd4d1ab6360c13c8085232a04f4689817f030e035c37786ed049601941128d1b010a1b8c37086511c46348c8bc8e1c9a370b240eb4d1384f201940eb82c91bb504f637786ed04f202148ca824b1b061b8c370801b0062465c68d80c301ae05bc0c380ad015210ac216815d1aa600b48c0801b0dde1bb413c9195049601940408d131a9a37dc69d8e0d1c0e03ec238851d0be610248c2813c9bef07b41128d2300e23342691c6e30dc217cc5568d331a4314746bd4d1b84f201943728347059245740388d951bee07b46614d138dde1bb413c919504961b94689834705920b5c6914d13805a460401886e30dc2035c0c381830856348468d8d131a5234bc11285f30a3a2ab28cbc6ef0dda09e404291950496360c8cb82c9135a466c8cc8ddaa2bb1bbc37586e5018645728cdc6e11485466637281fb13d1465e0188279010a465437286e30dc20d1c06b842b1aa635c437085f31485465637286e1033e08828c9c6e506aa0b2419f519184b2017437280bd0f021cec1a48711067e1d9415c81c6a2fb45f43b0518f809a46360cb81bca22f0a3488b81c6a31720ec3b051898dde1bb437286e1049e094c0448275230f066411050ef885a1b8c22584471cca394c73e805f08c60db41db87511d0a11e42a6854f21dd1f2641d87b48ea3118c02f8175017a1cec389c7110f720eaa386c83d0e71002609e874f0ea21c3438987390f9202f40048404a30b1d4440c87c8a2bf1bbc37586e522bd055e0438156a2cf1a34340806300ca0b848b3518381d601c28c0c17f22ad45fe07f8128a2fb20ec391517b8dca1b848b7c08922dd45e62238426a207022c88151778d161a040c3818309d145d602180709023210c4085173859604a28b8c767017a1c5c39f415b8dca1b8c0ad516f84ea08720dcc1b9003607028b6c08702b545ae0c781c682b7041c0ad4781851a02f43c0883b0e6d45a62368e64a2cf1b9406780d1068d459606180c5068d458e0cb81d680ef018403b5161899e046240fc65d0e3b1c7440f515f818a03c48aec36906850f8e02483e2907f20fc374515b81e20a5a8acc48108ad455e37286e322ab021c0ad43418d161a04272433f8682035419f51538d420e542685141a2821e4a8a8c6a10a0e1b520d0c1a103461a528a7c31f22511af626287df0d7a1c7e38f8836a29b027422e514b826e057a8a4c82f0f0f210c3c3514785020d2a3c4c6e90aae1e2442051458d5e1a7c38082e70da9450e88280328f4b01340dd47218e421e941a64791909a1e423c4c8430fe91c6e3c4834d0e361ea28a0c84d0f0944fe15a91078dd2441c3c4513d8d2e1af289dc7570fb720cc3ed474b8e3e1d2a89cc051037544de367856aa26b1f5c3f2c84d0fc944ce372830f06220ab410d51318eae44be4198788a25b00b4017857ea257069c13b821aa25302740b651278d1219ec86f512584ea0862891c27304354166314841708ad129e2a9883110661fda24ec49d018e129a7b2cf6504564162890c30f222a02240cc82750435447e03080f100e1313e07f8114988b31142dc85c9189d311662485bf1889447688e8f2707823c7a88ec3d51e520f1478e511b822a00b40de51198dfe17a288bc76110761e02189c6e506320c4a88ac6e50625444e06180c70a99444635686d6a21f0c7437e43d587aa0efc790510d819a034c019510b8d32163c884c6e91006441e4198844a20b066c0ce8694a20711e421551018d5a1b4287fc47d01b543f635586d6a1f701840384b93950a0c645c950f980c20fb403a50f78c5a1bf287ac475094943ce37086e5179d43c603080f100e943be1d5848d0f6a20ec3ea50ed84e21912273c4e70d0a1382875c55f0df93366668851d19b143a6045837521d10f8e03080f307c601ca874c44308e6108a873c6e90696210442187a6a1cb18b4345867d21c70c8437e50e18d1619f486fc31f0df9437636e83ff0c32148629090db8dd21f9486cc84d107d435e0cf8218a1ab1a5c35d858921a720bc400c8431001434611690cf8dd21dec4108846a19b1b741ff8526a197124c24d80daa193043c0aa50c78d2e1a9c35e50c5896612d401950c38c420a1c32f50c18dbe0a9419282fc83bf067c13981dea17f187c21d50bd850e188411650bb838a07d235cc6970d713106243848b1881) (ReplayFast.packedGroup 6 0x34cc92c8d52a3a7474c68e525982de0be492c8771107a1ce491680bca4b31b84372820105062792923c285050e27ea38cc7191cca11a473948299a3638ca3a3d24b04b6377215dc0d701aa1b8432182ba88e311b471842bb8e8e060c15d846b88d6099c1348dba88d737541328e3c8577360c92c8747030620a492682bb1b9e38e46a3846b1bd60be4238846f1cb911c62358deb031e49346a3807f02de035c06480590dc61b8405e87390e7620f441587710f7208142f98e6d085639741b583750b3a491c726446ba49a351c03f816f01ae035406480590dc61b843728221006206240cc842b1b5239b40f1846b22e2167472e42bba40a11c492c816f00b201fc05e873b0e7a20ac40c87b90fe20aec92d8d710a3a14f292ec6e31bca147463c525b81ae035406480590dc61b84372842b00620dac1ba82211bbe36cc2f88de0857711c492c816f00b201fc05e873d10321e8439d882b0f721d1c0c180d701921b8c37082bb08560dac1ba923d80b235446b68d690be3167492342bb82de1b8c37082bb247a38ca15dc6e30db21b8437282f9177a0cb45e7851d0a3617c42f68dc7194a0afc15d8826a47f1b8c37086e5247e359292cc747030620a492680d50dc61b8437280e501be039c6998d651af6360c6ad8ce71aea48ac68d8d53247f35c417c85f30a3a2ee28b8d17103911d1e3a38d16a47b14742f98c7c90531d1c0c28d168e8f1a34340811f1aa220a419182e50e8d48b62378d6c8e8f099415e922d0e8e4934699522da49a34cc0f181e7057a1b946ad923f05f22d1a414c8291ac9468606a8642905320a46bd8d51249a34cc91691a1249a34cc03f816f01ae03543708d6106aa356c072923d1ab611c48ed91991aa548b606180d503ce35849168d5a9053061c6b24675908620a433a51a19aa2035c06a86e10dca0cfc15c874704ce48f23a3c05901f605bc8d087670fe61d1c0915257831e0be411181fca4831b8c3729241064a2ef292ac6e317e1494e06b80d523b949462c88646a49f37c48ff8db0a49b06040ad9200a497098412b8dfaa49309a46f8516381aa033c8b15247877a0eb2922c59103b10cae195924386920a6a8d0c0d501921b84372916b038e46846a9516988e245a2920c6e316d548fe6a991ff1a9948f63218d82a477030c06a829a9b231b843728d911bb2461e0449186a46f48dc6a451ff833247fa91cc0d9094948de17c8df08f6720ac3d952358332093a919c26b1b6548c607f9172a45f0d9417947a38f461ef2916c355053548ae04286e10dca08dc10e522984e2190a8d7d1af017908ee026823b033206da913cdd905f237ea912c089241d4846908834ea3ff1b843728089046a087a6bbd1ff1aed488e3938730a4430be40fe521f80ca47f290ec26f0685486e04081fca4330a0c1a7521784d60882907c6e10dca483a3cac8430f29485602881bca427030c14d518d80a246328fac06123e91cd63d187348eeb1dd43f98732a42320c43d4520f833e09cc1104d3f877a34fa38ac77500261fcc38a520d84da075a905c6bb24131ba441788431081481e3c5876d90421db2902cd332407056c080915703024806340868b09d147fe68b812b195d1af634b84ab09ee1af238fc71f0fbd47f61369162a3f70bbc1b151f9805a00640de47e790861f9a3c9c28b06951c863908792906320cc41847d990861f628fbc69d05460ad28fac0f1232947ce8cf91f18b2218f28cbc2a3056545de04386e10dca45da8c8c17f068d45de10f821d005a03548ab50f98b7643520adc17d02b538b6370827d1b2b11dc32141c1935a0a048bb813d1b0607046dc81e103ce07a46ca8cc31c5a43e48afc0c322bd43e687c9196a2ef070413e9177135a36e40f081e71b2a330c023919099b3336465551778dca09f48bb834705ae1a0434584e90dc247be23e8642a3db11dc06d51e984ae09646d9417988fa153207cc05b1bd603e40bc812283830a040e091e9239947ae8f18346a3d309f48f386810dca1a2c6a882c9068e061c27451e78dca060c1658346a3c309f48eec6e10c8547460809180838307048dd827d008a464603086e100e2031c32141c1a3ba46ec8bd91bf038200648c08d131aa646440f38caea2e7018c0c19172838345ec8f091811a2646ec8df91dd1aa646440e091d0a3cb1b8431f519184fa1b840c791df232147868dd827d0dc247848f1c0d70c85478601691bb04fa46fc8ee825900ba1b843728343069206dc8e888670f02477e22f8642a3bb46ec13e86e502de0d1c16591bd239f04048ab51bda37a345a8ddc281239d1c3605e870d0ee1362e6c591bb19e14666370818f2322466452151cfa39a360c09e86890d02473c65781e70b6a35b42ce8a3ea3b7022413a86e50dc208741108223031246428ecc6e30dc2109c8e0842d006e024a8ebc18f0b3a073a8aed15d22d547564158764a3a703ec6fb51d183c2079c6594d8b8456089c6c551cf80c2011403880f30ca235d2393c82b0e4d473609e8d50a3970ae46fb51c988de370a6fbc05b1bed471e4268792a38b16542ce8e60a387035c1a351c18dc61b84045842719fa111c72c51bf81ca32ba8dec1711a6546ee1128ceaa373371c2ce8e548e5f20f439750d99b96346c67648278cea1ba486c8826a36f18cc63e51b581de013405451b3810201740c7919f03fe)) (q (ReplayFast.packedGroup 6 0x16d437080970c96029c688c9910c66263a325cd0919da33f467583c30b3a078c8d542bf827645a403f8175064611ac02c80bd0e7620ac3dc873710761cb434086e10dc6498c34485b501161b946f08db30b3a2f3409b92951bce05bc239803724da024a0e6c08b00fe02d437186e10dca37c410e8221044600c40cc84291b6210b48778039012a34420c8c0bd0e7620ac3b29171039a064415f864b104d4aa6063829aa54f39cc34486810dca4a9a8ccc1e723314a9e2da91b917994a963288e06a54701648b581e71c3a0d5470352a188f64772941c46100b20dc4941529980b24a0e1e183ac9c4f45ac2328708827704ec6bd447186aa389a232c5910c7d04ee03f86e30dc205d428e813b0196036412a827104f609f413b846508e237747188e331bf6109c221842b01ca0dac8f8929e88e31194240813b04ee09ec138825501b2032c28e817508e201fc37186e12532109c68d844308560dac944929d00b21b8431e8591253e370c9418e02a53f0164236871125354a7607280df19e94a6e02c87b90eca0eb41de8dbf1bfe063c0f381c8a51305d403f805902de37646f08db31bbe037c01b846d03ce4a2294cc27704f609c412a80d900b237947038dc72507079c941528d81ca11b42cb925aa507063c370863d0b2207243b2882b0ee61e7c0fe82870651119609d827d04aa0364065851d0dc61b842328e311c6638dc3a8c42b06d62e9a232c13b04f609c412a80d9019614740ba807f0dc61b843a8928308560dac1ba91f108c94a261de87278e4e02f2232c17500fe11946e58e0b1cb2391c0f380e508da4a161de91aa88cb05d403f805901ce11945d38dc31c06063c0f39170a50701643708e691c0e371c0738465031e079c8f8917082771b84321813b0a3a1a04345847b250a13a209dc6e11b2a04ea414c6e10dca02241108023250504ee37092890ea20984946851d02ea11c403f80590dc249cc73480fb01ce119405e87390e7620f4415874f0ee21ee409d92991cd2119406680d3018e39541e19245105207f23a8c51d0dc61b846b88751011611ec012842aa51b1b846ca928ca5071bbc37686e10dca022410e822101b60664941528d80c611c4370875104c24a2428e817500fe01643708e6901ce119405e873b10561ee494692998c8e164472a929788ca4a5602c929387860ec2946c07f0a3a39a4073817500b2119405e873b10561ee439c883d0ee21d3c03180cd018e39541e1924503fa20a409d9253801e0eaa922c059031200440c783ad248a371a414c15d0dda088c41480a9015e013c22b48298dda1b9422c8d03011e2eaa3a8c51d1ae24a044148de088e335ec09b813900fe0164929875109024a3412a827104fa09dc15d8ddd08e237ec06f8037044e46bc048529188ee4772947c02501b51d46929807f0dc61bb43709263011611ec213842b06d60dd422e808d251a095413e82bb0ea238c2946c6e12512498a945c2250381498e28e8d70a4a7147437186e10dca0be49298023003e009406880d30442498a944c47b0c854a16719827d25094a1e13e8642a50b479c70e52538a3a0be49298de125023952941c0ef04a54a0637280890dc209dc11080310dc611ec215525385f220a6414923f1aa5493612a8642a47f11dc6b4c6e11a9b09dc32148298a3a02d437186ed0dc21b946b8808b08f6109c215803106d60dd422e808d10522e9c0b7827704412e9e03f875181ce0f0c3a848298dc21b9412a825b01b608840768dd88e4f1cec393806e816b02d490247a59a16346c73a47159a22346c73e42bb9c7238dc67b851d105105be6f58cf11bce147468d8de4816b05bc07282bb1ab649c40b780df19ce039c6ba8d1b1ae20aec9128d5324a6360c2f986e30dc21b946b280b505f20dbc5dc8d6907fa11445d340b582de037c67380e71aea346c6b882bb244a354c9298d830be603946ad80b5249a344c6b2923f05f235ec0c28d1701f61c546a68197047e1e9238ac0590072063438a8204a4ff0be40a0527da326376a93dce3124f31b8c372927785f22ef23a0c741017949d617c86e10dca497a939cd2f0a3a34a271ed2491c7905be0b78d6c9c7b37741318e3c9a7f10ac93383751c5d05be0b78d3f057649c68c98d6082df05bc6b2526f899e145a936c42d084d49969128d5282df0aec9128d5324a6481492682bb244a344c932816f00b2492405e8739107a1dc417c926f03fa088c936526fa4a6481417c924d05764894689926502de016492480bd0e7a20643d08d3f018603540678189244a49240eb82b924860c9a936cd3f24d7030c06a8296a4d3077414982b906920c9a205c5f3081549261309248a40314e490052678e7620ac3dc836b006201641de924507594996929846f1b05498e2158de4a4c3464c713525f8be62f3a201c26105f2003c00881410806081269fcd5b01ae035437086431a7d496e0f983c9235701648d552598e2e0ec269fc2bb027a359469f82bb244a04f492686ef0dd61b946998d5306ca0be45ca4d3f9a7e360a8b1c3ab077a394a69fc059249a0aec09e92250e8e3594689816f01ae032437186e124b2354c2f9922d017a1cec41587b922c635142158d4106d60dd469f83aaa2c70be492682bb244a344c0b78059017a1cf440c87a1065a0ae491286ef0dda1b948b18d4d0496089453d52599a26) (q (ReplayFast.packedGroup 6 0x17c4032873d10321e8405a826d057e39d432492990b22077415c832c8c9309b404586e30dc20dac21580c7248517c67428e5d08de01646e7859d076116660f38e0c8a371b8c72e83bd078639348748e7488e3164c5e543fd8b3a2f2a194c26b2455025e04b8d7a85ef373c930813c857702d4372826f08e20d0a0c8c59d076504ee877809107fa03e609a8012812f04ec05a9263012e03e417b819101be039c15d82790c9604f20c8c0970276498c07c82f71b06098c045916902ea01fc02c86e30dc202f439b883b0e5a064409e8dfb0ca238dc5d382ba85f7089c3a24191827645a403f8175012e498c07c82f71b06098c02c80bd0e7620ac3dc80b504da0afc0c883290dc21b945e78d6d0c664a520c8c0b504da0afc03f817504c6146c17d8191065338dc8c98e22832335b41e181910b36166433c86810db21bac37086330c9230bc41386970d36328c64e8c652326144c36a42f782ea01fc17c85f104da0bdc04586e30dc217c406c842b06ea0dac018826d04c207e48b480590dde1bb437280bd1b161cec39e882b10321ee43d08db1065a0ca467a8d1b049e29ec6ff8db9050e380a6ffc2b900ca16440ed4db980b20eb414383bd1bfd17c62f886e500d227a22f8c26100ca07e437086e3011645a405a80590dde1bb437280bd0e761cf441588190f721e842f88d8b065236c467a8d1b21d211cc127842701b629ec24b82871bfe2e841de8e0299eb1b9467a8e0a9b631b843728bcf22d2016431986512526380a6c5d16904c2016405e873d10321e843728e13065233d614589e8974f089c2398745a4da43ba2f8d16900b202f439e88190f420cb419482b90692019437786ed053603b48fe82510529064602c80bd0e7620ac3dc929681f3025c931813b01f21d142f880e501be039c15d826f032117c609d9263012e03e43a28d8301161b8c37080d908560dd41b5825522d205d403f8059017a1cec41587b90be209bc5d3929f0b3a47322f8c13b1b0601647188dbb0be238ba3a2c08b0dc61b8406c842b06ea0dac12a86810d1216d48b4817500fe016437282f90e8a02f406f80e723821c545e6859d21b11d1634086890b6a1b8437292ab0e7620ac3dc916900b2458c73240f9a4c602d407c80e501ce0644325c2bf1ae903e604b813b01f2360c13186e10dc6498c045916902ea01fc02c80bd0e7620ac3b28745174e33d432590e908e610ac1b5929b1a2316746a84cf5a2d201fc0ba8d8304c6016405e873b10561ee467a859d252d33d68e68dba974f38c46e191991c051d1609d916900fe05d404b80f91b06098c02c80bd0e7620ac3b29263016a0afc5d3807f02ea098c02c80bd0e8a1d4264fce3106860d5470d4ba78c9639623a2c7451ad91d4605a86e5039b36ec0e683428e8b1cec41587b90b3a4a52388c2b9068d0afe04586e30dc20afa325c263016a01643728dcb1c6e063c2ce83470572073a07cc13b0d021b8493186890b6a025c0ba807f0dca0be495580f901be039c38a40f99baa098434086890b6a45a402c80bd0e7a20643d080f8857f11cc07a928f085503e63728bcd065a07144f44097816a1a04372868b012e03e49128ddd04f205be1a382d709d103e609d80971b06498c045916902ea01fc37186e101f205bc06c825504ea09ac2158e311b7637ec1ba859d01ca079c9428e2e82df03e409d8d8324c602d43728db102de11ac12e8267068636dc0e6c3551b7105be37186e101161b941108031085210b421584730332087411186810d1216d48b4817500fe016405e873710761cb4877864b08961d4207cc09724c604ec8b4817500fe01646f88db31bba099c0b78db10e2203e20b7c13b1be236cc13380971bba3784931808b0dc61b8406c826f08560dac1ba8ba7251103e63a280b50dca0d1c15c80f91a3a479c6ed4097a4c6022c09d916902ea01fc02c86ef0dc61bb437081cd01b20954213842b085a00c400e836b06ea025c912826d1bc2377c6ec8ba7007603940b780bd011a1cdc127883b0e5a02540dd8d8a812f498c04586e30dc2073406c842b0062095406886e5057e09ac10f809705ef03940738191a53a346c7054097844604ec34086e10dc6498c34485b5011610ac1ba802f084e146c8b4817500fe02d402c868b017a1cdc39e883b10321c8c3d0832b0ea2120468d8097065a0ae409484e8812f01fc02c80bd0e6e20ec39686e101161b8c213842d0db204dc17b809723b233b464f8cf50b3a079c0c847518dda1b84372845d014e4ab43708d10865701646ea8e651c26394c0f3803b077a01ba15fd26301161b8c37081cd01b210ac1b58255027637846f88ba7057e037c0b741cda4c6022c09d916902ea01fc02c86e30dc236c40e68065244a378492480bd065643a42398ddf24ce10aa195d2252492022c37186e11bce0cac0638750a4874894924924306510cae9128de722d201fc0ba8059249202f439e88190f421cec41587b91be24a542c8832b0ca23762195c06503ba0ae41954db1811602d437086e501ba039406f80e702de088401180db08e6382c9158d08839b04ec191846b0d021b8437192630d1216d4045916902ea01fc02c86e5017a1cdc41d872d039a0afc10e822100620664215842908e636c4956c13725572f3c3198bcca1df00dc04a4db1885a088c02c80bd0e6e20ec39686810d12) (ReplayFast.packedGroup 6 0x9b406d45f1812e11e42f84d8b8d121a0437086e50a3616d46b88d831aa217cc1fe4ba79aa60ca46734a719a120ca46f345f1826a039c06f80e5012e11d438a8e691c16342419492751bcd04d609a8d6c83271b842338ba71cc904d609a8097032611e42f886e108de118c6c18ba70e0f022c37186e108f210ac1ba836b005e009405a854d084e0be40fc83230dde1bac37686e50a361c1c68d855b092a093c1b28d5b0ec229c41438b848ec30f1c1de8e4a8e0f098403f80b500b2372c7058e47031e079c01d83bd00de1c8c41d87070ec2004c8b580fb057204a469641358dc6025c05a819308f215342a7808b0dc210ac1ba836b084e10b42f8826102e601fc02c80bd0e6e1cec41d882b0e5a1f543dc8d8b1c8200ec09a8dc30e16380c6ff91c1044e02526ffc3cf09191c2e04586e30dc210ac1ba8025084e1bb413682bf01b603b422e41358326022c37186e1012e11e42158375016a1534213842d06d617c4130807f02e6016405e873710761f5439d882b0f72362c720803b0e7220f4385872d0a9e063c17b80131a4e04d426c91d91cb60f5c2464d8b80b219241d583c7077a392c2ad8e468327064c1b98d6c994b146c38c437388d235c20c9c5f103260dcc93a8e5486e7064c04b827f1cca0dcc650c6e1174d209e13691dc86e7025c13f85f104c201fc0b986e11b86063c73283730bdb18f42cdc0590b2245c40f38e0286e709c41b942f782e601fc17b437384fe4774732427f88fa39920c9c5f104c201fc0b98059017a1cec41587b90e7220f417c80970a7202d437186d904fe49d465281930a9a14841b983aa8a430f1c1e18e6b0ab639a21b9c77100fe00441b982050bda14820c9c5f104c201fc0b98059017a1ce441e877104fe49d40c980650e7620ac3dc82f9012e036423a8e69078649140fe8223254a147e06380d9052d064e13f86310be2098403f817300b202f439c883d0f8a1dc43a782f90d121a042da8193032b46e48bc41938c621a0434485b505f209840b9807f0db21b84372851f080617cc203820517960804313818f032a064c2cd8ca1104d09fe04b86e104fe362c739847d174d362e2f8826100fe05cc02c80bd0e7620ac3dc8739107a1dc43a78097016a1b8c2018e2f01b209ec2a683ab078e0f0c6c5427f9bfe17c417c86e504fe371c70381e713d109fe2f8826100fe05cc02c80bd0e7620ac3dc8739107a1dc43a781f90646025c37084030c921c546df827f23e20eca717c5f104c201fc0b98059017a1cec41587b90e7220f43b8874f012e100c3248dbe9bff025c3708dff1ce611f49144dff8be2098403f817300b202f439d882b0f721ce441e87710e9e025c05a86e30806192438a8dbf0a9a09c473e83ab0ab637361e38e809b7f02d402c86e30dc21c542a683ab07660f1c2c886471b1739f42ad8e808e2b11d423e8e7c8c9301646e645f182e6025c03f86e30dc21b94324808b08f2109c215842d00620dd42f88d53241e4a04110821f04d6088c6b6846f08c6394c38a832b0076488c04a45f18dc611e404586e108560dd41b580310646016437285f1241e4a04110846b04d602f439b873b107620ac39187b9247a0caa2f8c6e308f2022c370842b06d601646f085f10f7220ac39d80bd04aa4a849244649812e192438c8d8b04d205cc04b807f00b202f439d882b0f7236fc9128de51bc237a6912805906e237a42f8c0b500b21b8c2a683ab078e0f0c2f84de988ea379c6e6c3c3075536fe6c5826902e6025c6d880f91ada09a403f817300b202f439d882b0eca1ee409d8dc72372381c0f381c900220eca09dc07f00b202f439d882b0f7202d43718371027636dc0c880d90a9a0eac1e383c319d737342ad8dca8323022439b883b0e46016437086e50442006c01681991b0e00e40f6806f078e0ef46e691611b7d04ee1b88059017a1cec41587b9032103e6044807f00b202f437086e504d647fc194821d0442088c0c480f91caa1ce441e870b0e6e20ec396807f00b2367467e8039027503e603f8059017a1ce441e870b0e6e20ec3968ceb007236e46e38ced06e203e26dcc0590b3a078c8b84ceb8e7220f4385873710761cb403f80591b4233ac1b8803701f303e40484db184d201fc0b98059017a1cec41587b91bca36cc6f080592339362e04b86491ce61c646f88089241e0c8c235817300fe016405e873b10561ee47328cf5816a1b8c1b88cf5078e0f0c7408e7d08ea156c2a64cf580b20eaa651c73b10561d946f88089241e3754191846b016a016437086e5249e09ac0f1818b0442071c011802d05720af40948d308c931b8423e8649174f09ec32146498b321d1432487a58f4a39546f08461247e39623d2c46908c6379491f8e688e8b096c1328db68c93166423e817300fe016437080bd0e7620ac3dc87650c92378433c827724a119e602c86e10dca370c6f08e03011209dc11081e703120722324c6e3016a11f42a680590dc235c41b883b3075616441e383c30c8e09dc2f8cde70ab637a22ccc47d0a371b8491442f781f60af46fb42bb9d0a0bdc131846f00fe01640c782bb0b3a16648b8432d8a3601fc0b982f90659146e06f80e70f490cb674282630dc21b8c72e846f0116016405e873710761cb41968e0d0ca239d468d847305f6342a196c51b1d0a3974237826300b202f439d882b0f72)))) (q (q (ReplayFast.packedGroup 6 0x1ce441e874f0126362c17c8d9da4a605026c5c07f02e6016405e873b10561ee46518db10b3a47fc8d5928303c63682688c6e30d121a043708e650b6a46dc63c4c9f80b202f439b883b0e4601bc0029170827304e464f8e3099d7102c2028ddd08620ca467b4c9f827224ea4f1c53d1b9d24ee04986e30dca370c5de82f91bc247fc6ce81e314551ef66f08329043a33f411180948f77099406380cd00fe10b421784311c8233f4194804f1bc2495c056473582e601fc02c8007080601bc6f081e323fe367209cc07f00b2118c1e181390a3611ac3dd8e3902ea1cd23ddc1390a3611ac1e1846300fe01640b98735817a1cec41587b904090dae6d9832919d908161d583b106d60dc472991b91ce504e61e1846300fe016409c8e391b7605d41028d8308d6167492c420581b2118c049807f00b21b8423d8e3306e20814210c465250508163db87b9107a20ac3e2873b080a02f4218825f19ee0ca46ee413988c601fc02c8173027211ac05e873b10561ee439c883d0e9e05cc1e18463012601fc02c83ab0762003c0a082f91a22328a09cc47b02e6036406683c308c601fc02c86e10dca04d405e826104ca35c46d98371065208741d58ced04461ef4218873521dd04d602c873b10561ee404b83aa81f30be46a9409786e235c2049c0b50dca025c09a809301ba039406f80e71aca356c673826f068602146ba835508ea327a049cd6d01f204d40498139194204f46b241cd800e0eaa09cc1cd012603e404b807f00b21a2434086e5040a360c2da846f0ea219243dc882b0e7602f409c8d5b1aa216740f389e284ab1b84926420581f204d48ee827d1ac9073604980f9026a07346508e1d1b0507361e1846301261b8c04b80b501f215342a7813500fe01640998d830c92073409c80bd040a10820e6c6810d1216d472541338786118c02c91dd04aa09f413b8ddd1b7637ec0c781e702660eac1b583711ca638ca099c6e10f761fcc3b391f10391024e3718097016a03e42a6813500fe016434086e50d16024c385826d0266209c6c187190c96098c5ce80bd127638cc0e68e68927717cc49d4b9d82621b948de8d6512cb0b5c1a3493b86e209b403280b500b21bac39c873b107a20ac3e287b9080e0eac1d9842d076a0ef42c881d9003600a40188dff01ea15ac7238503073d192e91286e30a9a1a04372868b1bce37740e6c55b068e0b5c2724133812602d407c870b1ae2016407c80970dc602d42a6854f012609b41e191dd1b06118c240807f0dd61b84372837107561ed43dc883b10561f5439d848d08620ffc09980bd02722e74284856a82674894370826319e224ec0768dfe812704d405a81cd012635c46b2826f0c95024e07c851b1b0611bc03f80b5039a33ac02c80970ea21ee4415873b017a04cc09c87b510761cb409886ef0dc21b941fd8d8b174e023401b809307fe05b44b2475188de1b8c05a854d00b21d441b583711ca646e429083b09ca71b8c370842b811610aa675c6e504aa098c133846b068636cc6e58355011203d464fd16701b51d4623786e3016a153402c83ab07660f1c2ce8cea839b03e428d8d831a22016407c80970dc602d42a6854f026a146c6c183c30ea2108423786810d1216d403f81cd22f1108623786e30dc21cdc39d883b10561f543dc848d07560ec4216836b084246e23a8c3c3026a03e428d8d8308de1b8c04b80b50a9a153c03f805906e20eac3da87b9107620ac3ea873b091a0ffc87981cd827202f412a82670ea103e604b847d1b0603e42f881cd0ca2380a0e6c0b501b21b9409a8c9f01f304d404b847d1b0611d4344868101f238dc0e68e0b027a372c2da859d03ce28fa0e6c0b501b21b9409a809708ea03e471b834306aa388a07cc135012e11f46c181cd01f2387609e87138ca237ea07cc09708fa11d40e68d8301f2098c1e1847908be01fc02c86e10dca1c442f98205017a04e45e7471180b2381c6e391b903ce468a102c73b10561ee4100c3c300b21c420e6c135012e11e40e682011c66464c70e42019ca6073404b847d1b0603e413183c308be031c06c80d300fe01641b885f3040207640c482050e261dca100c59125061edc14b883d04461dc41004e53812e11e46b8845f00fe025c23e8d8301f2098c02c81391c9b02f439d882b0f720f0c388c3710755073609a809701f211e406c80b50dca1c440e68e3306860d5470e41cd812e11f434086890b6a04d46c180d9016a1b8437285f3179616740e64711826a025c23e8d8301f2098c23c845f01b201fc05a80590dca04e405e873b10561ee43b28751031e167494181cf0e2238ca07cc09708fa04d407c8e4d244a04f46ee4e4d812e11f423a80f91b0611e422f86890d0216d40ca813b0272392e8bc859d0ca236da09dc64902764a92324c25d04ce36da0cad1ad1bb103e609a80f9244a49f46ee40f9812e11f46c1847908ea1a2434085b501f206545d386ed011a10c422c86e5175503e609a845f01b201fc05a86e5027204dc725864901f20ca46ee834306aa376a07cc09708fa360c23c845f19e203e46764e4b812e11f46c1847908be37946e380f984ce03e2324c03706e210c4049873110561ee43244135826a35b2717c2bd168717cc5a145f188ea396209ac13501be039c673808501ca356c5d382f901ba02d42f88dff1b16346c6ba4dff80ca) (ReplayFast.packedGroup 6 0x11f421080bb02ea1eec6e78e0d06860d1c0f38349057212347138dea891b036406686e10dca088410e81890446445a210c007084207e424691e904be36da246c421016a0364372848d068e0ae41a1847b00fe016405e873b10561d9429e92a31b8d14f603f80591c99108637280d9091a11ec06683c3000e01fc02c86e10a7a08840cc864b0e1609646e38d87007207b4037872310761ed4210470b81b2001c02c8db71c0e36441b8803903c601bc391883b0f6a0eaa325c6e101b2033437283c3016a0d0c1a4853d043a088c23d8059017a1cec41587b90eca17c48f287810b22079c9418dc68be302d406c86e5068e0ae40668db71b22078c8cd453d8dc237646d9825903ce119464f452185f22772246c47b01b203341e1800700fe016437086e50a4212341108199001e36ec6fd8d9704b2079c01c8726801f0f0c003807f00b21d14007452188f60364003807f00b21b8492585f10179123623d82bb800e01fc02c8dd91bba096c007c1350179001e05a8007001e35b415d845f04da11a424682bf194912363858e688577117c23184610e163952007c00704da02d43b0800f1ad903e623b8e58801f03e4003826d244a01fc05a86e5001e0c8c1a382b905ae123428d8d830a7a03ec90082bb0c96098c6fb448d801e001c05a826d0dca0d1c16b80f9244a024c03f80590a42360c90082bb08ea11e46f38e6904c6123229ec00f000e02d413686e5068e0b5c07c9225012601fc02c8d2d1a3a0afc1318d29091b02f4205848d0e711486340868b0f79003e07c800704da4894049807f016a0164371871523ba38f405e87390e7620f441587c50f72243c29e800f065a1534385893b0a420dc42058dbe8a7b01fc02c8007244a09b438a91dd1c7a14f238ac0f9000e489403f8059104e244c71e80bd0e2a38dc23a8e388e2b1ce441e87c501f2244c0039225012601fc5cb832d08ea11e438a840b1cd1244e23e84771ce9209e07c8007244a024c4138e3d1225243e6ee8e371b060afc2058e32904f1b8c37284771c6e49dc6f340f9800e09b405a80f90ec305cc5ce40f981f249c400340f98ec203e4718400f8e7620ac3dc8739107a1f143a78007244a024c03f80b500b20cb438583ab1276003c93f432d812601fc7428deb065a102c73647618ec2001c136922500ca024c03f80590dc61b844138e3d017a1ce441e87c501f237746c1840b1c66022c69f40f9800e489404986e30dca03e45de48278ec2209c0034761800e49c43b0440b86e2102a15dc2bb1bd51ef623e84e88f4305cc71847618ec238c400392250ec2024c37186e50f791d863b08007012601fc02c83c30f4205cc0b887bb1b06349423c8e3306e233ac3e3882b0f72243a3d0c007244a1d8471e809300fe016405e89130e7220f43e287a11c72360c23c8e3306e233aa3d0c007244a1d8471e807f00b202f439e88190f421cec41587b90e7220f43b8874f1226031c136806501262e5c17c8141001e003494c81fd0b22088c9344b97a44a37ac23c893b8e7620ac3dc92251bd23792487c90f1c2d244e03f80590a7b02f439e88190fe214f2487c26d00ca0b3c0ee859107611d86003922501261b8c372847d0f761d843eace310f7b49dc6f047bb82e605d471c476188f6001c912807f00b21d8405e8d6504c2354a3b0c00704da1b842f8c465084f1cec41587b9012e4a62003c007027302d413786e506860d546b040078272024c003851b1c62360c3ea8dba800f001c09c8e371b76024c37186890d0211dc71885b504ff328c6c14139800e024c09c845f04fe146c6b686e308be02d42a6809302621b84372846f0e3239f40458427057e43a42ad849504d61d8491b8b9684ff09fc8b48e8508de344213fc45f0a3504e609c800704fe05cc03f80590a3611ac05e873b10561ee410287511ad9081637180b50a9a016473e8e650ab63734102427f81261b8c344868108ea11f438a85f10f7a372a09cc007012602d437186e5027209fc6e580f5177a243c48980db05f248ca13fc17300fe016409c851b08d609fc05e453d812614f213fc0930dc61a2434085b51a22328c13f4139827211ac49d817300fe016405e873d10321fc404986890d0216d44f180930dc61eec651c59d18f11eee0b9807f00b202f413fc0930dc61b9493b8ca2827303640b9800700fe016423d84771cd2372c72c837104ca02f439d882b0f720ecc3708464800f09fc0038dbb0272024c3dd851b1b0638c43eac6e30d121a043dec59d0b6a31e23ddc09300fe11f423c8e311b0638cc2ce8371250633ac39ac7b7091b20f43e24007800e09fe22f846308ce146c73240078272001c28d846b04fd0bde044826b01b509fe37180b50a3601fc0b98059017a1cec41587b904021ce441e87c50ee21d3c39b883b0faa1c8c2a6854f0dc2370c73282f71a4e136472d83d7091a10b413f8e550813022c213427f812601fc39a8431081633f41948de0840301641e18204800f05cc09c807f00b211f423c846b017a1cec41587b9000e370c1008dc6800f01fc0b98059017a1ce441e87c50ee21cdc41d872d08f2036406680930dc21b946c583c304fe39543dd8409080a17cc00387bc9b1701fc0b98059017a1ce441e87c50ee21d3c39b883b0e4611f423c80931b1639543dd87350809362e03f817300b202f439d882b0f72)) (q (ReplayFast.packedGroup 6 0xd2402c86e11bce0224907917b0442372c111818903ce096488b400d812604fc93d813f001a000c09a807f00b2003c0038097244a1d1c05e8739107a1f1439b883b0e5a024c37186e101f238dc6c1840b1c66022c68d847305f633da07cc0f9027f025c9128ddb012e48946ee8135001e001c3a380930dde1bac09f924106ca495209fd22500fe0ae416791d2801b000c09a807f00b2003c0038097244a1d1c05e8739107a1dc43a786e104f605bc0068e3708ee191c2c885a71c62496c71d400d84f6000c049807f0dc61b9417c88cb028204fc006815d03fa088c1138225252234246d28ca100a2031c054416f84f648943708de708ee191c2c885a71bc2496c6f740f9812649e204bc0971b86003c04980bb8dc6079c5154097826a01fc02c809708d602f439d882b0eca003c05d80f905f236ec6c181e70b3a467a07cc0930dc61b945de40bb8d02025c34485b501261b8c05d827f1b7502ee0498003012e04d403f805908d602f439e88190fe21cec41587b9001e02ec6ea8db301f21d444f140f981b2064205dc093000e000c04b80bb0d021a242da813508d602d407c816f1052031434086890b6a024c3718ca30126001c00180bb00fe016405e873b10561ee439c883d0f8a1cdc41d8723001e1b8c102832b1d0a43a49468e731d120dc41f081cc82df1b8c6518df081f3024c001809701761a0434485b5026a01fc02c846b017a1ce441e87c5001e1b8437280cd01b211d423980f9044205bc10e40f99be20cb42ce925c81771a0434485b50dc6372c6518e7c812f000c09a800700fe1b8404b80f90326492c1008195017636ea0cac07f00b202f439c883d0ee21d3c00180f9001e001c04986e30dca0be44658141027e00340ae81fd0446089c11281950dc217b2100c003026a01fc00381932496025c07c86e10176372a0c9c003026a025c07c8d691bc104d60b98d64812f025c09a80072496003c049807f00b21b8c37280bd0e7220f43a78771032636ec17c88cb028204fc006815d03fa088c1138225032b33b48da8d8683271cec415876508ee016437081e723e504d6007800301261b8c3728dcb032a38da04bc00f012601fc02c86e30dc2064c23b923f04aa37740b980bd026a1ce41da83bd107a377c3e290e9012e190c6b880c5039b101421684a08327003c00186e10dca372c6f38e3704ca022413b8221043a05cc0b7c18904460802007c003000e024c705800f02de380c09e8db71c261bbc37186890d021bb437086e50b3a16d463a8bb7144a078c0c981f90be607ec7038aab1a36093a0c9cdd904ea36420b7c00f0006001c7168e0a801f001c70180070276024c007922502dd04ee00180071c1611dc04986e30dca35a409d4003800e000c22f846308ce39940c991e11c06119c23184611cca024c37186e51b8638c472a81e7250214846a9419583ce1482099c1e72399000e0ca813300060732100c07f00b202f439d882b0eca024c0f38781038e0ae492041cd8ca239920cac0070006380a099c003016a1b94099827d068e06541648e1a832b001c70191e1016a1b9413e8347057201fc02c847d1b8639740f3825902ea476c05e915d1bc104ce00180930dc61b9409992250fa904ce00187a1000604cc0ca800700fe1b840e68dbb1ad2096405d8ddc839b01fc02c80030266096c05e8739107a1d3c0ca800701261b8431e81cd05f20504006859b1b8507360018133032a1b8431e859100fe016405e873b10561d940038678832b001c03f80590dc2036423e87bb1b8638c413281e7017a1cec415876508ca370c02c919f0cf104ce0038e028177063c2f64003800e024c37186890d02000c05d813d1b0616d43288ca31b6d02ee00180bb244a024c00381948177001c00180bb00fe01642358133017a05cc3898d8282671cec41587b90401003e34086890b6a1b8c6db8ca31c25000e05d86e1250e001c05d8ca1000605cc09940038786001c03f8059001e492c05e87370e721cec41d883d10561c8c3a787710f720aec00182f91b76079c0e6806e857701fc02c8007249602f439d882b0f721ce441e874f03f2024c9138d9c801f001c00782bb0e8a09646dd42bb801e02ec1e1807f00b21b8405e8135250209dc9288426826b01fc3708db303ce47c464f400f800e37ec6ec9281001d02ee04980070176489409a813d032b05bc3288d828007024c03f80590282000c006806f050a07f20b7c6e30dca04ee9138bbc826b02ec06c80b50dca11f409a87bb12ca34ea09ac47d0176036405a86810dca1a2c0b7847b000e01fc02c813b249602f41e18134827711ec05d922507860aea05dc3c30902001c04986e30d121a0437080bb0b6a065409d817302ea360c3288dfb1b6e3834210859d08f231d42f987108843036402c8db71b2217c42ce81e30e1104ee00380bb032a036403f80b500b21b9405e813b0e7620ac3b28421068e360c15c91d72399108600380bb032a04ec1e18007032a024c210847f24f236ea23fc07f03ce327c2ce8d82884349e46fd41958c92360a09dc6ed0dde001c37080d9019a1b9424080bb032a0874110819904a600c403f8059017a1cdc39d883b10561c8c3dc8421091a11fc09d8cf51ce5123637186e10852112c328832a832b06546f844219b6e3644709818b1b7102ee06c83c3000e02d402c86e10dca) (q (ReplayFast.packedGroup 6 0x8160018cdc840344140df41fd80c645fa0e7c57b0065064e3c5819190421dea0bac50d220105062a684b70a6904fe1b386f506bd04ee007800d0dca09bc1aa9213068504e603e80e1045600f4048400da406003209ac251026703b414d40bb805e0e9205bc08703020732038c6e10dca485a007c003198500366998d651ae20034007813b24c9003e00686e104f63654006827b0266024c0b99225016e344c3708ca1018e11f405d8d53026a356c021800f0e721cec41e882b0e9e1dc43dc84030c7e04d403285910b4e01c409c83ad1cb21964730413988d2118472c4133801a04cc049413580be35b2099c6ef017a03c4136922500ca1bb414b917504a102f6023911e801b34cc0068d6480e701840238074801b35c400680731ab603a43a2817300fe35446c1922d19ce017407080bd0e7620ac3dc919d1ad901ce6b8800d0dc201cc13b91e30dda1bbc370808904ee1b9410e82210332094c0c4802d004604cc23e80db01d6024a099cd5b012603ac06d8477234a354403f81730e8a003c39d882b0eca1bac37783650d1a1a0409982e5026a14740a08da903c2071a099c07f02e61d14007873b10561d943708465039e0ae409440f981ae4682039cd711aa200343a2807301d301ac049407380ba05cc03f86ef0dda1b84372824f1aa60be40c78d5b00e6339c11380e114ee07f4200870c81771bbc376824f1aa60be46ad8d2100e71b8c3728a73044e339a038c3b500e501ae02180612305003e6ba8461017a03a46ad400d9a663594006800f01ae146c73991b90d021a242da86ef0dc64a9c63c82f9026e37944c7832902d9003e038800d01ae146c34086890b6a1bbc346800f05ca03e4035832902da02ec6a882bd1a2d02ee00180bb0266370c65b85930272374a099c0bb012604e48e240bb8dc61b945a08b67026e256a049c003195d01ae34086890b6a1b8437280bb00d604e40498dc31b66374c17c85f308e103e634086890b6a000c37786e30dca33846ea8d311cca04e415e8e890b2e2d045b39237026e0ca40b6895a80e335c400680d70a361a0434485b50d1a003c1728071011a0ca46c1806b012649d41b54093857a024c17c8d1c80d71b84372806b05f22d0a05dc00319720be409f40718d021a242da8d831aa21bb422c8201032605d2007c00d01ae146c06a80c90dc21b940c2800f01f204cc05d8dea801b00340018071195504ce0c88220801b00340018cc500e303c409986e50dc202241358071044108063768459057a34b46718d270862167462841758dc61b840ba8b668327167472c8cfd08622d720bacb7d07fe2d62006c07f02e6003438c91a50dca04cc370808904d60884011821d04460ca48ff8193039a06440ba41cd81ea065623a80da8327003437281330dc202241358221001e06460788070801f1a0434485b500061b8c65b8ce1199a3364651400d8dca04cc370808904d60884001800f018e00340388caa801b04cc00780c70dca1b84044826b0442000c00680711989003e370826b0c85003603f800d001e1b84099808904d61b9410e822304420ca48ff81f9234a146c3d280c700e205d6001817519a101c6011801b00e105d60018cb719aa32cc6538265007a10c4071816fa35e0252006c16f1a7a1664006416f8b321eea0a0c51d24e60af46e740938dc21b9415e8d271a62024c1fe413f80061b843728cb7195238bc670406b8d121a046f085b500d62dfa099c1331a6503e617c86e10dca497c07c8e84826735c40998d531aca04ee93a8d8282730fb42f141339a66146c6a9847d1aca35c46bd80f98a3a49e205dc6890d0237842da806b24b902d6138829a8127024c6984003800602d48e74003800634ca05bd24b0e8e3762049c5f31a3901ae6f8859d1b6501a63e48722801f11dc28d400d82ee05ec697815b1a8d001e02c80830e2e4a0a001c00301ca356c09c800301ca356c03480b50126000c07280df01ce003400786e30dc202ec13682bf000e360c71985f3144e01fc0498003016e01a400680071b06039c05a80bb04da38c407280df001e0afc719840b0f8e20ac3dc837100b201ac1d540bb80d2024c00180e501be039c006800f000e33dc6c18d1b1c6617cc6dd8d830dc61a2434086e10b6a38c42ce8c74812f20943d887af069d001e37286e30126001c034c00301ca356c00180df174d003e37186e51c1638dc93b8a70801b003423b851b0006039405a86e50dc6024c073800f000e37ea006c00301ce037c07280930dc61b947058e3714e2001e17c89dd00d2000e0498007001a000c04b8d83027a03e405d91c8812f000c006845f23c1000e0068133001a000c13d86e123bd000e6b6813f0276025c6b2800d08da11a4001800701260be40a0870706e505060fc86ef0dc61bb43728e6d1a36093c685822714e504fe04b80031c6e3964006845f1942000c234846d1cd21c1c73a4135a482495204bc00d012e04ce9168d8281f3348c7094097801a354c22f8d68801f382c6ec8277105100360038093001e003404b81330dc628aa04bc6e1001a09f400180b50dca0d1c007809704ae03e46ca82b900fe372c16b8d2d01f605c46fb40f9801e025c12b80b5001a1b9413e83470572000c03f80590dc2079c8b587670fe61cfc05e81751226190a04bc00f0006003413e8e2d016a1b941a382b90686) (ReplayFast.packedGroup 6 0x4626bac0910eea486a6b8c7070be135b6044827501b535a6314851a9acb09e40eb4d6184de0d126adc0550379354e02a80329aa30634114921a9a8f15dc35986949a7f031c06286428eb30a4418e862d013e093a297c3090a5d110604784410eb2058a69ec343060e1fc214ec24301da02b214ac29d018a0a5269dd12f0f5134ce19782a70619270669989c10b9a2cc2699c5d70b9226f2698c26f068d1f7e1b487df0ad534be2b785889a5b1c0437e411d8202054a08bc11d0032045a694c7370fe9349e25891529a4b09d41a24d238a821092690c4b108c1345e07784a29a23178c2464d0b8b0e1ce440943a7856619c40e3439d873a00741d34d098b361c7432f4cfd81de02b267bc2a10e260aca67ac6d70be133b637f8ceb8a7e159a673c6171555338e338858699c31f6440085870cde130a66ec07d010208ba66cc61f144d335e35a84e899ab1ad416f4cd18b3619e42fa4ccd882e20aa3cbc797225e47da664c20f0625331629c847e9987105c2324cbd8da217c265cc14b08fd32de03f808313ba12ac659c7e9195f1f6c2624cab84ea0d0a654c831098a199489e4ca78912187c21e4ca589621192651c14b194312dc23f4c9f86321bf263cc5030acd08be143822e98eb1f4c388823098a319e42cd4bb7841e146a5d3c6090cc244f25cec83f0546471c1804b97a4121ae25b3c20f06192d0e32487ea96830a8c1804a27810601f45134aab810602044f14a739062204a538d2092279289e244843c82c301fc03e816093c715c42fa49dd8956149a4c7c275061246423acc6490eb1259637d845692b71024215837508b924ee0f9891386e20f24487c3ad0e8701a4037472d8e861cb2465c5750841213602180aa90971524424c4b708c9211e0be810702a52116316845a908714a41fe4841818e03143d0883d8aea190a41dc4d508c920ce0be8128905712dc29f846483ff097c0c781fe81c7038c01f8437012920a60a98157021e1192413c29701b212821f5c3eb00f120960618296904303d414b4819807201ba0e7c57d039d20562bf8694901f45f4091480d895e1182405c0f5053520161ad86fc9007061409447fb8c5211c23f8c343068a0c6c3f847f984e20a5a3f9c0f509411fc615391148fdb0ccc06d47df84de061c0e647bd830e1ef23eac6450c861f462ba84708f9f141425791528f8b0db41d547c386ee0e8a3e0c47d0f410b6616c82d30d291ef613e90fe8f7715d42d847b987ce01da3dac4cf0745091e36785e8848b091c12286fc8f630d5c17947af86ae1bf23d2c03107411e8613e86448f3b030c1a3478f808e43ea3c0c36d07591dfe315824a849b060c0fe4249849a1bec124477b8c3a17b23b8c6290df91dbe88481c68ecf03bc22880ac8ecb18ac12741ff81221dd40ff47618c121c641a6437786f20ddc34a475f84fa0d123aec04521f51d6e38385528eab1b542f847518d6a0b92171c6b505b90b6e16d868705c5016e07d805a8013020c004416f80fa05ba003c469000d1c2602f87088e9f0204910474d8d3e44423a3c5b722391d16028911a8e7f1b9489045f980fa43ba2fbc25f23650f561eb83d480df016403745f58db617e22c6c6db0bed162e36d85f48a4b1b7429244078d32162a0e3c6990b19017602e81c6812b01f404a42038102080a0ffc08103fd0ebe02f83ae875b017c1d6409180fa02421d9c083080d0eae02f83aa8763017c1d941cb80be0ec20e4c05d0395048e02e81c880b7016c09144058106101239ec489217d0ad634e82b4856f1a7415b44c98d361322263c69b098d131634d84c485671a7415946bb8d2e1aea17ec6df05f9149e36e85268a471b7429143018dbe0c0217fc6df05fd1afe34b86be89871a6c261458f8d32163a2c3c6990b0d162634c858882eb1a7c0ba473b80c6465239cc833100517b642185ec8e6f210c3aa40139056004a393c83b0f851c663d887ae8e2b1ec43ce47138f621e3a388c7b10efd1c3e3d8876e8e1b1ec43ae470b8f621d32383c7fb0ff11ba63fd87ec8daf1fec3ef46d58ff61f42369c7fb0f811b463fd875a8cf3208440a464b90422032324c8210f9d184641088048c1f2134407460d909a202a305c7f30ebd182642586e88be3212437445ed90821ba22cdc8470dd1166642286e880271c3c009453d80ca483229bc69d232d14d635691508a67022489545318112448a297c0892249148634f90fc8847022c21140b1810a02c2056c0850159075e03281d6884b022c2124429811610a228dc6e10c15076e03281da83b301940ec41dd80ca0772110c0890441086604482188437022410d421d81120872268c08921ad087e044821e861f1b94187448d8d3e1b4223fc6e30a6111c6370860e88d71b8c29944678dc614d2232c6e30a5d04a6031812880f3018403c40ab810a02aa054c085015102be04280ae88c31a84268445f8dc21832213c6e10c211086370860880eb018403a440b8d3e1b4a201c69f0dad100634f86d4862b1b9418a43118dca0c42186c6e506190ff604390c882ab021c0aa4153810e054a0acc08702b10dce371853680e3022403841df80ca077a1b5c00319c10d9e0018cd686bf000c66a432d80063342195c00319990ca60018cc885f7000c65e42bf800632e215ec003196d0aee0018cb284ff000c654425b8006329a12ac0031955))))) (q (q (q (ReplayFast.packedGroup 6 0x128293ed28b057d49ee010801524f31a8408c527781a601840128e5302753c9679284351d3949d693885b29d0b3a148fb52718a0648fa937c3b50bcd42b61da85e8923b199c15a45b38b66247247ec82f0f0e39b21edc3db07ae0f6485643dba1520f6c85545b38a9e16cc24583b501a6030403088fd094a3c72934c31f0229499e1dd8f14a48715c430b858891fb16cc1da80d30182129447e4ee38d1e1a0c272492da4863b8a47ec48b247a034c068806500c23b7c9338f2709f223f4496859d0c8a3caa933c06109160ed491e926f1e2a0eec2f48f289fb714ac2a645b389160ed42d98fdb077a48f49378fd581a603042528fd49fb7034c06084a51fb516ce2d985b7091649a41e3926724e149ce2b78586a4e349a41e3848b076a48f406980c100ca008c252903d242a406c0f18876a4d348f493484f9127949a624583b524d123f627c84ed11fa49b6358924ca4d3034c06092708b67122c1da80d3018216cc93483db07a649b4938c4a5215149b691e80d3018249bc2529096a4d30ed406980c1094a42aa2d9c48b076a034c06083bd079216cc25290a08b670f1c1e4848b076a48f406980c124de129485944058f0e0ada1d8c405076116be2d986830b5d499e25386bea4cb0f1c8405263877a41ca930c16b0151497e20b84208e6b18b4053845c880b1cd4202525d86360d0a864d0c90d7d243e0d986250b1d1c6e8388f0080231c6c8fb40058022001448751518c4a4542838c3c3079e41c292dc7230f920eaa92cc025002a0e8a8b5c6af05ce45aa92bc4c30c3a33d292ac7870f4e4096145834e9fe301940308edd1fe207b4812525383c2078c77b52519ce60aca3adc75b1045492e06980cf00c6492a927c6ad24993eb60328faca49b018c25784e4a497139425b854c907b16c441e85b2a47b48f46d280d3019e018c2a686ad096e1392924c7011bbd49160308eb6a487078477c52418f0e0ad23fbd12f0fed48fe0108015023148f60108015246f141c08c523381a2030414d522d862e0d92716ce2d23ed48ae0f381e3200541460f39050a453005401181bca44f0fbc03c52218c0a181c2d547098e12048a90bc68f0d2606a2909c22104360a9c907c319061d099e0c582670245477623081188f8f010c8ee47b38f661f1a906c6390aea16aa901c44b23ff0dd421151fd8a5245528f9c1a103ad47c618d86fc9aeb095c6ba405b82e2016a8f4c4b906fa1a528f3c01b0229479606080bf06ea014c01951e380a60e841d284cf07f147860b3811ca3bf103c42551dd81d601d28edc32102da04048aa51d98b3619e42c551d78cf21faa8e9c60f0f0934ce18b8d32a39b20bc4008586a3931b9418b86fca38b1a9435c51c1895e46f635a8694a347188c8d1510f8e06443a8dcc04500ed46de3578d10a36b144c8a943a787120e9c261866f0ce646ce0e38e7305690e9e3ee87e10c221c4c1d351af8ce20aca8d6c389235715c42c351a58cca199c71851a3870e173c2c351a18b92467e8cf86110b12198c33886bb22920aca8cfc78b106a0acc33386baa33b1bcc1b2519b8c3a06c4159878b0f1a184436b85890cde13128ccc41708b5465e35a84de99c744bc39c8ce305691cf63aa873ca32b18cc2b9858aa3270c8431680a7049d02ee00c80baa323022c04487d09ccb1a7473251838e7220728bfc1c5206145e63808174a2eb17242eb887090f321e42e68924a2e31a748b4516b8e02102a8b4c59922cf44bc15951638bda19ac262480f901e01ba8aec5390aad3d3e1158f4ea2a306bc2c7512b8c261bf2892c69b195d448e36b84c4a243022c044845f019a032c04580890fa9447e2868ddea23b022c043846aa2371fe41b451178196444601481d6a21735c42aa510199ea390287fc50b1bbd43f638991f6a1e712542b550bf8116021401580170c5242fa877c6d70985436601380170231435e3228426a19320bc3c391f6a17f116c22c849507453a2615a8e858e2620e489e4e0b810a005c04480291c153a0604280891bfe092273ec50f08c139d62c48e738c221e2a736c2a1056939ae2578e698d621392732d1070a6d397634b8e5c9cc315c42c44e5da412396272dc5030ad539662eb86ba995317c42cc86d7195138de71b8e55863e389a726c3ff0b15392e2e685889c8f0ad47168e4189e238f625584c49c771ab42724e398116021c70e4e37804e005c08a4e3387fe17d2718c4c51c5f0ad4716c7130fc1389e042808702d9387625884669c370a6c1244e138b421a52706c59b0e3a196a705c1bd04a1207e40f859a9c0f166c701c6110b0d244e23489129bff005c01481bc9bf71b7c2f649238c3a18544914dd38e26374a6fbc4a508b137c6151913e9bdf022c0438de9896e119a6f3c6fb02d9378601380c902511c7e38f84c49bbf1ab42004caf995e16626eeccf50985376e36e85ec9bb31a5c35c882f1bab20042f686690b11374e41c86ba9b9f09cc0cf81d89b9b09b46df4dcb809e02b26e3ca1914120e1c4ff41a5834a069c34a4dc38d2a069c88a4dbf832e07626ddc0e11d1936e613582969b6f18746974db38712442a6d8c4ab0a4536a686986ba9b4b018c2734da18ae2071a6ced209218d365e14390e69b2319746c5c71d1069361e21386290845360e37f86ad0a160ba4200474388c60f0c3a181ca9aeb089c6ba4d7b80a2) (ReplayFast.packedGroup 6 0x23ea470c6dd122121d61c588e08f9b22dc44d88670c2624543bc8a270c921f4c38887cd0e7221d248cc6131242246431588ce92431a7436f859a92331a74309859b0dbe221a43ac69d0c26166c3348875119b01f404088a1123224a2443c07d0102233448c888690eb226c309862b112a392c43a4915916e1bcc48a8566923306cc11849159136219c3098503122a246447048e592421424472492189d6020c03e892091c313ac041807d0a122384490c487070a10f43e687db0991226644a8898923313ac433869d0c26020c03e838b087e1f3432487db098619ac2cd491590ce1bcc309808300fa020447d862b111e23e40d982310efa1b5421e84810ad1225631589208ef3184c03e8081123218ac44a8779122923c689782b691bf052c92c489b8c26226c55589289137184c36d888d8d3a3142437c5150a2223841c588de90cf24a4309888d10ce18ac31688f1155615c440987391c9621ba446c613010201f43bcc1b304621de489787110d3a0acc336860890cf184c446862911362aac2b888130e72392c43352a1854e0b72725c1b11c954a7e40d865ca53b16f40d786251a5d4a6e13681dca53320043b55297832e076a94ac61d0b0d29ce539913ca5271a442d84d879b0e146a948c65f1b161afa002c0e500094a3e34982e0a51b0db41d7470981de02ba320c47b04ee18143204005800a1c22945c47d2513061c2a6528580a2046a93fc7d9098949de1c58da0a4eb185430f861d188d49c607a8564a4c3172c9304c4d8c3a36dc2c48571189949be2e585c10baa323a934c3c3075130a66158633185d1d1e3a385bf0bae280a3a3ca050b8630a202bc0570e8d0f6e078829a87ab015c79483d51e59015e02b83daa4cf498461285d7140149862ec85d5147127f61c5838913f947f608791fc909b03ac4265259896211fa08ec1810239491634a8377244f15e401951b1868e0d1418b91148a63067c2985161821e14b48aa4fdb88f23f6a89cc6290af6105421050f7803a0dd48ee50ad81fe0b1c094463f8d6216aa31ec63d01b218fa84dc20f04953fc6341867b0d121a3c0d0826d03b102a602780a89fcb0db423180e30e62469c1d54fe181e2489a7eac6230b0d3ede352856f239a1aea7d6c0d301a2190a7bec4ab09853dee30e865a9eef201417946478bd6191a6b8cd710ab13dd629581549e6319f433b84e88ac3158437e4dbb869e156438387ac9aa31a1434982e490db0a1c1a743a987520f3c1e990aa8753425c1ec909a800721b46a883a9000601847988ebb00c23ae403083bb1b763b02798c86d248939261e0926690db21b47248fbe90db3cc41e98e4910da3f7a7b9c22b01293cc66a88e491fa53a3e41a86be9c930ea493883c3077a35441da8fd49b7714e46dd80630d6213a4265923e9b771b3c9374d518752008400a9160900b0d74402486d87521b3c856405d83160172432c31b02a916ce38982b68abf1a4c34384e88753000c29c8da486b71aec14cd1490569097e381856684af0f0c844416f87ae41ea02bc3c707860f2485940038b6649d412b855f1b76015c2b583b5077a0f1c724855f000603440608021002a097c7be86fd02de49a414c425f9c92034c06880c120ea202c1ad84a080af095c2d992750abe15ac93a82571b760f1c1de8fd70b6649d412b8dbb078e3ddc03280630046015c7bd8f75242a079c7b9816f07523cc4115886482df008400a8e8e80af49d412b8dbb078e015c7db412184be354202bd27504ae36ec1e38fad04ae36ec93a816f0242114411180568243095c0f3886d02413dfe31281b31e8b0adc746ce730b1d21b6746886c82df0ed47bf412183ce219202bc3c7085a3d1412c81e701ca0f1c02b8023006e025439891d5242a3e8c0c5816f024201727bbc3b5077a0f1c724855f1fc23dda724d2851c913f861e383bd00060ed437e8f7d1fad3dde1e383c9077a0f0c1da90b32516427a6ddd27504ae3ddc1ed83b51b753e0612f91b09eef49d47bb8fdc9eff034c06084a09efb034c060927e9eef095c1e88f771fa50d6e1ad90f7052d3dde06083b501a612842d9927504ae157c0018023250a485422786fd1eee3a347be8f7f06422194436c28710d93dfe010801502293df614081e71fe13dde00186fd004200549348063246604ac7bb455f9efa0f0c1e38fe50abe3f827becf7d02563f727bec0631efe3e041eb855f1ef9095e93a83b500c2095c3a391391b763c8289cc0610e8e0ed489c8dbb1e5944e60308747076a0efc7948dbba51248fa12bd245076a034c06084a124ea095c6dd416f84b2062c115816e8753030400a926082df05bc04a83a90e6247540914ed7867a3c3a6ddc0611b763afa747c32102293a36010801524d136ee0308ebb00c20ee475c4341864206fa12bd28f0b6649d46d2842d08a2113c1da928504ae496492782f284af157c1a091c91b763a3412b434180c60d02746c023221e44e26ddc0610e6643ac1ad8ef91de60f1477b473380c249dc17d425786920a0412b831d04a5095e74780611b76034401182191d1a095c758806500c200f404a87330f060a34748c1e11d65095e032806104b2095c76b4e8d80c23a32747c0d100c2008c1118219251a3a3c1128e90a51f0ed493a928aa51b089c1158ec4a5174964944d26d249e177a942c025002a1a841d1527f889e)) (q (ReplayFast.packedGroup 6 0x1a7462f931515514cbe34f86e5054e1abc34a532d862e036c10d833306194cae34e85eca6530a9c18a53278c2e36a48d553258c4a17b2536c1b314d94c8e8d590efa1de201a4cdc1b30362266a990d10923554c7e0eb85b0a3e31b948f8531d83620e9a98dc61b0be137762558ddca6330e2c6705317835e435298ac1b3259d4c4e0d68a189c5f07e44f144c99c5e1322974d2e9100d4c461538d33065e1abc173853105b94c3e0d889aca5fb1b6c97e530d867635b2985c6af05ce0b7287cc56f0d4a43e28a3c323228d4c260d789b6a60f39cc15b53058ba2287a296c52d0d29377634d8ddca5eb1b9418d814b25e94c0e0d682b6a6030adc15a86730cce131c2c186baa5bb1a9496e52ff83664a9a97ec38b0c321a6c2f8859915561b5439c843f045223e23e6c31b0f9916ce2d98608a5f70c5c69652f9a5da321297bc1b3056d4bd623f867d0df94bce67b8608988f11ec06d4abd862e0a9c197830e95372af4312862315352af655e8627188d4bc623d85b4a5df0a0412552ed89de472e8d291caa5d703bc05552e98dae1322973c6db16262b6430c8d9ca5cb0df42bf5149a2921ae2971c1ab05654b8625f815108fd4b7e2398424a5bb16ec35d52db8f1a1c4c36b86090cd6131a96cc62312154b5e34e8a70a5ab1b941538d4687e30fc402483f8a5a70a9c19d830ca5a31cdc3d352cf8db615c430b92cda21216228ecc6db0ae2185c8ec52cb8d621a5264fc6e5193d4b2623984a4a58f022c862846106ea4b160888032a58710ac239845ca583035c1a252bf863a34b295ec10102294aee34b869916614ae600188e891c7000c47152b781ae04a295ac26b04414ace016802f044203642154a7381aa035c53952b184ea4abe0bf8342a55b13bc8d0c61d23414aae017801d023147168e28b36a54f0a841594497892e036a952c69f0dfe1bf2908d2112279278e30b89e2a5471ac426f52818d6216d293bc6ad09bd49a636f8df18d3a37c2927c4c7244b1b5c4034a73844200c421545f98d4a29cc2fc52018d1e1a0c26f51fd82fa041c0aa51cba27a47064178c518f0e1f6462851bf8ce613128d6c4eb1c6146862e4893aa32b20bc35f491d8bda1664417912f123a1aea8bfd1e9085545062b785b90c3a381a89ad135098d33d667a84c6a1ff204440d865aa1371b3c75b4ff18d5616aa7edc37b005e1a7c37286ad09d247a415381289f6f101441743d589761a5202bc05707a9130e25589dd226a130a7bac68f09d13dce25d812519ad392e670882e9c9334ec1a74de3a1f60fd26dbc01d037936862e490d49aeb0a441294d4985ee0d92696c69f1a5935165a091410a6d350e2ac8657069d324e30a8c929a83015422e4d39892e34de1cb845c91fb23f48634d35a25e0ad2689c6970d362c72680c6710601334636d8cd0914f000c4534ce5905e1ae246ec00311b9337634c8aaa919b172c4664c938916342263ad1f717252aae36d8617155531462628b9d8ce60ad2573c6df17392aae2b88cd0944f1874649493ba4121afa490c6a715b1246636f86db15cd2456234893a921716ec7db490981c235d247fc61d234117162e2917e8883189c220474381ce1d0a003c0e7000d23ee30e8e4a91f3185c93b48f7890249a2472c62b213500f601e8f72919f0f2472448cd8c2e46b244dc6a123811d3e130874e9133047c900489583023f6a419c1811ee91cce30b8da08bf318548ca443d8b7236da196c1870ebd0af6083883284ff037c2fc425580fe020c6a28d41010234e49128d35250235243448681087903ee37280230dc203441108021019e455c689806300c209fc12a80fb0656009437180d308560cb4234873300ca0af412c8171001a46fc8e58346912306048fe48878b463fc243ac507249d21be37f90fe9087060442145338c0614ca268c27309a11d563aa80ad0036007410d80d9084919be337852690cf052c23547cd829611fc34991148ef31414406477780fe02045a04755818a031c10d80310849149623e827701b510f62ce85b5126108c645b8777116e219c309808300fa0204315843d0dba149444889090ef206cc1c582310eaa10fa292c8b70f9a10f448c86df0c56149444d8867085a1bec379808300fa02042958aab1bc6340443780af122a03b43e9c30906c91de6315861300fa0204448890911ee06cc63a88868eab1c443e9443d916e1a743098755116e226c43386f30c26020c03e8a27087e10f43bc8481110e15ac43a890690df184c37988b710ce01f4041843f1136289c3bc843d0902121c443862b0ad621d443788f9111e23fc0d991a0910f020c03e861310ce10f4240889b144e1de43798e5a8a4b184c29287770c5601fc03e88cd0efa1b440b188628eef226c49c4525913614e4433869d0c2601fc041807d0eee18ac44a88870b3620fc32487e5144e10fc292877907020e2c48588e51a4223ea443c62b00fe01f404086dd0dbe242c467814b1a6e08f46724777913624e446c889b0a72219c34e861300fe020c03e877719ba2264443859b107e19243f28a27087e14943bc83810716224444785031a41221e30986dd0dbe2464448814b110d1dde29c869d0c2601fc04187770e2206443f286091242149448c89111557052c469491980fe020c0408d430c0234da48ac7d30c921c4448c48e59136219c309850311ca) (q (ReplayFast.packedGroup 6 0x328c25b85490a9605046e182af0252301248bc44d1bba2cac5fb931116e22ad40d98625122e31ac48dc2a10d3245a248bcbf7262211346ee8b2b156a052c8a7831b16e20a840d98625122e246c65191df0a96036c15983310f160c440c881f9045a0a145174bf7a7fa11346ee8bf7156a2cac18d8c6b0366189434c859b266606445b88d97217937762268fcb14aa15c430b86db0d3237727e5c44d1f9606cc99e4fcb8d324b3c2e68a329bbb166c30888fb13452a7e18d802d1f9521b639c843c889b113464a844d10da4c44380869f0db64bf4599877316f5113622693830d3221b49888ddd153e4dbc56392f317012a7e3808617153e185c34c8599225e1f6c97b930f0542459c9c2c1b311f14c3e7208b64a5ef4bdc5584ddd8d321c0459d8a5f164e185c54f8b1f138613c40d78ddd259e0e242db81751615113643686ad26221c0434f831b0296328c25b91c90a92152c2338dc3055e04a4602844d02d94bf630991f0934306c44d0519b8b9a466a369c5d300da1b4c8a852379ce623ea69dc5dd02e93016356842509ca007491b48f9a61e297a436d3fd270621b447c8bff15364e1254fc6ad0d32141c9b2848d070216dc99048f990da4ff4602940b0d322a6c9c188f9153e2b1c1ff873d07020e2c9b28aa891f31a6454d9383050e23e462a84891a12173452148f98d324e0c54d859b0c2215c497e81b311f61ccc1c08a1511f24d9469d52fd8d324e0c58983ff0e7a4bf41c09365163d502e9fe886d180a2a6ca054c0595361a649c18be1150e2fc460283ff0e7a4bf41c0936517d121b69fe9383280e21b45ff938595822ccc1439384a81f4d0c9b2540da80e4df28dfc4f10b3244fc3ed91be9b2f07e4153830d0646365a998c28b266150262868402a663173432e4d3b963e319499885cd143d21b6a048699280e4ff49c1940b10da16643ed8d3b15261f3c7208aa890db4ff4a0394090d324e0c436540b8d324e0c558886d8bda1e9c43654098d322a1c6028afb262a17344fd54078c2a4dba04bc28b0916025aa02c5710b19500e9fd8e60a80318cc59b53fd8d3e0c6c0a593fd0d5a328c25b854908ce370c21282af003a0dd49ffd36502314ff60a5869f06361ab46f784b708ce48f42098dc32742028c0b64dc38dca370c9ac53218db64c829fdc71110114fe6089839327414fde7398e60955b1b7436d8aaca7eb0a849f9c1b327e349447304097812e197a9eed3dd06954e468c1865e98df1b7436d8c6e93ff172c2e689fe9a77122c9c8434d869a34ec15a46a98f0e1d222cfc5730d5218cc0e2859ea7df0c6c9e39358892f123c24b5225898e48948d551b3955a06cc8d94e1d8296387221dc3ff08754fb660e8aad03660e9a717cce10f7e0f72369c8070da60f72261c3ff07163df426187dd026219e47179114a7d712246844a7f94fe06bc4f853e98d324b3a9f3c38b1efa4f96912858ea7c705b49f0c04b023147ce13d91f2a7bf0a8472345338dca14ca98dc6db26354f7638e87aaa7b713d458153d981ae128a4f7c287050a27ba8acc3fb22b14f5e25c837ea7ab11e420453d3850a19729e8c4b90d294f3e2398408a79b0a1494853cb8fca148a692d1151a4a0c3a9e4c2870cb94f1e00d802d02314f16143828513e544ce1a29132a7871b6c64e51638aa61fd43ec9162a78311e421253bf8db617b2325c8350c96167a90dc6b10b611dce150913e80270634009877324354dfe9bf8b7295a73674569513d8db64dfa253c4a72279436e86d8db0a71b0cbc9c64c6b8dba1b6c63553838db64e0a5d3cba70e260acc336866714e14ef662d84f9182d4eee27e8c5aa77311f42da538781924e1a9dbc2871a1137de042808b017e03346fb53b5810e007c9d253b3a7420c329d8c0230352084406d53a9a7523f3a9d7c08700524d62457c6a70d4a2dfa456c8af115a3f3a9d6c48909162bf29d5c6dd0db62c8a973c69725cd4ea6068821aa74f1a5c49d53a5861e0c4404493a0a747021c04483109f9f0c6c9d080331f97051c9ac45519f9e15447e553a1855a0abc019513f8d3a44fa95bc409256e13a29cfc6dd0db631ea5d3c839174d4b0e961845aa73b09ac10d539b86fe00ca299c30d0a661a529ccc83f0fca43329cbd3771d114e561ba8424a727175435f539189f635c25cecb9d0a454e3e30a862115594dee30a937a9537185454d538d8d6a4a829c5c1ad05654e2609890cca6cb12bc9b2538781aa061c89953858d3a4df29c1c6dd18f94e060d692a6a6ff1a9c96b4ddd8dba37729bec5ed0f4e0d3a9bdc62115894de61ba8428a4ef12bc93b53778d4e2e029bac46126e713ac9a2d3450cc219b47444fb79f6e1afa979c1b325e54dc60d882b6a6df2b1c3128c94a6db1a743ab870d225e18249b5c66d05694d3e372934ea6d306cc8b45367836606c44d152778a0e49da9b2c50708c14d8e0d99332a6c31acc2bc8694a6bf06cc0d889aaa6bb01b4097535b873611729acd115061e09d410d53458d2e4d129abc69714e14d56242855293d7173c4f549a1836626825cbc697172d4d4e275880ca6a31a44186534f854e226a9a6c1af13854d2e258846126930dd49a3c05307414d1696b85990cce34d29a1c381267d4d060d68a2ca67f4c1c399533d835e26ea99dc22b15814ce673a82b6a66f0a9c99ac33906194cce34e92f2a663) (ReplayFast.packedGroup 6 0x293663b8a4c8faf2c7c9fa8b6489871a6422687d717ae328c6ce939f0986314c63d838b1efa1f6c54d859889871f5c5eb8d9d089a328c18d84c29b3b1f5c5eb8c66994714fc6514bd7889a0c6c372862f25491f5e3eb93c325e61a649878c6717ae31ec657c4ab195d352609885230a7215925f2ca5d0b3618447474bd798ce2a342558d9c951b4c3c63f49f78aca15ac2a286f30de245fc22c47d7953e0c6c9d7844d0dfe142c3eb8d970ace15ac0a185450932046400d8015265a0cc46a4830c8faf113437f86ad0a1612342db9407261e4e0c5f287d7151a120424a89f71522296c98e89a893ef1a649db89f6951b113437f850b0ad51f5e22681b90dca0c6c14a86ff0d5a142c24685b7280e4a945eb849508a6113c2b3816d0a7204c47b283a7874e12ac3eb43a794a62a344d083a69ecb39847b28389183d3d967b290189cc312ac7304bd78ad611324fbc9f717ae1b4e1c486d2a203360c22647d7a64613141c487d727962a32730d323098a0e243ee87d70c221f94730852303662c025f2c44d0a163f3c5f28aa5050e0a540dc8a1b035e402a7e7c44d0dfe1ab4285848d0b6e2aa434c92cf262a4c22261cc7f0986315a659c4ab1966148a6eec31b02864e1a6cecac90d32448c98d4ad38d562b4a6cbc31b27c531de1c485cb26452c8e0d98b0a95a71bfc28a85dd091923c637f88ad8a2a43ca44bc31b275e11340a593592252008c06d840f0a82219a449c389181d1cce2dc86331b2d16ee24c849101b514ce8eb90cc889b14cc6428533192a113429985bb0c362b022ddc4fd0d2e2ccc5608ba7035a28ea226c533089a325a299cc77191231dc29982af055a0a7c34985bb1bba23c4275846102260e0445687331126225c01984ff07222a3a456c5bb0a661a4c47884eb022611846ee8c77055a22b427f8391160523c64788d9d1bb923c62998c771bba0a9c56a86a715a516ee4788b230b7645a463b8aa091e345a463b8533054e295456a86a711e116ee8b48c770a660a9c2dd86170db64dfa2ddc5bb22d131de29982af055a1a4c2268fcf227a31dc2758461022613f449b8935006613ec1c88c2c98ef14cc7e7910118ee0a9c14f939698ef44047e7844d25e62b149e18c76a27b14cc1538fcf220244f456393830c4a4d8c5c051019f9e2cea399c1b324a21cca6cec533054e0a7c6ce910114dd16ee29982a70b75459e9ea92b6a27b4c442994fcf9f9e3772880c61722793f3e27e8fce8b77185c36d86990b753f3e36d873e9bbb3774299829f089a36745644ddd889a2cf26cec6170db61a649b44c058db64e625fbc4ff1d112aae3588695144b15dc91345338a663224512853315552c8e30b86db18ed2b4e30b86db0d3229c2555c6170db61a645b48ab891e323c44dd4aa189ee2a82512c5331659246e3128c7691e315c430b91668a6723c427e85330dba23c439fc699234116ee6ce8ad88a6723c427e891b0e7e31f45128aab0d42246ca0384af0e7e23c418d857115a60cbc69986b5134214cc2988b230b6e17442d785ba964737742c44ad3944a246c39f940711e22ac45b586a715a5289648d94070e7e23c45298b2309fa26e40d785d117ed16ee2dd8a2495a706cc2e48c0492370c6c55584af12361ad43508dc302964e0c569938f18ee2ac2569c31b095e1ad43508dc302962c9a556c01b0231299e6a393611f9d246e4788aab12362b4c9c79101155a299c35384fd25ad440656984af18ee4dd4334866d0db60e048d9491b955623c448d8ad386364c1248dca5309fa2b4a478c44d11e2246a63bc69916d123c636e92f30d3223c459e4b69836616ca478c59926be23c248dd1690d42113497986e5220212bc39f8b25273e2abc0d9891b16d234cc35a8a29034a2abc0d986a106364ebc3728113056e4ea43c58d470c2231da956d34308c1440688091690d42113418d84af0d6a370c0a58c7ea20345a4226831b22024ab4982c8df0296152c69252ad93422c92880c44d18d70bcc0dc8f9c955745a434b8c6b255a2aac9c19305220231f2982c4ef260a3f2c47c8bf6a60b13bc34b85c9262a4d345fb4aab95561cfe18d93af0e7d4ab630b936e98d731ac8b451678ba24c5a555d1690d2e2aac9c192ad18d53f2e2e889ac98d71a5c5548c65163e4c1498a4aaba2d21a5c63584ef15562b1c9b78fcb16752aae8b48c6b09de0c6c0a5911503f21a5c36d86170b322aac3ed83fb08ce12a42624c6b8636052c88a81f917d22aa46328c6b163e06cc8b35169889a325c2268c8b089a45a4564473f8296445439f93590a620c6c0a59115034e00c41878333194612dc2a484672762453c2125169a2d21134979829f0d324f0c9b48b3ca2d345a422692f3261e1a649e1910118fd4bfe59e92ff17054c460a5831b055e4f8a987c14b27dd4bf625c857725954bde25c8d46a5e7189430b8ac4a2d3113463351678b92500c85e50bb8d2218fa569c6250d322b4c7e5c1b3174d2b4e9d58ad29d1f23ec4d54ddd8c223a3a6cbc6250d3217b441f92cf1036183c32e822528092fde5fb86be98ef4a7463b4c6b8c4a185c5524c058d722fde8698e6096574f2c3c24ab58712304248bc38b0712302a387c8090e1e42ea226c917089a321248bc44d0d32377455a8625165606cc5fb931116e20a8448b8c0518d645a2602d3110d3e0c6c372814b0d5a)))) (q (q (ReplayFast.packedGroup 6 0x1fb6177813e8faf0cc43f646e98c561b8488746d38642026c148824e889f13d460f421b874e13ac374844f0da611341d384eb0dd21c0c2b59407092a113c4408ca32706086c3eb84f318c91f5e5488b4f26c62c1a10dc44d09d61c0c2b38ddd0ad612542488499089e395418d87d70b9e13cc58f88dd0b760cc410d829f27e62aa23ebc44d09d61c0c2b38ca31bba15ac24a84910932113c72a831b110a086c14f85c90fae4fcc549421b86ca0c34135821b05ed221624a833111d216ea440c44d074e13ac37487030ad6501c24a844f194622049c1889718c62b1459c8c2d0b96221244bc44d09d61c0c2b38ca31bba14e42b58495089e395434c831b0dca4a943568453091a05b447185b7026216ec19883650502225c46688f909ea2a9247cc1b314da1e2c308876d121e0e241e881f71435233627a8b1a912f4e0c60990db1839220622683a709d61ba43818567194615aca038ddd0a7212542488499089e0c6c44b88810cfe319c8f88c7f08a612ac0b68c3102620e24453d1350a4522062268ca306362204633813118fe12ac61885230fd21ce44664897889a13ac3818567194637742b58495092212642278e5506361b9495286ad08a612340b685b7028e046400a85bb06620d9417b830d053e1f5c4ff93f309ea2a4a3ebcb27163e12ac912838916151ba61d384eb0fae1ba4350889706360a9c9d7844d0dca12bc35a889b022611846e1924d14ce0e4c7b246e9a80e0e9c3eb86e9114e13ac44b93830d32296c2cc912f26e226a2453c6e9114e2cec0d988fe914f11341d384eb0fae225c9c194070d6a1ba4453831b054e4ebc34c86e5050e23e449a8b390366166c0c890bd046607e404692d313ed23e6a0383a709d61a6422686ff091a16dc54d48a78d322da457c46e9a80e0e9c3748a7109ee15c42e48b1f0366368433393f08dd315c43eb9407074e13ac44b93830d3211343748be50d6a13ac37f848d0b6e1a6447c92ce8dd3256c1d387d7280e1ad4275889727060a9c2268a9f151a301c44b93830d32182438c85f10dd2166c30884ab054e113418d8287119a29344534a9f89d61a6437f848d0b6e4c5457d8a9b8b361c7486184810ad5256e7e78c66927706cc99c4897854e113418d814b112e44a488a9359061e1244011930c914f0d2c1918d49061d225e18d814b222a4d644538211112d103622c895b081a440a3ebc3a709d6113449d87d711162a6c27f8a9295370e9c275893b0fae11344458a9b09fe30ba54dc44d09d6222c54d81b3095e4ab254dc4ff16151f5e49d83a70fae29c627b8aa88faf24ec1d394070fae29c2545c4ff15fd29c627b8c648faf13dc2e487d6937f13dc27f8a8a9277501c8808ac927861a644df4445888a1bf2453c44d06364e1c2b2488b9a4e3672442c1b31b6522061879359196644522d6c6b10b590e9e226831b0dca0e9c35088810e061bf4442862e91133a341594885889a0e9c4408503089f1b9422686a106361c0c37e856b089e2032440c3a7195e24ec3498c7b08c2220435b82a705da0ab408981bf202a06cc4428a9b26892216153829f072a221444493f8910b221444586a717ed200e272880309bd22061d38caf12761a4c63d84610d6e0a9c17682ad022606fc80a8881114e2a6c1c086a10d320c6c372862f0dfa2d8c2e486bf105e20042c3866314e1229e1ca88a727f1220604480851102412c1148f6087e30fe41f890fa94e34eac538493b995e0e9c34c94071d1e2a7c63b938312752a7e1d38e8f195e31eca038e61074e044c2268c7b1a46367454f831b275e1a8437288e3095e1ad444d846114ce370c1bc8f658afe050c0b381a513ef4cd44fb4e8f8b9232ba54fccaf0b920e9c6578c7b153e501c35f8e61105e1e1c5364e618d7e20bc40091ab0702203254fcc7b280e32bc1d38e61167615c42e48a9f06364ebc35086e5022612bc35a8461249a0e04922858721a64712730cb3b195e4b9c63d8caf0d6e0e9c2268d231b3a172417685e9211d36761ca849522a612cc2b586f308ae440c2b2488980062222536c2b5056e0a845364d978296119a4fbc5bb13ed31de226831b0962052c9ac803118ed348e226831b0296237c1879359222a44a46ee85411967008c6b64caf995e31ec1d38c9d095e118459e838126be4cfa657c44d06361b94952862f0dfe31ec1d39365089e15aa63dc3a70a06113263bc8df1a46119a5ebc0c501860d12533c31b275e1b94533490985e60b8201fc03f1211224e2b8858a8da70a9c369421b8046086a369ca9f089a1c0c18d8d33065e0d941358aad04350e9e36983a727061cfa369cca30899130e1c58892874f130c1d386d296c7113438182a70d260c6c0a58cb908ce150c2a0808b084a05b4899801d018a02b258ec50921e51b4e2268ca3273e4bcc15386990da632bc63f4a4d892a30c24dfc6090e264bfa369d39f25e62a9c58e936316c50e9e226831b0dca4a94317844d06361b9495286130dfe0abc651850b074e1b4c6cb88f10ad6159c09881b9093214e403c89bf19664fb24dfcc13154a286c0d9806d1da11b4e28586ff1636296c478856b137e2c1c24086d2874f113437f86870a1612342db8ca306361b949528613055e0a7c6cb88f10ace04c429c8a4d13fe4fcc1d349ff93fe2aa2526cb1f164e12ac7308a4c93ff06cc15989ff27ed) (ReplayFast.packedGroup 6 0x4ff6233811d08c94fe60d9919e91c7238c84f53f799c233929fac20b06251e9600d87a4a7e30b440eb53ef8362467a9f6c6dd0b312ce659c8032a7234e442c75029882e219a7a9c1811ea53fde25b8da0925b3fdc4968ed29fef3fdc0f381e320193fde7fb81ed20511ec636687b0a7a30a2c4cf5287806200a4011801b06364eca8bdc6a10f671b8c37e438d870e45421b7c36f07661ecc1c64043808645ea524ca75149206c44cc50b19b660dd40064c4f895e11840298c4ea14f140c852c05308c114b6372852d222939663538e58906718ac1078311061a1a44086883308e140ee23e9286912f040444b503981be01ba811d023202e41540f09030a04740e40f781e5204540e680181e91fdd40de34d85ec991f1bfc288848c94d729ac81c90a50b3a42c2535ca6b206e164c81d4a6b8b2e165485347bb8c861eec3224a3d94d6323c51c85b91479362e0d681af16612b5e6c5865e94d7175c2e485bf1469291e5238ad7035a29aa523c1b1035e291a647c5cd0b86323a44ec925113a06cc4595111a222036a9e5d10524294ef631d82130a354ede18f816ca76b069410c482982fe0c2441453b1874200bc08a53af86e211a41d653ab8186035c250539588e64e5272dc7031cb54ea615282fe82a706040a9539f8c5234fa4ffc031005e27fa9ccc3e30ad50fae07983eaa72f011c0de538f864218ac9524fcd81e60fb425287c7093a11cc22d45518dfe15aa139c5511f99067e0cf827303ad4e1e0228c4ea707011408c537f84e24aa4876537586ea4f029b8c41708cd4dbe13d81dc837f01540df5369933a173454b5363926a04629a1c6ff24554cfe35694089bb3172430e86991bb2198c33092cca67b1a3c23f846706fa4f0299cc47908454cd6349868709c54cce55384f1156d2a8627e8aa0a65b1b843148d2ca64b43142305323866e04fa98ec41f08c94aee25d84e48cf315c430886792576162287fd0ff0b15440e88184dea63701547474d17888e345a98bc6ff0a2a123298ac6df1ae12a46033888515214c462ce85952101001612c8004a61f0854103844c87570224042824910d106560798061030e065210ec46906e20eaa0d3c21d0432069c2104d4d8c0a3532986c0e500dd4c2629c8554a60b15d45db473d8c3e1cf26d2c14b0d260c3a49ec31b061d24be15182fe924f13f474448ef877a428245ac0fb019e00848e486fd063e054a14cc2990d5a24f214cc6b1125e48fc45a92b90d6a034c06785050f9e36942a68d2107024c14150892711de0a6496e4927a5b2249a982c8bb25b223026c5cd8b0d754bfe032806325e71a4434182e0a5cf3b6c2ce8f008e3f1c7c35c42c1854a0c9416052bba57606ac0fc824a96cf0c645b352d3976e083c9a84bb78c562eda967c6b30b6948ae356922a908b029c42248938c2e224a95dc61728094ade3818568a357185c8d548e58632239201ec0e1007946663149198a1ef1a7495d4dc38dca370a1bdc37b21ed4ab672491f6a4fb1a649924dd58d323752928c291051e036a915c50b09190e7e029839ea44f081c1885225a29644c48fb513b8956131489d914a98a7185430f8c529aeb026c6ba51d7810a022c22d51d3810e022c23351cf824a3b8a8e2c12509c92ce657c8b38a37b0b3434a51b38d2633528d0c68709c9460604e8458a2ff0c6c04380890192032c3f893b4a2f703ac056516f8956131a8b4c46508ce212c0c080daa2c71acc2d844b5896212d48aa51538852003289ec16d020235ea659cdef196600ca6a2cd45180d411e01981472749411635a93d0a083407c79681e3208130ce27e8c32845b07ec116458d8a7e328212dd1d30b19070617d81c104b53ffe36f86db179d2ef636e86df17790f5635883d49ffb021c04491149e9f41147a78ffc9eb345540b64e8f81163a3a7a9c187061d3d2e7a590471eb208a48054f4b9e9608941158f529e973d2c1138ffea26702fc0658292a2470bcc16e5101864a2b62879c149112d436e25b91bca17b1bf48e7816ca09705042354fcf84d609c428d42bf850607da0e0d17b0382089c15f4f6582fe45527b0c0fb02da021c6e1810123a2014c0068e8f86ea00ca746c27504413986370916f24f9370e018802d0dc645548c080d71b67394c0064da186f6108a6cecf0720a6079c8174d138d3a344a6a4c27903b135165e88325170532ce25f81491966348e9e084669967119423f842502924432657c14508fd328e01c874298f71acc57c869498ef274c4f4832513f5318e0d68d44949b2934764922b1fdd30b60d681f4983b06b429b4c1385c2042c34a4bf7830e139a5f2c0c501860d0a5b4c2c709c92d8e1e083d91e012ce635a83d495f30aa457c4767809e1d9a58dc2c70d292c1e26d8a9f89aa1a52526ca9f14992be6155803295cf09ec0ec4ac58962059c2334a9f83da078476d4a9b9e162a4682a81e72061299e35a84bb05561a5252dca6714b64ef2546c0a708b129c635a869305b929b634e8ae694cf30c463384ed1915296e27984ef18452936811922b1ddd27fe158837693ef014c08c495b824e335a487c6af121d24d608183d4921f0aac16e4885910a408c0f58eee91ff1a6c8b148f9820205b2471c6cf20e52206242888091bb026c0b648cd81b6026c8ed4897897e11fa442c1e903e63b6a440c38509da427a40fc28b103d)) (q (ReplayFast.packedGroup 6 0x3bc26dcc0ed046e36e2057c447015d3bc605190469dd31044773c62911953b760cb8d529ab7065c6ad4edb89421294316910e9db30f0c407460b807206d6a0d806e8317078c0c58039101e06d430587288393072476bc0391d553b360d081d88093012487d4ecb832e4e5a58dc3ed12451ee602487b88f03118c1db878089b704a426a84db16353b1e07a880b100a18b414b4eb381ea3aca762d20f0a620c52761c1e726193ace13891ec9d5f06941104bf783062fda755d17d00dd3aa603080f101b5354e1bb8d52901f039c03741cb88de072a005c44327290006000800b101d384e2d28e129d4f3a9c78b83c3213d3a9e1db83bd1e4d2ee636d8bb8979b300c5e6832516fd3a965bd8bff064a2f22751ca8714de0c9453d4ea19f8a3adc0958f6892670c644994aa195424cca74cc1271d2b1ad42714bb98dba1b7c5dc4ccf998e30146674e8b8096046a602c04f0d423012740c053023530161ba941495370bcc66a4a918d3e0bac7144937926e405c81881e31e1524de49b81eb03ca3b2249bcfef03e23b6a499c31302fe0c32442c885153524b60f281eb1da924967cc81eb1d6123ce0f881e51d65239e0d588e48e2f153438b80da886b24b4479843511ce24b447984351d8d248e0798078921b26cc4cd89f492031ab4283848c91e724b40f781f103ca3b62473c1e91d85234636f8ba090ff0f0c1db8f1890f303c403c48738c323012438c4af259521862448558907b184c8c88922803f45d400f4763810a02243b247178dc60334064808b010e412a1d6c6f51c4d0ea618b8ffc852718ac8c842618d3247620b8c62d21c5009e2db83c90751007e01380cb017e38dc00f829b1d01007e43f801f1c6e02fc065829303e207cc02c808b010a01ec00b80890052021c0db8763200640247c390071e8e3fec0ec82cf059211a41b883c901be16447b79005075a05c41308716803f38dc174801e8ec7032c05f801700520a4c0db8434803f007c06480cd017e032c8888e370b6e032c05f829b152221fa21ac1eb03e607c47f643c58dbe4df21d8c2a71ff90be60448087054e0c4a090c6872525009e01380bf002e43ea013c02710e224ca08fc0cd0196022c04490d6804f032c0648089010e0be401386870d6646c2013c3c50242009c08f85b707623dd42d543b18b6e10d417c80cb00524fc41d84435819a032c41e43c585f2022c04385b708ce1a1434786930b5616c41d8c861019a032c04580890b6e1f54379840b10f1009e0138def024310d409080cd019200ac00b85b70a9a1d8c3588869076214242ad83a3119e239a1d8c925078a0ec2434c4af0a06139221ac2f902420334064802b002e16dc26e84d91bde15343b1854f124a0f141d884c108c20e8491883b51d7e022c28087e30f92087478143c58b6e172c473849507f10ec64808925024200ac00b85b7074a23cc1fb838b11ce0f1478b4027876216dc17c80c9004e04a406680cb0d660b5c41e43b18b22048404580871d423aa4752851d08da0dc41d88ea901163a940438ea10a3a021474584311d4e10d488e890c886b022c75280851d16033405f802b002e10b421a8ea307422b4c25142f985f221e23b1c0cd01924d0c2a642f98b6e0be435580cd0196445c41e42f9810e022499485b722d61d8c00b8029037a0224043892b11aa21fc45c81b105f11d8e00b8029037a02240428e951dce3b2c11487631d96032c05f81ef05363bc23b1c0cb017e0a6c1d542f99d560be4762474f8112021c0c745f38112021c18c8310831f0c5c18841218b6e21cc0908f010be6474c48680871d5e022477486b1031e23443a782f91e1d063e0658029031e1a44153931e831f332c1958089010e1a5488a85750df6063c49b45f38196032404480870d0a1a3c34985b10ec6021c75780891dd23c3c18a85f290c3032c0648089010e1d8e16491b08e9f032c06488d1068604dc72a88608be70be4468418f81123ba40458f1b0be63c8c06680cb0fa9048604280cb017e005c04480290b6e04848b581bd1d9a386c0428e9901123ba4114913310d207bc77941218b2238dc065802903ae3b7400b943901123ba40f281210ec63e02090c0891dd2063c0438eaf010a3a6406580c9045204843a782f51dad21ce43988718b72170c438487390e6032c00b802903b23b740f29439837a3b32a1bc6db0c3217b20a9c02f097a119c0a98464a6b7027c18c862d04a2094c10580f526b600caa1ac319046e09bc88a817f01b54fbe2e893eea36b46d41ca84b3258550ce18c943304164ecaa19c03302a24e92207c40f0a8211923e9c3190fa6093aa18c62d051e49442dd840f08b150ae107831911ca4fee12880ed015508ce66d942b1ced071e312823327f6071aa17c27d0a3550b62088420a8570f0c72f54298b9216fc597519f8c46467aa13c0e701ca38220e4c18b03c607229b3c6a71ba64a9a9a0c069039529564dd8b29035e2952559d36726822acaa12c1b11291508e34f85e0a8431a7c2f44a51835e2942a0fc14b15793d1630e8f44a83b18748cf541b80d20872a0cc62527f1505e1078d328247062c12c8122a82b112c1d254138c3a15bc70353218c2e4c82a08c69f1479502e35982e4860307ec18054098c5615d428d5207a40e30b2306c60d0f09501619290c1069607e49774679850219e2a01c6a121c5) (q (ReplayFast.packedGroup 6 0x327e3168c9e9f5b18842cc4f9b8a121592443c88721513e661ce83a3009e11627a5cdfb105d39ce2c48e730a6d3d0663f8137132532be64d863319392e1e23b84a4963b45a420e80db156b152c6574aad8d3e1ab47fb8694925f0424158490588e2108413b8644916b133c97547b580a61ed2453c503001714fc415800b0ac9227e27280ff1005167e2e1859e90ef085c0d4484183624c1c47d482385be0b8413c8ecc8b170a2c82a453387fe14cc2c5481d8a0e45123fcc56f22211dd6257846100a60e84017837906ea137c272818522e604a4856800d113519d631491f08b4b1a9c297c697241514a68d788fa889f06c4169438d8dbe0a9433a4341896e330a169c69d0b361824308871305a50bfe31281b310021e1c169d1af0b11080e7b7868f26e106ee8fb8e73235506563e78b86831b1a748df40f783420ac2048c1950d421bdc0c6827d030e49740808087012203dc44a89f708b503de37886a10dee16ec58e92eb08b902463e081950cf619dc37886a10dee19f40c691e704fa061c92e8091063e0404043847d037622543ea898f01ee4944556852e81ef0da491882c909ca458c9c1820301ed0b0e8dc80f683771a8437b8101030e09f423e853f22aa0c2498f87d4832b06348f3827d030e497404891d1026211f43188539032a0d1c4c7814b060e4a2c38187c124b61ac4309939f10821a5443884a909a63fdc2b5848101ea126c81d83570376309c62f8c4b058631ca0ddc703037648ac1a085b705a6148c3f487390fb60bfc60b8c3b143e0e3455442ff898e0e2c55a42d3956231642278f4a83770b440dd865b103620743f388310a46438c35d41bb98fe30c462b81bb18cd0b462e585c918610b0e1c288a68377148c1c39134832b09f40c3925d012204041978f65031a479c8e881950f82210486d82d10241065635a827d030e4974048831f02020cbc7b2853f0a5622440c691e723a204c404386310a721f0481d88410586384c14f82d3055213940ca84eb0b6e4e0c4fb9199040603dc17f86bf106a1c740dd42ff89d60d64294911f064606ec40d88230f2a1c1c17f8ba117564d545e14529864606ec40d879517a224bc59e420387d212720ddc28106b244ac32e41958226133c9cd418d84fa061c92e8101002a06340bc814b068e1ad492581190a0a4ae20c6c7c124f60244381827d030e497418f80c1116a3eb4315911b04fa061c92e80910e0622d40ca8fad0c5617f48e882030b4a018c00a835525721dd44348023002a06ec0c642c3830e09f4294814b1c260b0c1a3477582020cb628781188407030418f847d1a5a48f437f87c11f5a2b4c314862b0ff2128489b8368832b1f0413e847d00ca1ac43dd409184fa061c92e832d0686052c0a3928b0d6a024400a806310d204620c6c18d120a227c27b8f4a831b01940308e9110ed024604887c081bb11742114091a3ce0cb40c3827d06861ad437282a726521bdc420869504fa061c92e8087065a0d0c372814b028e0c2494591e726520a9c37b92f7273e1bcc06e82f502ba134c26e84af0ad6065407a849b13ee40ec2f59217006600d4028809105923a82048cf4101223a444fe8fb2812302447cc81ff044e3e6a048c229031a02443ba82029e833a444fe8f40a42f074c6bd9216a65309f40c3925d0686052c945832d08fa0c240a386e5054e021c81d8575113611c498f85bb13ee117298fd2ab084549760b693b724b9479e0c3827d08fa1ef46b68087276e1fc2896cf550afe44b48f3530b85462222649c6db192540262d3936e9e2711e48044a019e2a10c478949fd93fa280450752eb80a64aac1d152cb811a089c7a7434180a235ec08b802d02020d040b65293960a497e57e8dc787162bfa500cdc713fa0e1450049fd93fa371a3e1c04f0f85496e38191c8a46f47b41f95203864a2f6a8f6c47308453b6676c846324b5474e025816ca36316643348586a3071514273517d8c46186464a4cbd997a452a0aac10102a945d602592ea8157012c05551338d5247da873d3451615361e06c827104d6361a501c47104a211ec90145c1940616e42e08a009407280c2e58a348e8f49bc3a350438a8632ba7d3c62924bd087e0188219043e09dc89c44078362101c15b4eb589de2e5a748d0431d223ad40f18fa69d2307b474850439f363ac40f38f989ff3011c03b4ee58c56083c18c8250925b1a748734925924a410c81081e31e5d24964968ee503e23fe2479d13311e62492899cfa51d82078c7d75117957a34cc19781071b9e0b92888c38b1fa9441e33490d4a1c7199c3318c73164e435e51581b1246e0aca203ce73080d30b61428c2ca09718749f75049a7ba1972804c3750855401e298940a90cb21941864f5b8a12139a7aac02f003a0452623c08b00ca09ec6234f4d88e6111c2044f0f9e1e3d6c7a682251ea9401624a845c9e3f06048aa4a9f8e060c7c1b148879d4e0f3c78f43618d3e1abc380916b228a4c2c16f8361110e2a7a800c62d09413fee30e85b90ade196c8c185869dbb019476e4fefa20e4e027f6c1b114650d5e315820f08e10b36166835706893e1e8cc83931eeb00cc2be82171edf105c3fd4f698c5218b42264f478d421bf2546c62d15193c8e348868305b93c6e18f83649e1f3c3c824822920193c3e115822720013bce31e864508f611c2778c0850636) (ReplayFast.packedGroup 6 0xc6419080970fee13ac39689fb0446236c5c98af7177a44fc5c785cf0c4606545c248db863a0c843fb84eb0e5a27ec46d8c0693d7299c08a48db8e5a0c7418c809715ee0a8c5de913f11b61f3c4f585d10c4627b24f5c61f17bd236e46d85d10bb62f5246dc9eb13e9166e18e88db0b3615f439687f709d61a0c926880d06f2429c01980ff1dc5166e2cd83212259166e39687f709d620342b68af7063a0c64190809713f60e041118575177a166c5c78bfb0546185489f459b8d3a18742cd86090c221c4c2c385c918e92bde18e8afa93f712bc98347f98c3a113a396c7f709d61fe4396497f8c76232a3fcc09706420c6418e853917e225fc5c48aef0ff225aa4bfc97309562e5457d8137165647da3fcc1370ff11fde42383210fee0c74853811501fe12bc98388690d6a25861768fc4908f0c8408b47f982be1d5c3a9912f0fca2e72270c4af09c11fde281850b012e0c643fb87f9108e472c5e8913b18fd211e5d8922518b11fe658f8ae922762c9a3fbc32112aa142c1908503012e0c644bf87f7130225848718e848fef1d848e589668ec338b471e472d8dea159a351d36d02bd025e3fc86a30ec213ac04b86f506321cb468987f70dea1cb49a28ae9163e1b7c65447f9812e0c643fb87f88ec31bd467586a28e5b140c67546a386321fdc3518af716591a8e18e872d0d462bea396c31d06321fdc04b872d0d6a211c3b089fb0d471cb435a831d06321fdc04b86a3108e49a45a382a1124d27ee8808ae88ec31a5c19f89fb0ec22bea4fdcb05172a27ec5a64b058d2e0cfc3b049fb8dbe1dca3b0c76105da3852423cb3d180e2f445c1869d112d1cb625b872d08fe025c18c87f70ff21a5c29c89fb165a2ba436f884693f727ec57bd269178527ee27e9344912f1b7c1928760908f13f4885472d86420c6408e872c8ff32cf49348bd08e5b12dc1908319108e13a204ac72d012905d619293a8812f0c8418c80970d5a12dc2c6853f0a16225a04bc3190642025c3fb831d02ea2ba418e831906421fdc04b817513f62ec437a817512d21a7435684b70ff2166c2f8913f0c221b5c3388673098a13ac24685b7031a2e8c8888bbe8ff34db43368bab17860ad40af878d242e05940988707086e457423f41758dea27ec93486df02ea2c7c34d83c5a6c20f120bacaed15e62bbc34d859b0c222c145758d3b02ea2bd457b85b70ff12c1681b87f5090a13b42ac49fb896e24062839306812f0c8437a80970e67240408b4097863a0c6419087f70e66025a3c4d069209e194483747338a0e045a04bc7330d5a12dc98f937125b6310c29c85b70f122bec5969355160a025c4de47898b6e1a747ff89fb0f1228ec6428c95184e0a2c64947899ffe4ca43c48c891466316c0d8940e8f131a743c4844f0916281a4fdc9fb089e2ffa994c69d0be244fc36b8673054613145d084ed17851cce35686f502ea4ca40ba85b71a764ccc9c7939514861ccc51f53959ffe4e542278bc8a72b0a2c34e83c4a71f2ccc9aac69926aa4d8614589c2a6ab0f14574533395f63ffc0ba85b70d3a182438989fb089e47dc5c74c3389ee30ca507c61d141d4ca625b9371108e4ca41f484e4a65312dc9b89059108e0f94272531f908e13923fbc3210fee045a947d28f16654c66145848b1b754be630e8c4aa5ef2ec49768bd0988714fc96d4897908e138a3fbc319064212dc9fe87f7082e185430e8c948fef0c6419092f90a0a1bd467592f71202187c75388970a72315c5898c43175613f42aa87f723ed4be637a92f71202187c190831925f24d2c275931918ae312c6088b130b9e3f642c28fb6a6330c6419092f9099e4d2a97cc4b727f94bde18c83210c3e4bdc28285070bd14bde2db84b725f24c1c97b8c56a60f1ab462784e4a5f312dc35a84e501fe3a9a97bcb1317560a8c1ad86a716b90a6614c924ca5b712dc650884709c14ae626c884719414a3e97c8c5ea517225c7534cc58262331292ec6212791492e3119318a37f19d48df51178556445a43fc3c110fd21c6350887082a7104c0a94833863220ca116c61b045935d618f8d749ec31b947b0488b8a1e222a407c3d9101d462607a8b86838346240e0523d8af24ef2915c6e1271d06fe0ce81bea07300dc81c4d1788e6345a6a6c47b1a99450e0159142a14f12bc853516d82fa45b27f2c3b71fc9411e18d9046a2d312dc8b44c138556304a5d3c69d174d485e34d92da9ec31bbc7b0520b8dea33aa8f7c61b27e545fe31193e6922b039448a5143802e45fa86dc6e321b539863728e609a730aa49b04099813234e284cc05122853a9e08a811700a63482443c04f06ea112c1d0480f807207c4407435386a60d6437e43cb8d0a4a3a1dcc3cb1d4e0f1c1df83b91e290f2e443909907a20f2c78e5099a12e0f5c7884887910e426238dc71b20f547660898111144925961f683e70e691cce51d86990c66185436d85b723de1ccc99091d90bda38342cd89ad07f610bc40d8481142a197431689650cf147be34c83812825479e13c81dc923b1a5c48e51a3871613bc9fb4b978d2e16645cb87390cc6468a725ce4b0d7d473628387750a6946fe22691af8c5a47c289bc2811e35349e5cb86b90cd24732289c5131a4d44d60ea91ee8fbf1c0c18f87df153d44ae31694029b23364435d511b8642029c854d13d04a53ece35884af09bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c522f8c31d06320c8404a805b0be21b7429d869d0baa2e244238cbc8be319544b8405b89e2088c18e8319064214ec71e87e10fb21c2c3fa93df0dba1a7472087e10dae1c3438985f123ee0adc02d895e8a77065404b832106320c7429d85d50cae2bbc578894d15e61c8456d465786320c8429d85d5032a025c5ce8657137626e44d889b70e4313c489d45858b0a4f6c58a46578d52236c32b46a98dba1b7c570465785161fdc56f45ef8d3218746fd458589f613c457f45578d324c8229dc0951679043e04a810f167a0c64087809517a2025404b810f18fe489432b4433a44a31b21b7c4ab1c7a36c44ee84c709da14ec2f784330b0a01041b7410f8d52195c2ab9225021d155e08786a9032a0c8418c831d0dea155c39f87d10dba1ccc2db87208fa31b743998d3b0b6e1a743e88b3f263218744f047d193ae1fe45cd473f971a1b7469d8b8509161a745c7861d1ae1155e08786a90dba1ac418c831d0dea13ac24685b70aae2e3c3fc89d48aaf1bd435884eb091a16dc08786a90dba065418c85570e43277c3fc8bbe8aaf1bd408786a91a760c8418c86ef0dba27a4275869d051640949be87ad0c3a18543838b9b178a13b42458575175e155c4388c4f0a724cd2087c6a90dba0c6418e810f15b626c457183c585161a6430e937c821f1aa432b81370dea34ec0ca809706420c6418e83c516062bac3908acd021e1cfc27584f113f62bfa39fc1371f0a44ec2838afe878b1aa432b8195012e0c8418c831d078a2bd418e83190642025c0ca86570d520f14594831d06320c8404b81950cae1aa41e2873f09f62ca21e2c7d1128a1a6430e83c4928b13ac57984ed13f62bba3e8cafb0fa2141c6278e6a8fa31a6436e873f162a12ac1c492568f0b18742cc473fa63204dc39089af021e3e1489d8507136d1c86192872102e91aa60ca809706320c7437a873f17162bc45f589f11a762f4c8fb86a90ff91cfe37a8d3b032a025c18c873f0f0a2ecc60c8a2123ee01b43c5876d18d2174c0d887d08f0b1e1451589438362495415b47fd89f64d723c2c7fd0f0a28aa3fec6f51a76306a3c2c4fb00da04bc8998bb48e7f2c844dc86f51a761cfc5804657812e0c844c18095032a0c8418c831d0dea195c3c2896312a2261c69d8977128e01b44c281b10ba614dc3c5876d0fa30a2c0fb47858dea0c7418c8321032a025432b87850dba1f4469d896713161874a128e648fa30c7418c8321032a025432b87d10ffa25e2480cfcf10151ff619084fb263225223e8c3210dea0c7418c8195012a195c3c287d1120225d427d87fc92030c842ea47fd928a4c644ba47d189e21d844b4478592a634ec4a789430e7f13ec98c465792be25344b8896d05462534723865592d6175625789008b371a9c1ad412da29247da04ac12d0ffa025415186df032a025c37d91f70f0a1f948e386550b3617541ad86650d4a438c09b913f1682149c0fc83fb0bde32243e88c868bab1754096459ba3ee1c4c41c859a8cab065419089890ffa02548fb8713107204b42cdc4f9272504b63fe809505461b7c04b8321025a166c8fb878d0e0e2e0c32a865712f614143e784af227e1cfc27e9309232d1cfe4ab862312b1195e8fb878d0da20a8c36f914b227e187463946558ffa02548fb878d0da204b404b86572296195232bc7fd025a0c84976809505461b7c89f861d12f919569768c588b371ff404a809723ee1e3436882a30dbe44fc190831d0c3a25bc8a58bec8873122432f412d832a321430e87fd24d2025604a87fd0632065432a809717661b740968b990baa2efc30e891c825b1f3c2cd8bbf0b92247204ac7fd0632065432a809717661b745d680950c3a2efa04ac6970bda1664417912f0fb64c045df405b825e04b40af81650ab2039c01c805b0872025232ac31d0632025c32a8b8b09fa2e3c36e873e8cab1ff427e8655069e48443d38667248119569a28655268a1afc41b87070cad2f560d282488ffb0c645748195165a2e7404b87fd164d2e9632a8dba8ffb13f436f8697229632f43ab870d10621ff435f86530ab12e8e2778e3c973b0c844aa41598a0a045a0abc3e31f99043e0ac810f02ae06044ad4b9795f200cc2be889a972b173c3118b968caf195c2ac4b3f891635c2595c615274d211e30e8be28a4711ec21141958a4606544238325054a2cac04b8321167e2cf415a8785238e3d049d44b3f8a460654423809706322ef4190869717062e541928955164e04dc9d487150f2a18243d38b3e972b1a9c19286bb105e1e549d48955026e2c9a5c1c325054a0d32423c523012e0c645de8b2b17a21a9c4238ae905420d6c89f8b830baa2e825c1c7cf0b3525762a285668a47148c18c8321012e25745a34b3f8caa0d2a4aecb6b12ba489456c4b2b8a460c746c14b058a8e3a6257bc61f25f1299e0ec8dcf04da09224b9d0a7022a03fc4b949eb8c3e2c4a4b9c6b510d1236e593828b22964b441a747f78d360d3c3d385ed0c3a2b8a396c5c924cd046e017801d0235166e30e861f1749148e3fb84eb06421be43778847214e04548e789ea832b1bbc18e83190e5a2bdc2cd88db0dea0c8404b87f709d627ec0ca8b95180e0ad43c287e512e62fc409b85670a72148c332835a91b70a7c15082a314cd06562cd8af70e5a0c6418e86ef11b6065414f82a114cf226c59f4195863a) (ReplayFast.packedGroup 6 0x1c2636d8c2f0dba0d0460f41c78dba307c29f80030dba307c36d8c2f11da234461381c7082e18a4661846b0d1e12f40a787fb042a16ec7cc9058838f305c36d8c2f0dba307c468866918220e2c42f86ff0e12215418b831912f62f6c5498b0b050e023c0d981c690bf3044330866918620b446d4911086071b6c61786dd183e234443a88a309620c0c220c88306124dc2181c6dd183e228c25883031846217c36d8c2f11da234460884890a0e4d2c2308e1d08ce014c1c0897b026205440e7844110cd050623e8140914721d418186db185e1b7460f88d10482105c44183091bd1220e31484171ede117c2ba87c090eb217c36d8c2f0dba307c468882910ea329443dc507269521d618188d10dba307c36d8c2f10520902433c357152520a666190290d1e20a2120cc27182e308c608849d073a0902181c6dd183e14fc42f86ff060614442b343038dba307c42f88d10e120c0c2c64709982e234436e8c1f0dfe1b6c617885512f61a7c36c92a50ee218ac6088c27073a2a4c1c5808f19f21c242b4485f9862217c43384fd1845219e43386dd0a7e307a433c85f09d61b7460f88d110ce4b8460b88df1d4d219e42f84f71861217e61886e721cd090624482409053105c7b7882908d5130e60a84c3184921760018945263a00ca42ac86725ea18043e6485180060e849b881511ee9190e34a81cf8006073a14cc28b209109061c58e44847318ac37e41b780061f3465c820b128903ee164819e81a70e4c2304021800618ac3c6820f06ae117c34889331d6500565008e9680070054001802110ea0462068c2a106b5033e335927e8007000c43d40c1a0fa40bc2ce909080cb1c0c18f8368804717a449b40038006008c47440638c323932011d23f00460a62030c1e119690096315851a804727cc42a89df004603ec032806300c248a4012910f0cfe19dc17283551d2100964ef885513f6034c06780250c2618ac3168425018208e41218d3301a220ac8ed40d190be21749f788508183009431680d30c5610944ef870310aa48a418e89fb019e01940308021086a17840608f1b065e03449f1882b22a90346287926c8183217c42e904b10a1008e42a89df0e0603ec0328061002a008c32180c1063a1bf4120898281830344060806500c200540118297036e2932321c06500c619fc33b82e084834bfc06980d100ca018431582410c8624dc96785e090ab27c446189fb10aa23044ef85d70e0603ec031806111060bbc750927b09d6143c0b886bf117a22ec925882e9107230430e85d711064fe445149fb802a00840ae811493f31b7429749f381a2030414b806500c2005401181b71d2127c64f882b905dd27c6284806300c23a823abc7390ead277e0119215246621ec03280611d21275e319925c93ab462c3918ec293771464211452990021e1c294459b8542166a4d8c321014e18b412949898c3a16e44c449938c46468a14cc505053126262b78e02930f0c947dd4985899e27da4c1c1bd1499192e2b7864a92fb1854319865a92f307b477049778ade16e42c34975842e44524b8c20f19920c4434882a7030e1d7c5db496f8d324502477c69506164ed243fc87f1e5223bc855496d995e42524b5c6910d0e1a3434985b123e642ea47bc42108e209dc9da487f91ee21fc7904635a42e0ad4336867319e9120e31a84830cb525a63508935099a426213fc43104fd259e5598a5492c7193432c906092bf4a4c58b8385161d25669e88a7c8e231c44116472d8e5a498493385cd1409255e1128f4892a301f40418f38862b0c548aa458b8bae162a4a7c3190619253635a84e51dc61a2c349894680bf0db402f4947a08a2ce202fc05f08de46a24a2c4bf097a00ca46dc62d200921964d5828713f1211e40580d906dd1ff608292848fef25fc48247e586ae11ec5db404d809a06f23f0c6df17a11f46315857d041a146a3c6c319041e1d922d9c69d0b650c5643283148a4b02242924005878600123a9c0c301ae12923a5c31706191cfe9c289c30e6706bc0d88a5e8e4312dc271470b8e8e177c8474657a1264c448184655a16a193c82d462798ce13c464545d5867e4e84692453b95f246f2219c0cd083a11ac23387bd0d1e109a1b7c0f5094906561c592e92221043e0c0847922ae00bc72940a988b202a422b4097814e18b49614095812a31243138abe812b18943118a9c80b7025419085d51326065404a80970baa14ec18c805b08662f0202dc095012e175402d853b0632043c32a92551451043e18c810f026e02542ea8bd0821f14ec08784c1012a025c2ea869d0632057c3ab87530e1a44bc3ed87e5238e195436e860925ee14dc1b78b408cab47dc5dd410f812a0c8404b85d50a76043c18c831d0df21bbc32b86551776279c36e82f30e160ad489f878d0e961ff45cf87cf178e188c5d4470b93ce12bc14f82a1168a1ad44118125270e045475b805300da1de45cf46558baa016c04a80970a761c2c32a8a288e17489429d4657812a319c2eac3210baa045a32ad25523ed16f62b7884080b714ec087819506320c7402d8b8d17ea2fcc2b785bd13e5016e04b831d0a76043c18c805b17de2e2c5f689f10ade16f60d885bd0c3a39ca2f8d0fd1011016e18e809500b617c45f384af021e30041118b930dba14ec34e8bfd0c3a16e4a0983810ef211845ec84eb0916)) (q (ReplayFast.packedGroup 6 0x258e36d8b6d0c2e14bc352896316dd2cae03583f293a32e2436d86150b4923f65958b3b165623f45c489d116ee06c47db48fd965623f459d4a378c3a28da67cc1b1254d33d634b8615277d33b612892b504a52cae5c486db165533ae0f38fb499831cd44748a8c9337266c48681af1495324e6608e191c420db46494ce589162a5265ec63d21212c062458c3c8a27144c8da433b86762c025d2c687174932e635b82d0836f44740db485589de21523b8c6e30ee1237618e88dc990f142c67644e18a061382059c661190d0006059800097e71c0c2b54a03899a2fca4bbc61d12ed090618c824092a301fc4a840718dde1bb4129807104a10d86501851a85cf0b9c1b04cb38d3246c24c9c0bf13250dee017837a99531ab48e649fb810a27ea652c61521fd2aae25b8aaa8a6718642994c9387863b62643c6e7220d02e614092ca800302e400041c983c60722058ce39016127c6315942a8be717cc4f8497ba74625ea63dc01d014a014c9614c7986ee0e9602983a498eb2e2429749458dc637bc4a24c6d801a3c4c27449638d62306a32ac9630ca931a608093b698b30bdc1864ad58de61bd41254ad195aa13bc5684c4f80d24eba621c17f0ebd30be1ca845c98571a9c3528b74829f053c615846b0d263d4a615c14f08cd25ae33f896a984b1b7c36d89e4984713dc62f4c1f8d62141460dc4af113d306601784b9100530565b984ef16c9303618f8bf706c92f2e36f86db17952d8e3168f46953f0bbc54f48cf8a8e31e2013c027119e3c441e68f1c95272d8c78283c920f5251625b8a92829b25140a6846698031a9c15084f71d1120866e7882097f7027c22c410b82160b7a5f5c4bb17d52fd638190de97e704144fb4a438db6290a410c1d904da092a3d7c26d1041128e06280d909450d461a887ae97e334fc5c34bef895e140c582413b827600325f6c6df17612fae35a91c497cf0e4446f4be3834a092a5c6c6df17192f7e8d98ecc97b712bc27443f18a0a0fc255ac4b71569069e0d3845e97b3127c07a813e97a712dc2a5895a97830a9c197844d157a34cc8fe9006977f14147d941c18d421b8c2588694827704ec0e04bbba14a00ca5dbd1e307e92ed6025825297670ce419d80da975f10a41cb80a525852ea67e58ac0974b1a4c16a84e8974301ac5cfc05b04a10136125804d049d1f0e22b87c308b12e768538503074220325c4c5c917112e6e441856a97331b7c93e4adb8dc22b6a5cbc38f08ad103e2a08465081e4adc20c841d25bd2e4e71292d68ca7194c5d24b8f8db632525c6c6db17892e2e19b80da9713175c51d4b8586324b4a5c1c4b915252d261c08b458a0620325a0c321014e05b259fc4f71d090b461688c309673309c585861d27de281a594cccd114d2c8e3818f1a85a3023c6138b5105a218742d247df9caa1f7c12f42d185a2309a590c6390c76036a58ecb1d16922c749018b84963b2e841928b5096030a9c0c281811d8a0b9257fd1fd05c92be634c8e068e1f1c3c94e4af38ada4a52578c61f0c3a3032577c14312e12bae22a9364886f073c2134015802a3c9421784371d352b868aa93b683ff3d8c01b80df03fd2b7e4ff83a08eaf0c843ab4135826a092a4b4c1ab1a5d000e00189688a4b000c292494d800625324a2c0031289251e001894695b7000c5cb4acd80064262219c003086514ee001853a8bab000c2ea4ab380064762555c00316391f7e00187de944b000c5124a9380062aaa53ec0031de1295600191849443000c6a94a0580064c6a500c0031d6527ee001943493e7000ca1849f1800650ca4efc00318f51c5e00187169327000c9ad498380064c924bdc003276525c600192509267000c65948ef8006411a476c00322d123a60018e8e8faf000c3eb48df80064b122ddc0030b7523460018af8919b000c46644978006125a461c0032741230600193a4917b000c96348bb8006491217bc00305ed228e0018d6c8f7b000c3de40b7800602da0e6c0030399036e00180da9107000c8654033800600ca43dc003218921d60e78bb690cf327c33a821a8ff317343fc485f8c5a4afa42ac38b1326198c33290ef1fa921469258ce48e3f13dc38f4833863e4cb2388c71124851d5e31680a704a119e638e861d0cf21972388c71110111c7e92591948e13187429746d9a146427428e8f908a230c644b8430387260e6c4284241841e4d441ab41c78c0e4452047c6dd183e071c25883030db630bc47688d10db2309c047841719864dc470e813102a220cc4bd8a9301620234288885f0096073a058c0031f0e0e6c8cc408f8dba307c0e388d118220904611849d09121c240478e1d10f61c7a047cc1106061b6c61788d1106625ec549808f1a0e012c058471f98621b7460f81c711a21b9c70e934b26e62c2a384c241093a30446118489184e1b7460f81c7096211949a5850705a217a473c42418dba307c29f82408a230b4436e8c1f038e12c437386690a2213ac230838102c61d5c2c3451198622c8c6ec42418dba307c0e384b10dce11949a584eb0a22439c61841c78dba307c25b81c7184e090438488d10db630bc18186dd183e105c42a883315261c7c36c866d0dce19a442f8575185616e458581b31cea0aca42fd3710d3e105c3fd8fa7042a23bc23e86ab0c89215618d8da51b2d1c7e60b866b0cc230c452d82d10e3d) (q (ReplayFast.packedGroup 6 0x438e93a852ea1bf263c6f350cb87162c7a864cb1f071613dc72550918c5635d44728ee50fca27ec5774b4996662c4c4e185d116922cb4430c4fd0d7e20dc383886096932c4c59989c30ba22e9c8488b3b0e3e2c7c5a48556a1232c4c599871f163e41de35086e88f3b03143ce836495df083c120818f170a11ec5774a85950a2c5256ecdfb15b939763159090974f2e9c72e8e89171250649f789ac8bf302cc2fc852e9cbb2e9c5c489c30e6602cc7448697221202cc2c486631cb94186588838b16312e9e7448b3314762b040d68ba71d122b045998a3b20ee2e24830850f17e612041428ad70cbe199c864881aa0c3312c5608e891712418461350779666308e5c48c5f184641da5d3cc8509fa2e9a864c7872715418627f9060a18b1aeca0c8920982f0e2c1c38c16a17326b451d9419138542d68f38936a16738ac9d350af863e1eca7c8c28b1f21428e59d90c9179d07460e88820a05f012c817509d83a60b9284dce551106409a84cc00d06aa003a269c56909a615aa84acb830d2613a2570cc6915c13c861f28f20a1232ad46ba832110962aac4b88209049520961778824a0fb1c14a015077a34a470435c5073923a485c9b544398c3e10e2838c0f104a541be36e93a69607121c9d68b02a0c3121c9e65015a02a3c1c0f69052a0934e9c823c6df13d14116490852ea0871b6c62a50338302036a054c477015107466e781d1026940c635a869509ca0b2c006502f9d9a02ac062822095ff2bfc907502d84be0fa495b50278a122fca803c4ff09ee305a7fac7030f653df62798f7c950b13dc42846438dc2190a518c0c327b10d86106836090cb2a144324a1d946213c450e4a378c2a28da7eac0bf01960a6c3b14f25808a3c9270dc089010a02fc0658e1a9f9b3c948dc4fcb805200ac2bf44a38946202a542c28b15093ede20880da902b173455f4301a20a2052152c2a50601317650e85cd18b930f630f8c3c950b0a145424a0f8c3e283a4f3c9e70b9a2f1a7d9c6210c3a26927ccc68f08413c9679290fa9f230a1c4cc4f87892a47b275ac64f045938be1c48e2e988316ec22c4a278c2a289a436d1e908b5166643685989603121c58044c39882130a3b7c6990edd27c628d845f0af6108a4bec9f100963b9210fc1cf043e00ca2fcc6631d69080e4be91590bf105d60ba820321813e1620b91811555080e0fc8131040531fe36e8c7e920b477c20b89049eeb0e2c92791109ec7410c06d4f59861a0d147a3c30d02fe445208dc4cf02353d0659084209e73188430e8abe8237046c1d14f25893615aa790c3e10ad517ee2be85fa9a4f19846934f13a592116a2fdc1cf0bf602246b24f118a7e217277fc38f0c52105424a84569de3036496046798b7219e25fcc57b043f087c74d432597862fe41928b728c07031406386448bf718f40e786030bf6032c7574ee18dba2daa766d3fb049525b62ef874712d931066208ecd18b93b662e48854843318a43fd821908413b361c28389189131061c38389187130866208c209d8b187c30e8c489d7f1bfc200437f9c320dfa75ac69925993ace15e824d061d3abe2bd8d65221a191274dc4150ff53a663198c909d2f0934662928909d1212e20e884a88332ad420c88ec9d1f1b7c5e44e898c422a5e30f861d152d3a1645786ba9cf30924129862b1d5d39d63148da49cd717a43968e6a9a631b8c37686e1001a42c46984e458bd23912739c51f06dd2df68578b7d1e5d39ae28b8a5b211d39963538eb49c9b18f461490928b2f17a42cb4e478d6228942da4e458e5a0812716c4510ea63d62710c56b0ace03d423a84a09c3b200c01791029c33459c01784289427284c5204e158d62227a5c1c3d5170600ca701d1ff120936ee370857510e136c64df84f5154d36a62458487141930866078489184106a60d485250b6910de213862e84af4eac21b416f82de095a20cc41901b5165e1e682d08b2b36a42ca8597210536a68168593206510de250847714aa033421b4257a0fa095c7834da59de6146a6c1c49d004d086613b82189adb35948768ef30af644326b2c51b08be022c0e7453d8a7a35941b2497992f2494c76881e7201525e681389791fe90e8e02983a29aa70e7438d4d3188ba1022691cbf10b5d21fe13e91ea804f009c43f4d07a4ca3c2a413c0f5104d2df61e190b6952725c412443b786be0ca41db832a879b2df454983d9079a3bfa549cf0b079e41da514ca9314511c6e38d8d0724c63c120b7c16f1e0a0efc780416f878e05ba32ac6552172417c32890b294533c2c84683c32101284e50983ff1451341e83883b71dfd331606c91c28eb71d6c32f4cbd995e32f2659cd4905c12df68468f0507a641ca3b5c76b03ed20961b483631a6209bc4124b77895e2dc6356889e832b16e42b7819496df3b0484d8ebe914f229c5a248fd896223f41ba846696c3351c51289de96b726c43ab826b1d5d2d3e35d882f106220046594b2982964cf24e8c089010a0942131cb291689004e673889313c6098c0094963864a1e4a2aac555198a057a21fc3ff087d23f62588d2324b1034647e896301a213fc27b84fd169e2d845b887cf168a307c5ad838116fa4b645bb40d192c61a9c5c480d11675258e4e888fd09ee2d9447e84fd09fe27442758b8912c62d445a283810d2e1f3c60f88af0d764c9c417943716ad) (ReplayFast.packedGroup 6 0x2e6452f42198c52345c3fd82190842084c23b8b210c8909f68cc915484eb04dc72a870304ae1adc1a380a70c5a4edc13e840f030209d48ed840d0fa60a3c2dd4275814e4edc0c0862d1caa27cc2959193164609d4620440f8e064adc12f849507d617a472284b302e109f6053862d0e06449c9db8c6921ca39543ac840f030209f48aa89f31645103e6618f65153d0d1e12b834709d62fcc24a8b3909e60e9e58f941915510d1e09b83470d7e20bc3c382ff081e0e9c53d93850a6d103e1a386bf105e0bfc3ec81370e06095c35b862921c211042078a9e89670bbc7144347826e1c0c18f86b7068e0e9c412434792421ae441787d9026e1c0c12b86b70c5243842208347153d1106381831f1049103e2208aa91c7a2ac21a3c441163e38f4593427d830e0d1c13a827d1ad1095e12b897d1691095e3c284eb169206ac30e89210d7620bc400858f070220345a481ab0c3a248435d882f1002163c86a8571167615b487c878509d62e9c09b9061096618ac4bd91f917e61ba4028867d037a066491e86d308e2095c2078f8692f700c46db491d8da61f5a3c2cb490356376239bc4fd09ee2eb2259cad10d4e2a12181cc33165909164bf88ee82eb091489e415395ba2b620a8cb73182a13e43e78b50816312c471c86a1062e18a43e78cc326e23fd4181815121ea03bc05841378b9204dc068873702ea24740a9941926ce06ac6938319041e239477284b3010a0294461897b1de227ea0a9c6a70d7620c434c8afb0c3a054c52f824127da2c9a0a9c6bb106a1c7441788010c5249740a990c30c62105c2408fa70f0a115a48ec17501a21cdc56c941914de18741208ee1123915560d5855482eb05d42cd8175132220bc35d86610cce187489f49918bde2d1a3c2c38115e505d609b80d10e6e248435d882f10621e544c88afb02ea2ef434c87849323248435d882f0bde2b2a0bac17515d125fe10b897a924f1a9c56e892082a71aec0a9882e860712c4181905882a7506493e86dd164d04de2e48136803315d43148241159e105c0a9897f1dce3dbc106803300322c8424b8bfa826f04dc30b86db208a185c74d41378e6e357c31689d30d422bb459d899126ee2e04150813724b6249a09bc6a117020a849bb8bcf026e249e4938c88826f0c748878ff5240a04dc63e4aed9abe374c39b869912421aec30e882f1bf62ba41208ddb164d274e4e98aec8eb31b8431690bf221e19fc33d875893a718744e94aed9abe2cec7038737163e2bb4596861d048213bc8378b269c0f1b8439b862d217e443c33f867b0eb22bb26e9c61d1d352b1ea0c8ac69abf357c52f8625269a17e26afd4191a4f166c5374aed92422ba436f870895bb50645374acf814a0e5c8cc4241882e0d5c120868f08811d661078b670fca1d643eb4a4f905e1dee34c877a93bf083c982863b1eb127661c48f7c936b1b7451547378b921cdc05a897d8356507239bc7330e6e02d40d589eb0bf11cde2e889b48e67172431180b5035617e205ac733016a312a0a6c2ad02991cce39b861f0e6525562eb89e08e6f02d45994665a05e33b2263c38b098d02d605a861d0c1343fc589455596ce451c47240b5816a18241538b89069625f4311869712aa2d3c1c083871616155429793a70cca1a942758b371a422efc6dd8b270a72437459d45558dba198459386bb0962348441788371cfa13ac39b87070aaa2cb21a5cb8906962e2431190728c1325f4304499d8aea277a4bec6230e672e2474d46099712188c574834b0dbe1a5c5a78609274e25541c0870d09d634848a58b268697188c86440b592fa1ccc4ce85d1169203444ec86a70d7620bc41c87870e3233e45678a4f1dca23940768281016a381c1a54a4f8ba2293c8839048959f1a5c4f58adc93b3412c567497d8e6626745a48b4b0d4e17445768dd319f11cce311899d0ba217e49f786230ba20344693897d0e6526762e48d5f138e1a9c06886970d7620bc7a589b5283226744be8dfb13b13d2e6af90911369357e2e48d5f0c463a6a6afcb490c461adc4d78d5f0b49381e1918b849abf0bb46af4b4f8d2e2d3c33186611c0d349e34b8ae912423d2c35d4b9589f2188c5ca4c33a8322ae25cacb95070e349a542cc3309fa2a12545c4f71515441e3128623149d3a6e48e86610cda0d6a650d0a52762118243bc2bd194110660158418829b15f443b401980320532002c1e7000912ce2bd8e9a81a712cc06948f78dc223da1f8c0c707e12ebe00e8bae829b03240a6485d8dbe25ba414d11d10b911062208828800b118c00244838c2a120a219c0c7086527ee07689fa993346ac9398c98a20304047b250b5a3ce178485a915b204542d62f090b4a1fb06c49b350918c46166c4e35049835e17e24e2c2a105462712529c5f90a5e06bc36e8a5296932e248489049169218749f78a43123942468248b4918962e3c8be891ca09344048488b490c3a43f49f78a3309fa4122880d09116922e9c83b861d21fe41ce9f78a1f071641ca87fd3ef142943f65d390911692505c57b89d3a7de166c4e95091974e42446428af721fa2f2436f84fd274d43f67b1897ca1232d2457b909124d22f22848cba7212225f27b1c62b11ca3b946ba808501422bbc3eb87e50d22073c0a38cc8881f39542078f62a1233954374867f0cf64242877c3570fca108a873c6232655)))) (q (q (ReplayFast.packedGroup 6 0x319a241c1a51d9911ce0d982d2888310440d3440f854e2d821f7cb211ad10e5e370899c872b1acc2828113156616c40e9813c871b083407b434784164a1a11cc6e104710c16052839711b50bf6a0484710c72368212bc693214905ce9f48b3a82a71a4c4a34141865e4a8209ecbe71305047e00480d10c5204dc08f8321014e3f540a9813d02da014408081cf12021b4a09ec1530c520bb40de820d0fa2066c09e91931b764dfa09ec0a702e5047e08f87cf0281047e0048295027a047c35b82f104ae125459c85e9137e172427989ef20a90bb60518d4084af172408f813d09d615ac37a86f10aca04dc068862905fa0a9477f86e104ae151c2ba86b105120bb42258b2a8607029c190897d02d905060a0813c85fb2ce44df8a8b0b9e5062152c0a31a6d095e08f85470a8a00240688ccd217e04dc12b86b8827b047c00480d10c5204dc35b813d0642029c0a982a505e20c0c802839522790a9609b800901a204f40a9811f0c521b840538321227a1a84287856105f904f608f813d0a060a9209ec13d05490c0e35b85e90b92423a152c6b70012258209ec6b700120bc408f80d1054a2ce42f485c9199a1afc41787d9052a41540dc9017027a27644f7895885fb22d422e42579186095c0a38d2485db40141cb9362854b142408f42898c52116421087fb013a149213ec1472229095e0e7880d0f42091208fc5c9023d086620a8032823f002406886290dc204dc35b82ed023e086483e8e6a8433054c05387cf02e70c8489e4153814e0c843148757136205b4104820d1016040414d845923ca11720a8d2232071047e00486b702a21874176811f0bd242ca08fc7cf023d054608f87cf028313fc59c411f81a204dc39b861d023e050430e87370d7e20bc34c93ef0bda198452941418c3a002435b87370d7e20bc1768699028217b428b8e2482831afc41786990bda37545a78e251c5601041f783e9192504f614a89a114fe162c4dc411f924e03f49ab86df15d2506453d40fd86361d64347814081ef43cc41440b189ee4eea004c5c9026e1adc12b811f0d420024053862d01ee41dc887811311163d8405840f784ae04dc08f86a1001205444178801014e3954089811101ee0e041c98f61099a46ac019912b01fa073c10687d123261d5c3fd847b21da0d740cd8e131f8d03f63c38b3b080a06c48fb81ab0eae082c4f240f7826e047c12b80090222044c72a8151105e211439a847301ee1054019820d0fa2464c8768c1f231103de39a884508e60fec05393b71caa204407b814312e2464c4d881f90356278c2028b3a81ef1cd442284730f9e0dbc2529193136203148c340b197ea03dc72240098d6e0024381811f026e1a8412b88670881002609b831f04ae047c0898e550d6e1f3c0048b3901fa02c409e8393118609146dd824d06620ccc0a9840f0f6a139a0a9c683060904f631487cf01ee04440e7880d027a36ec461841527ad04f60968603170d03f612b811f0d4204dc0048151105e20043e78b390c5212bc72a86b701fa0e0494a856d027a1ac46dd88f70206105c2258991276e133c0c082bd09c504f63e785df02a6044c08884cf0279054e3148904827b0c7c716805700ea030c8aa914e81fb095c08f813700121f3c0898e550222073c07e90590d7104b62ef802681fb1d4c07e816704f903f618f816d229e086207bc34700e9002612b800902a20e04417880123562b1c59d4009826e047c72a812d04ae2acc08887cf26a6113465c831f02261a84216815d0d32501c0a8882f106a1e54408871d01ee054c18190a30d721a9c2cd85710a32251452f8ae9053e1e14245848303f60e3415286372522278c17e80fd02e60a2400440f78d6204dc22684af0d42459443f8709027a03da384c137089a21fc94046b982a61a9c384412d84ae04b41c0897f21a60542101ce6105f504b608f813704ae1f3c2268cb902261adc2ef89d30d6e22bc09b8257023e4d4c35c88350e3a1134417812d063e054c8fd859b0de6080c59b49d3998a45942528075004d2646314831f22aa05b48a788871e8125fea038c988e132ef4384413d84f20a5c09e40f781ee1a52182c6a10222044c0e78e75042e0c1443d8642825b2cec17f812d14ed25f608089f682a31afc35d86a702a120960a58824924325ec566489395de1e32412d2ab13ee4b0a369d193136209d60cc9214823f04dc12b811f0d6e09d44128c150b361b4a412c0a7276e04044fb82ef1cd61cd47e383e91f890e9e4c79192823f047c13a8137089a3ffc4128617074d209609b844d16764ddca0c8aa5167e29da1d3c153060639941d34785905e20048d58381106a1c7440888930cb619741fd84810502467422b434781e6453208fc3470372095c31486e1026e1adc08f867b0aea1d2c1a88331216a42e208fc2570c521e148c8811e901b44e46b4821700651e161a386b704ea095c314813705de39ac3c28fc70bc21f4c8a78099028e04623e9cb2109651e169358333027d1d2e18f86911ffa15f42bd88ef00a615f42bd86910c521d2c53e860708b51d6620b8d968e6f1adc55094190da713dc27e8b14896718a46b48421261e3eda207c6290a9a05e4a1641418dc2105c7d390290296053c0a0434784ea1adc1a38737154243145cc882e868f1a6435f882f068e506430e8dfb14f50d1e35f882f15d2) (ReplayFast.packedGroup 6 0x2de54680b708c912a63728a7322ad095e0698319241e095c46044978a221f3210bc20b042e086a1fec69b0c690a963168497054a33021d4c62b16ce083c3488da4865f125c546416582ca39b2193c5e1147a424a144d1f900a205d449381bc82eb05d40dc42459a8a047c75241a7a3222c820afc52b2671050634c8900820f162c59840dd8d4a192c96e40b18f7a0214048409d809e113204cc6bb10621a5c2978fad152d013e0278b890132505c17385e103723e9404c83171a66085c1538961065e1d4435a8abd009e505c0dc8b490c520b9c04c85e1013a496c18b8b891a66085c153896107520cbc17a86e1069205044028faf17123f440838b8905720994058832702f63fa47dc84dd09b2078432190a5142e3f9a058cb8905721e7c8ea805d1f7102760278b891af9013e04c941705ce013c51e85e103722a146d5404f862e34cc10b82a7013225849c681f9282e0cbc17386e10d6a445c1728127013a013c31485ff147a1a5444d84db09ba097c06e404f862e34cc10b82a70132258435a9117271a0ea417386e1100a013c303889b128e01449c185e1086a2912027c3171a66085c153809912c24e34370925b157a0cbc35a82e5013a47f40939117042a0ea4173815f0d2a226c4a384db084202c44df804f11f2280c0d3404f80d6013c0d3c3f3034d057e55e832f062e34cc10b82a70132258435a82e523fa445c0fc83a9282e0b9c3a581cf147a044c06e409d865e0c5c6998217054e02644b086b505ca445ca0f90db096e181c23284d91d4d026669982a70752505c1978317013202740af86f70de2232c53781b916422d241b28db901ea11620afc6e1282e15d404e80991a66085c0dc8b490c521acc1538695075221c45c181b91692045c058c0a31406116a04ec2e7150631fc04c85750d6634cc10b81f9054e0ea4a0b8abd0dc2027437986f10e061a54501815f02ce116c04a824501ba270405885b2848b044c43d415f9136045a04ec5750d6634cc04e85b702be47242fe85aa82bf0b9ca0b809d138202c40dc8d4a81634d7c51c409d862e0cbc55e941714de2a0c0aa8317065e2af4a0b8a6f013215d43598d33042a0a9c17386e1028e0274591829701ea396c2b489f70512426c26984c30bd2393c34a409d862e0cbca0b8a6f013215d415383a9016218a477387d31e360274500845881630b9c54185751a6607e415394170dc2226c06e40999a660854a0b832f062e026414b836507f62a0c2ba86b3157a04c41539417065e0b9c37086f10e061a54254824523fa35440e1815f171202c441788350fce1db42938ab1145630b459340b18d7e21c4058415f87fa057c29343fd955e2c944c086210d45057e3f7870d0fd244bc0af895312964c0c4a44245957a0a9c37085750d6634cc1d48703042a505c04c8d4d15060b9c0a184b301b6483444d85b703f206e43818b4901bb31fc04a8d1307fa287455080dd04890ff663f80951a26291406e8245157e2a9c54e917f155d091614290d081bb28e46c5935f14b902666998d4d0c022a0c2ba86b3042e0a9c1d49417157a0cbc18b82e70dc2030c06380dd0de21c0c34a91e91b420ff453e82450132044c0298a5b0a2e014422e85e90b5a1cb43d78f67203e417c39f933a81bb34cc55e832f062e1bf43508a8b018e051c78d8db901ea4aac4fb80dc9517030c0aa4a858e7e28e2541c6b3054e15d40e0941f022d29be9358364947328e46c58abe94272d245094093803a024c37287c700ea031c07991651a6120ae0c388a28ac718849e944458dc620ac29f920b088a158a30dc50b14dd096e7108b22845b170c14281c5240e4e020fdc61b03f6096c8fb4193850a06b41168193183926464c88a828d0b1a4c342909c950727d41428a8294ff2d14803462785d21abc17940b18162189a497c19b125d017612c81e100b91cc639891a70f0216442f04a238de611724cdc9cd27be288a486c99b121a2bd40d68a8294a3139427384b722251fae3808f1a8eb32a8c9898b16881f1b941d8840e8c9b3c0c784851d1d5916660958ec08a6729441dd83d31d75053e30e859881fb03f418d86e30c52105c3ac9029029e19f434790eb051110ee2b88615219a14cc3f487eb0e72192494a864d087519e6319867894f70cfc0064a77892a30ba306c05b06de094a2cfc59f0c1a39b250bc4fd09ee285a537c53f04bd294e3278fb494a33f4c1e48eb893f7036495449f3984e305c60849efa3d2108a4f2c06b20e201e24f1c6af1d7d27663e388f991f24e0a4e9c48719c926fe23b8644937343ec765915f05b926862f08a3d04092676655921d049d264614582871349260e25c93d709d211e623c854c92ff0c84854497d864218b405390bc92c3373c6a4830c90bf1b8c42f410b82161a524acc3030e69249e6e193e2920b1a744de420384060aea480c69b0d3a2c5a457cfcf1ad905968988164911706c452842e78dca0b9a3c2cb3b03621e1209ec69305520aac852813d022920a63148f84901b3c4c24e4785967606cc4d447378d5e1a7c5ef82da834f296c28b84c3073a308424e909e8153031c20880a9034d0b9e153832f062e0b9a384d1e908511bee37986fb06d11b4e28281130279115e2088456866f0c7c19b83628d730e24586463781a6180e08988de8b1716e459a450f854e2d9a271cc570716)) (q (ReplayFast.packedGroup 6 0xe145af8b590716131c3398888870b45145bb8c610e021ab424685b7054206c430e8889254e0e2c3c586110b12313433483852456192c54c438591120e2c61f8aa5233505ce09d81730a6d09ae03588f882e720cc38086ad091a16dc8a2869f11e205cc8df8b75191a2f2c30a877282e7219c5e581b10c3a05ca09dc7010d5a12348a2869f04d6136c59783851066219c59d8ae509a629640b890e510be25940538e1d02750e1613591450e021ab424684db16ee2c6459788b116220e2c1c284f1165a097c7908f250a8e07f455043858716451438086ad091a2ddc1358ac70b6e0c7c925881b070a25e41b38437165a097c5f98a39254a2c8c2a38883051e18ba21bd13708710e163dc83ed17e6238c2448b2c84d71c0469d8437184e01b41c291b9088a09ac5f98f2709162cb2222d14509ea13ec58b87df165909ae924831f2372309c03687010d3e2b2c0b88d2d0372295c2298ed1050a3a7c77b82291d8e09ac77643858d5a123469d8c2719522c3c1ce8b17090e13d41c28f171636238a21bc7010d5a123469d9249063e451434f844519521c442c2825f17e61514510861b0512151c25092ab01ea03bc99c8e910fd642f480480fb0b46167c21b45859a7632a41ce849d0b0a2c0c36b8dc7213d1c463808d3b088a32a41ce8afd0e2201b427a838923723c5a222c7011a760c7c8a2869f10ce46e43ff825f17e611142a381fd15c235dc2298d2c8fff1c0469d91b910662cec34f8b2d0ffe1614565817103722c2c036848b1da226bc44547ffa28a2dda388cca916191b5e69d842d070e32a424e839d213d08b611685910a6f1c0426dc6ad1a210c0e25d8701228a04a49358c0c845b136c8bc8303228a2ddc11685b70e021a7c560856f036223ec568880914ca1c4c29b8a9f14c2219c531422da28a06b415b878b0c224a741168b7a8b3f094c86f8248860745145bb84db06062b44380869f10ca167c64a44c58e02451434f81711066439442f8e1d00190c0e8a28b7b0b2245142b788fb0ffe183c262825f0a7e0c0c9158b8116d62d743888062898b45145b9856f11f6201c36b8b6509e21314339919a95a315bc0d888fb19ee20223c7c06b0f1e094a4bcd24906aa2afc4bc4acba3720d9a51cc7010d5a12348a28e552456097c5f9853f0bc606e42a38b1b14721f7c44f92ab12f21a3c6c344db95a22b2c59d88330b222b1c38086ad091a16dc8a28ad91626071426d8b2d091240f424e83e126ca40d48658b3295a32b2c59d87010d5a12342db914515b2136c59684f118362c7a26dd22b1666136c52f4acb8c6616442f5863d158e45147d881c515b12b1e8a291e725361faa55fd1f91af5131e1c593e5098d2af64b78c9a920b1a644824ab1a7de2cea557c5c919352a9e0e28b54954b13c461b4aa3a78a268a550cfd71d7204ac7b54a9f856619cc7ba4a9d96762e249214a97864208e2545c69709124fac3308ad695072e2435d408f811e1fe46134a7789f613d462d4a7399c64fb243dc4f31c9514ce299887a8e1f0c8438744a98dc612a2537c5c91ef502be07780ae94b71b9497d46398c723ba2523cdc3242928fe358909492db18f44b645798aea3aba0d4c579035128e63818b9a944301147e643618c560d8225cc4b909c928766f78f10845f18841174a17a6a6296a2fdc5750bf5233e1da8db090d3013c5e047df8e06140c46787df03fa0bbc35688689407219c613425b8e02142c12d49e590f23c6a049c6e10dc6024c8a949d587f61cf24e2c03913aa01722b9c50304bd018e2b98062935f185c2e98e2e8c331f6471e442f8c3238ca130c2611c1a10bc57c49ab8c3a30f24c0c595147d25865d98c5885ef27ec91d80f510160bdc99b47f393f61fca444c61d0b9a06c444449538ba243f24a4c8410cd21fe24a3c5c320a9249e77786cf1df124863c38cf89203155c5e447a997222f1467187a9069d1976a00865c91b70bcc659487b9fbe3f641de8ec090cb0c7411c483b938a44fa414c61d0d32376a40ad1990962084c9b847d3809e0022099cfcf0265195e1538afe86670ccc916421184224cda2cac5950cad1f3652389af132e06cc4e647af8e7e28ec56081ad16651e7e5428d928ed7136441d475181a62eea127c98f049d1d2e59093048a4f05b48e980ef0a4d0c5e18b820706620c4224ccb3b17124c9a10fc4992299084e025810102ce0452051c4b3082e18a422c8a8d1052028c0e7821f04263dba3a4c7490c3a2cca3a4c61d1845041ea1481068e232dfc3198b808e1f0284127470d9e1a079c82b46a5a5ce3c32351cff913c9192e34e8fee85a706c469788090e260acc33682d28c6b06c4145861d1baa1daa2fecc6b0e7e17f431a8295132206e41799003121a0d3c3d387a90f0e20c435d8667056a2cca31acb890bf917fe40a89aa8bfb0a540dc8865150a0bcc801417385a605ca2d6c5ad0bfa3cbc0f690208bfb07cc0f78ed48b5b418c77d81f1201d162e81f90b70b3a42aa297cd451f7514ae1848e8c8a4f114c8008cfc8a2f146421544dd9bfe2482097c749025d0c0e053862d14ee0c0c46d44db850a06bc38744d3850a06bc2e68710816f029c8cc84b3082e1b8c3168fa70fa2117c34786910cf61a0c1049371016e288473c44978296083c24b44b3829212fc9b8438d8c560c84129877f01420e32171c8d105c5) (q (ReplayFast.packedGroup 6 0x44d45d243cd8bd20f32239c4af2149106e3a385df1c990b1639683d4858704fc382402d805a0b1416184bb05520aac045897b00650b1625784bb005a0aac15482c311d2022c019811526ca1b8431594030da6107c222841b168a1a44262805b0d4211cc28d820909b60b1472384c70c56016c129809b093e0bcc5a4872d1936179c610858a89b7016c26d82530136036c991870489b7016c263c23702d911ce31586e100b6181424e877f0e0a2d2423942c3805a1a4415482ab09761314153829f0c561ad402d84af084211c404482090066131c1c084cf07221dd48cb84e5022a11f409385250136134c24e82c3086e05bc6138a0711122c2a161c62b0d2210842388525046a0b0a269c53f11990b0e24e82c2898f12ec01682a9055618ac348847101124f5c01944c58c560864238808900663d541c988448433022c10c44bb8c56014c028804b214e12ec3e7845b08ba104430644bb80a64d94016811300a601443158691009612ec02d8253008a007400b84af098a141491b84210d6a13941f9812714011316028804b022602d4853805b0c56094c37086a10dfa127424244bb8c56016c12990a70d4245ec40a884b0ef24d9430680b5090b18ac370870508e7308439688050bd24232229c51b0a4611c2222c2ab054e3c7c4ad9154886f1f1c838807487ab308484643a78bca0e7a1c2c705047100b6370889b0afa36ec31586b500b612bc350802d070a0f542828507074e20141a984dd10420b721d3c5e5074d109e01984059c4e04521c2c05b095e1a843b1864302260e121eac02d0d6a1b84315805b095e1a8426e89d1214a190a016c6e1113604947718dbb0a0e1a8425786e1113600b4092857d0c561ad402d83d505ca463441043d58dc20d4441143a785e60e7e3a38fc6870b18ac3b186e11eaa2b345da81148663160c61343158b5a2df45034159824a1ad40ac92ba805b0494155802d0d6a236c54d415982b2049401786b50f6a4aea181cfe70b323db217ecb0719a9011e02a804707e506a6358801b035234fc72342978e62038a12dc843214a4af2116c7d7061d06ee0cf929b049505fe135811682eb031491c415f89f605d2049c09302bd05d6245855882bf45140af417393121e2a0afc6ad0211024e0af809302e605fc8a2870116ee0c7c356848d0d3e06ec5198e5504be2fcc4ae8547163607f46bb8bf502ea18bc4b88b230b3e4aec9f041bb94661c04356848d0b6e4514915861b136a283c4d6877308e627320bfc17302be1c04356848d0b6e024c8a2869f106605fc116936507021f7c51691bf145e06ec5e1422d90661c04356848d0b6e451434f8c5b1392286450d825f054247bc2a3897d133d05fe419831f0e02451434f84c102fe097c47882890a8e281c4be84f50f5e3e8a0bfca370d3e272c8df8c250ee505ce0af87010126451434f854f02e605fc41991bf146e08b20bfd14516ee05fc2788a1e82ff05fc2448a1482ff1c0450791451a76096c0bf89cf146a2844150838b099105fe356914511fe14e40bf88770e4105fe0bf8195133505fe0bf89c684b745145bb8a1e82e7024c0b9825b140e13ec2a787010d5a1234654839d13fa2824242849d11c5096e0498a0709f62b2c2a7815f0e02451434f825a82e7024c50384fb1596153c0af8701228a1a7c0b9825b906646fc0b89407045b309441d417382e6130450384fb228a271c15089fd099105fe9ef8a0a82e713043569145085a30641cf8a07085a153c24e888082bf024c4e1413b926a230c1584093a28a1ab460d8093022d042660d8116812708b49249145027605cc049810906aa057c1d38b4082bf1a7c924831f0d5a1c0469d91b906aa48c495d8e27228a30640dc82031a5a096c0bf880309ce12bc44883a3140646fc19885bb0771042638086ad012620cc2629145063e38dc78d810902be006c9ff86ad183234ec1d184af1005096e9f18aeb1bcd057e935869f021234ec8dc8637273a4f8c0af8e15096e0c520afc1b90562280c03687af1d61042625d8e1481271ab404992bb02be1c0469d8ca9063e1a7c084825b052e113431790af1eca4f8a14bc7011a7604249248ca9228a4f841aa831f1af6167a12dd24906aa1c04654831f228a1a7c12f8bf30a8a186c14493e31e3e12844c78a5b01de0924317410981260c7c713815f0e0234ec356848d0d3e3c6c12d8281052e042455a87b30e4215244b8862e852f0a5c3808d3b1952279412d87011a760bf214bc7011a7632a46bd4109a4ea06c4637830281271c0469d8ca9073a49248a2923113ca3c6c12d8093093a487c1dc82fd0362309a049d249228a0a5c38086ad02be34ec34f83550126042409480f90b690c0e34e85b70362309c5808d0885fb0bf453b839d13e63e7a17ec39d1da2406403689f2852f45143478e14821304241ea415f8e0234ec356848d195215d40af849d0dc20e742db831f228a1a7c8dc89351af64f8408c801b0a7a385425b82970c560bf412982810606232c31883b9184e2bc40d88405253d0c0e2ba86050b690a5e34f87010d5a1b848a28575126a34ec65481190036385425b831f0a7a35ec95591b902be0c0c7488d8714a20a5a0afc6e1063e451412f8bf30a8a4a9412d84a10a4e459495580ef02be0c24048842682e708b409d81731922451438086ad091a2ddc2db861d0362) (ReplayFast.packedGroup 6 0x9242f083db039a478a024cbe5243a012452685e1038106a637281b7001a2f9439d4179804e05bc3bc8391095e044c0888505004600b47348bbf024e05e401981d3035105e60258e1a82df009c03bc505095e118485280a4809700b4025802302de226c7e580270a0a1f3c35a84af0d4244b436981a51a6601dc55a933d240247842a48a9280ef12bc35a80270a0a1394350802d02de1ad401387cf00461c24257804b11363f2c89686d3034a34cc0d1812122da237439d85e10f9e2d2403b416f804e141401686b5095e1bb423090a5014a04446ba84e50e7606da025c0270a0a1f3c011802d095e1a847348bbf024a012c34486e327aa40c400682e322be1cea025c0270a0a12bc734812500461a8402590a516c1012e0138505095e39a40938125177e005c06580cd1c72045484d854c804f0484011802d0d6a12bc350804b0dda18b444d816f034205e42ef857f003a0ddc5a2849d0c5a46e45338ae7004e0a7461485ad140d05e60b7802300961bb444d862d024212bc3508d470b464d1c5ce91b90e5a12740138c27140e05e45a48c21161206c480e4179809618b425780230dda1a846a38b9d093a04840b7872d1136168c70d8ab305e602d41ea416f809618b43768023005a12bc350816f1a8e4d1c5ce849d02f216bc69f807903ab009c4798a0682df00b402586b5024218b42ef816f237210d450381c10eea140c45a8d82838318f44c0416f805a008c02586ed0d6a048431685df0382229c24e91b902de18f43a385df05e62d246578fea83831a8438485df237201dc5a482f30fe605be514841a80ef18f464d8caf0b2a29ac4928a1305e5012e0b7801b005a016c0258ced04a60a045cf82070226014c853807713a2048435a84af09ca2f6c27585390676073422e80b51842314c645872d0eb505be03b805b13a20484011802d0d6a12bc35081c1113605bc16281a1006615fc08081d50b461cb418a8cd524263ddc125431585923f1a162c0770d6a008c17281c111364bcc02d84af0d4213943d886fc82df008c0e0889b00ee016c35a86a1006215dc25c86fd058a4bcc35a802300b605ba162c05b0382008c44d8577006220820e0c05b086e0484722407780b62744011802d0d6a12bc350812500ee133c0298437036e0ddc1d08033034a1d5c05241b78dc60b8c1ba910280ef0484016805b02f206dc03b86e50dc6070400d8c7b0cc907063448437001e081416791630e8d01de0db8125005a1ad402d84af0d42070403b8461257231ec08a407780ee19920e0c1b702f204940e08f55022a2d140908315016a1274162431580b6012c1298127024a2744011802d18f6477c4c989608383008c44d8125005a1ad425786a1059e45cc32b894f1a421dac0d292e51a9a16ba0dbc179168a049402d89d10242008c01684af0d42118408984d9086e06dc0e082e316c2500c092805b086e0b8c422839f086e1d1c24e80270c7a1c14614880506290b8e00791730019070602d8437004600b435a86a10382029c7a68709076e0aec194833104090706092802d00b612bc3508b9f03824d3c207820b25c907068b6816c836f044c0938125004600b435a84af0d421b8c0e081b7128a119492c92e523c20b1e0d28b9e82f304842f4416f90421ec41724159801e457c03a41218a0e12bc8529365004600b405281210dd61a24371853502b2029c7b04159895e1a849bc90308243008c25786a10d6a4d9428390a5014a0ddc09080932796386c46f81a50eae0564379848d09ca48c44a7802d113648049ba87b90b6e068c2b6816f04922b145dc927507022be47488a3a82df008c25786a10d6a4d9428390a5014a0ddc09080932796386c46f81a50eae0564379848d09ca48c44a7889b0b6e00b493a811116c215b41c082811ffe05bc57489010f5105be93a8df116762ccc2c38801103619720acc05b0d42048425786b527964d9428390a5004602941bb80931c36237c0d28757268e4a9437e824b0d9647d425183f88243008c35a86a126ca0ddc44d8507095e429402d80a50222024c29a84271c4e1bcc0ce81a503460b8c1258b9f25e609bc10981270fe102960ac811480ef006c2414023804602943bc8076814b008c15584af0a0e11cc8ee407780ee008c5a282ab0d1a00b435a84af0d4246e426e80a516920482052c07700462d140bc407780460aac15482a70d2200b4257862d23ae0294019811527ae2d04209844480470aac1548053004602140198393072201dc0b7881d12f62d240bcc49d0bd230843968fe282df01dc02982a90556008c042803307220e4c01686b5095e05bc283927709ca084c09382d5058e23f40bc8e470bc61d320b7c05305520aac0118085006601dc1c887c7072600b4090c2f3093a17a45148121083501de02982a90556008c042803307221f1c1c9802d0d6a12bc28184df19421dd42a2809b10de12842b5816f08364464090402380a60aac153802d095e008c2818b05114e476c08a40238d6a133c257805305520aac202803309ca0b1c16a802d054e127c1c8849d004625ec03b8a4d02de281a011c6b5099e12bc02982a90556101401984e5058e0b5401682a7093e0e4424e805b12f621e4676816f0de6281c29a8022880b0aac029805b0809127e02d84af0c5a1d446ff8cec814b016c31680a500a233b2090c1212176))))) (q (q (q (ReplayFast.packedGroup 6 0x1e92015c4af022a0444039805b00aa044c0058023025a237401588c1004e09348d08ffc805712bc0898075022200ac40186870d623acc11685df09ce11d4025412d80b6200c343893d17ee349208ac1150a060444039805b00aa044c350813f168204b209fc62b047217ec1ab820f0fca1c14045818f11ba1f5a096c115022201cc02a8113025a04fc4a08026827f01cc0058503025a308424e8115099e016c02a84af022601d40888023027e05bc31e85e7195e1d1c85b416f80561ac4512837e827f04fc178871b186104fe46e8317083104b601180d0822b133c02d800b00aa044c03a80b500e6008c3508115067e45946628edb027d0456267850300b6002c02a811300ea01cc0118115025a18b424e813f85a20bbc1e6412d816a015446e84cf0a06016c005811300ea044403980230d42048424e812d02de04fc402859682df382c512412d804601cc00582d10016140c267805511ba048424e805b022601d4039812c827f008c02d84af0d421ac443882b103362f8a090c0a7101a1cd208ac4cf0a06016c0058055022601d403980230d420e1417880d11a8a419477e8c31077a419a03ac07501d605b205ac055004612bc05a85030dc61a0437086e51d2e00345a08e18816b1a0444f4073804612bc2838b7080ab008c25782bd00aa141c71d40558222044c043800b004612bc350805500e602d43588a25024243c4007887102de0ac40cd8b5b05a22b7c08a83cc8243016c011816700e6021c0898111016a289402a812101a204fc0b986e51a8a385a0b9c0870226044451286b102ce008c25786a110e205bc158819b17a905be04381130222289435882bd0296050c4618c190a06133c4c1413fa3a20cfc1838870824304fc37d824e822b2d1403981670222002c011805b0ea61274083915723262d8c4c782c2820f03d424e862d101902d6039800b074d01ce01182ee8097015c0254055804601cc177805480e704440438113039e18ac3708023057a1a842818b45230601cc107820d056200cc2628a1d25fa380a039c023057a140c8c190770222021c08981cf00b618ac0b3876508e235947e788bd09ce310c943854709a5015608880870226073c350805b047218ac370816700460af4257870500aa1d942388b9f1aca0a3c44a8ef30d62441451f40558d42016c11c87050222021c08981cf0016008c4c7820d027e131411a849d16921212025cb39186100a6882857d06c1002e0118c1f0ef20e641c080230242002c0258009193600a408a8103020201cc66487e112dd00a602a81110ef20e641c887cf00e601c401488de80e70484011800b00960024657863d05de0c9a02ac00b0242008c71c8ab50da601540b9828f052225c44768a5500e5015655a884b0fa225c402a404b801604843bc839907221f3c01181070c56012c08880290bf61b4c10687d108e211ec87680558f421fb2025c00b020e41dc3bc812121ee0e0428287cf004601549458ea704b6040c6f48cc907f63a3c0b7804b190501560838779072214143e78023095e015410790ef0d221a0c18982bd09c901563bc810702420e641c887cf02f2015405a416f985631d44f5861f02dd05e6598898b18e248945e341078242041c64b4173801604843bc839907221f3c011805b11fa24cc109801105de1bea083c02318562e3c5c487cf21c5004691a8252801704840118107001600440d081728017041c090802305e21de428287cf0982002c0d0813702f2326a0d0c05b0c561de41cc83910f9e04442fd80290da608343e8804908e211ec876858d04261d92005c54f076a034465e8caf0c7a14043f187c900164de4843821d210505e63bc8399022a04042c68023026e31fc1c0896e80231de41cc81150202040c01181210f9e05cc6648ea500221d1405a401196622ff40088bc682e7034464b4159867e14ba083c1210046016c3508107070a0342083c10702421de41c08c9b157a2cf43368779070205cc15a410782421de487b8399072214143e78023020e2cc47628bfd16f20a8444b8bc7069a44fc19186dd0be631c2083c10702de05646158b6d19020a842df835a82b330ac178815882df31142cd8b5682b3187c27e8b92820f2cb40838861161d0486282802316ed01ce2f083f080e300c4024c62b0afa0122014c62b005202240658e390af2114a02ac62b037a0674024c20d08a5009e01988c327e9008e257802d0046009c02487cf0a0a1de41c880710dc610a400686b509ca015435a8125036e0b2c4dc40498d4212bc35a802d0046009c024812100e61d1c2f28ff9040901ce4bd830080930124038c6a10d6a009c25793ca8093009c0168023024225ec25780510d121a8403880731b66394c024850320620562039c6e30d121ad40638073001e05bc16482cf18d905be2f485b080e31a2435a84af168a118402480c700f2003c8c682470b61012637186b51b66394c9448f7317b63fe41714027804600b435a84af0d4205e4024802680971cf46244049805202147e580710d29009e0bc802702de1de41c884af0226044402581210d6a1a8401980491b9e068417986ed1742003a024c4af004e14148cb804b0242008c35a8909005a009c3e7816f0ef24dd425781130722044401981790096141409080230d6a1a8409381a9034a1ad402d82f32246012488a821102ce) (ReplayFast.packedGroup 6 0x247a024c049123e03dc053810f091223d2087c3210d3e01fc04180811f263e2411e82371a9a1ecc7c58f970c9e3e3c3658f9481ef345c6f44049821e1bcc024815b123e05140a480f70296029c0aa40f7813602842fd842108e2083429280f682cb329c47a41638bf60d5a0adc91f014e01fc041813f80fa23d40398911120e329c5a189dc8093029c44a8049027d05660a581548093012408788950dd61bcc05080a702b243cc07b841d0bf6066c5564159821e225405381590dd622548b6869f0d5a157c27489ef01ae45820acc0a700e2028403d8143028e3f6c0194049821e1bcc03d8159021a012448f410d8136028405384970286051c10788e50e9601c42fd88ae809301ec0878159112a345c379809b0142029c190810d0092345c379802f083e0dd48aa815b046e378c364878f07e5043608781591a2e1bcc1908887021a00c4017857b083e45548b6815b1a9a058c3e388210bc607520b1cff10d961b243e38ea082b748ec56a410d80f6043c0ac88951a2e1bcc05080a70093043456a804901ee27ec21140498136029c02487d1028a10740d390ec821b1bac050869f041a08dc104860700664abc082810d0d2a1b0435786ab0d8a1b0c0ef902318ee09ca0acc895014e04fe48f88f5027e050c0a58fdb0851055647a813f9272020c03e8ca70f96183c8e3861f00fe02042fa8d0111a5043e190869f152e043c11886fc82130424190922b027e043e041807d01021b943718255021e33c40aa8d02821f09546e186e30dca029c087852b0442003406c8408821f09540ad8083010234746f28899021e37aa084c6ff010601f4040810904aa45dc6788de51a36043c2b4410981a608c40ac81090a2a4a942a881690a2a0c6c569816300861d9c67e801d02ca482c91b416580fe020c7c14163926201fc03e80811e6a254426886411e663cec2ce8f3682b31bfc4568109916e142c09f831b02b2042446284f5196e321c4644159863601f4040816311ae223c0ac88c682c7482c37f8b4502d605a42b590e912a1057e1178621219d05663bb8799032208ba0aad2b3095104fe11892a481a7034c49f812d8a16024a094c62b041e2472069c0d3127e04a409680930a0e241a09dc50d012504b604984eb196d04a6380869f00fa22ac118810911920b9c45f816523e22162084c7970eed034e49f80d30462296a069c8d301261c0434f807f00fa08c485780d3165a214c28688a902be34a40b140d380fe01f404087770f321e6c32486d102c6216c66c8a6d0c42215c42f884e80571adc004811f01a600ac094862300ae0024084811f025a2a045348a8f0d4e173c35d88350e3a274c32f828b154504b6096812980ae042408f81291512298c54a93690d4e13e435d88370e0e274c2ac412981a6047c00486b70055034e084811f0252316c48b80d3181626ac2e7887a8253042459c813b09de173c1c481288277042408f812d18122d4c27c90c7105e2d4c5868921141104b609685cf172904b60848b3882531874725411ba1820b044b185f68213042408d80d381a62dcc76c8b6481a70344094862300ae034c62d8aa90b922a2c2d293670502239c5f640d38c460e2c0694129965a3b6458f411b8212188c09b805700061de460f838112162b0a08ac38d00a203da084c61d023e1822069c5c9169d02d65c484fd0d7d02ae06c844080eb1adc2fe405780ae088c3d74057971218942fc4055866a2e2a014c02b04c618b45a28503001601544438443005210342b2402980aa022c281802b01a6098c8538b450046016c25786a10dc2015c35885751b7600a409d4057968a00ac02a84430016022c28180d30006098c853802300b6177c3a385650a8e05542ea851105e209148364055805618b4281800300460154042809f00ae15142a380db00ea1fdc341810880eb008c00580030056098c02a80570a8e0554281805b214e034c04285d504ae0b4404f8b4508a203446a282f100f241ac77e83d720d1015e0158b4508a2140c2b24055804601d4015862d214e140c02d84af0d42116487584e100ae03fc02a80d080eb1b9453d40578056000c13190a70a06008c25784e10ace03fc8fe86eb00aa378401580d30c5a002c01184af0d421d44013833f1a8a25b43589105058d015631685fb1bc211c410687508057008c175802a809701c40de402b8056000c0058023009601540059349168a3cfc0018223093a01d47e1404b80563cfc001800b0046088c7e080571f8610c402580759f7e0efc7f28fc502363ef202bcfbf0016127400580230a063f144918eb7078e0b42025cc27026e303a015c003109a002c01180ab22ea030c01581fd00961c6c02acc27026e30c2025c4cf1d4100ae01182f0800701cc011800305de04b2001c023022a00ac350800b00aa01cc05a805b095e044c03a8461009618ac08885fb00ae38dc358812913fe000c72e412d8046002c02a807300b6044c03a811505a249bc38585df1a0d04a6011805b095e1a843588dbb00520ac202bc2f100ae04a458e84ff1e0e01b463b4129867e0bc47dd405785e20562025c02b00e6008c02582f101a20562025c02b095e0454230805b001601540898075016a044403980230d42237402580d313fe1ac416885df00ae4eac76d849d0252460a025c4af00aa044c08881151c6e00cc230800b1682)) (q (ReplayFast.packedGroup 6 0x19dc0bd40f981e2072c2ad847507be16dc33d86770cfe1be435086f704263d4c51880f90f7607f468b847109a2211408b41fd802e1be43788365024a1a7c37b81fc84271a7c00b86f90de20d94078801f024a1bdc06d80ef03fb094c2fe41cb803e1a843de80ef0122045a078c125002e072c0fe83b501e20f7c1f480591c9e336c7078dab1cbe084439187c9251a1f142c8846d08de3a0c3e08e86842307b498641fd8d3e17a46be41cb81e2072c1f48d7c8397508471480170df21bc434f922e81e307f42c8812504220ed40e58cb11b56366c6d383e100b2366407880171b1a1a7c7618d850256364c17782cf1a31072e6568d6b0422072c1f08d7c839700e40fe8211076a164400b83f7042637f40f680e500de1c8c3e4918b024636f42d381cb1ca1084e10980171aad084e1b68039076a16440f680e500de1c8c3e483ae8423049434f808f0422084c2f48e7e84270494656808f002e1be434f86a10dee0f441e38e3f1c020e74228825319f608ac46742119962366c1e38da682a307b40a8803c81bf005c07280df19e507f6a118d7c80b301646638041196105ee2d89410824f01340dc41258d422afa08ac69f0e5903c639187c92519016601d80391b31005e0fe85910d3e08a4116821301e2049400b84d90bd20ed41f283e900b2353c6b58d631af235cc6b3826502f611b4073928d0f46045200bc017024b08a433b81fd0cf616c2078c2290cee07f433d85b1045e005e11382290cee08b409381fd0cf61a7c33e9281254609c49dc85e9024a03c487d80171d51049611481fd044e08b409281270d4227dc86c821107e5084e10983551ab908b61148227042607f433b867f05c20d54a054229842607f42c8867d0452169c1168e691aba0d541188d6b1b0234546b1826902ee50841da83e507d2359c6b980e7000108c60fe867d1cd208be7f08cac845b089c16b86f904261bc41678362845335f434f822704522e2416781fd0cf619f431f8e691e6213ac23e822d03722a146a5422d8d421a7c1138b8918ba270400f82130cfe1be44b88bd31ea6279c15192690ec213242c08c70845307f411382130cf61be4378869f0d4238a400f8b8904520a44396863f022e4aac19b8c4714022a340bf8bb684531a7c0dc879e844f1a7c1778d5c84432dec3d7821da6ce2cca109c69f05e63572108c67b0cee28042da41fd8d3e178434f8a3d1af907ee3198c9483ab3a6464641cd8466023a0e0c69f03721a841778cbf1b263ea454287cd03c6002450c8c01137906ee31680a708260e3c22d408f940e023c58541b78ae209820d4c09b0142143c1538bb319921f940a381ce834f4eb45964129825215d43f240e181c208ac14640898112022c3fd41a1855a25d20bcc61d02c905ce35485ec82df36a450340839e9e020c4ab8f5682cb1a5c0b24169a2024eda0b2d20900ad05861bb886c82bf33ac75b415b80ae3a12039c07300ad056634b93ec82ab1b2c3668f2c829344fc3399124827f015c4178697016b17b436e80b680af04fc02b8b450702008c5c48a830cce198c05a8ac1252a20243898023056a297a05ac13f00ae2d141c08a830cce19843318b89016a2ccc3108af8816b188489f4057827e008c05a8056827f2e2435f84f7163e317c54186610ff2287a02fc7f9163d015e642805715710006000805e822b00043a0410fa48e2a1c14589ac8213429c05241078d1242c4978800c81fb4a5c0dd40f7a4be0e1c35c40d3818a031c46640b7816e31ca05cc9271ded02de5938a2b0ff219a433690d6812f025c114822b1bad025e6c482271b19020e7a780b90452400a040c3b51d5501fe035831d10f23fe437d825280fb11d4819407b9d6a07ea000c001125221f482588b680e720bc34b8dda8003000406988d902c21b443d6902510f9000600088628093052c5a04001927e034c084800111b20124470807d0102228445b869d02bd01260248001089a03f446c891f1142020c03e8081045e1df436a81648093000445088d300fe020445b8c6310f900862238cfc80030084000807f010601cc08740218002012405b8021012e11e403d409780423da403f807d0102030c06b81431e6a083c21592ab06ea144c090407b816e2d04024807d010201ec1848f3c80f70d1c0a38049000202dc0108f6900f603149878757232628140de827102422e145d7407b828e012400080b700f61cd40298cc080f701ec0a382a50042110c083878d1fb6025a010cf6900f6020c03e8081108a11647a88951070200841038143065e24e447589290c2a339c2b885cb1a1502de07b800180920c84000814b02d900060398001009204fc0a28149022a18b4190807b010601f40408417233202dc22c8f5104ee280410682a504a625ec1d1413f92a2105c08ac083010224a466e893880030124190816d0106247c000804900fa3d0a000c89502b218ac0a48073009201ec0008aab041204fa000c849064201240a2862b133a0524039813f041a181c42588490dc62ab420f807b029200cc25b80c50d3e2a5c0a2807d00a201140298115056203d40aa859100023a543668f3e800301f485682d51f523a4c7af8f5d1e92078c1e7800082ab01f40aa90ad1e7d055674a86cd0e6d04fe1908d7b04a1043e4698911120e27743f787150eee22da024c0a7009203de03f8083027e) (q (ReplayFast.packedGroup 6 0x2aa40d580b70c560c8424b9405176104563c3924b16ba39b458940f981ce00ac04780e10d6e03e404780e701c22fa427981090b9e047c4288be082131a9c5a640fb81ce00ac04780e10d6e03e6178811f09fe140c5ce8c190d621c2a078c00100a20802073c0e701c201d2073c0e7000f001c5bd40e780062ccc5bd8c0118bd02a606c80a881c700043748703063a18b40108171014e2d047fa8c7b1b8606f467640e181c200245c4859b16f5038600489bd0d6e17a404785db0d6e0bbc7e340df802200ca06ec6af081502ee84081eb1e0102be38d808e812f06a4772406f8b9a18d2034c4fb011d018618d82a717660c3449e82150286036a02cc48f08ad00ee243808e806f0e24047403582124d92010c001193d00763a4813e803706c42944017835e0afa003cb890b360ae409b8b32800b276408b40018d42045c35080010df209aa000c001003a005c34f80070b22008401b80051976375c6da94271f02462c391801b076a49842f48e0e8037005c350881900de363401a91f90231001601080170df21bdc00281b9009a006c8fc9278806f00040928036804309d400b80051b1a000465d8039003a382401b80070b221d0c70040058d3e000401b80070b22007400b86f90dee001401d8cd3196a19640918cdb0ed217a401087a3076a094c66593af0f02333a01dc0070d3e000401b80050b22007400b86f90dee509c01d8dc90cb237442f48021076a094c6e088190e461f2494187811b8a30146de403b800e1a7c0008037000a00e42c8812323161c8c761926100d100162c88001003a32c46c280051b4500de01b803b1962079c6c2403b83da018201bc017197636340f18db48043001c2c8869f0bd20ed401085b70002007400b8fb3006e32ec6c68db5284e072440c8a850d4e1c8c6c8918b04cd00de2c887af19623614002c0051b350086000801d002e334c6e48e091b46509c0f38ed70245001e000801d002e1a7c2f08a3d19b6383c73b8dd1284e09640f386511d0e07341da80070c8239bc0108dab138a206415c872915221e0c1a4828d04460702010c1b90476088c6869039244609fa003c69f147a178473b86a1157e001c00b8e0f0df21a7c37b8dab0496062c54289c50bfa0ae40044001803a005c37c869f0dee070c00085e1147a373c66d8e0f1cee001c0108dab049607b454289a7134a194406e4021802e1be437b8197024d001e11181b9002e383c6d582251bd900060038021003a00ec0108069006e001c00e8059000101a600e869f076a17a411940598372164402c85a71cee397c6d581ed1945016634f85fd069206e42c880590ca236bc0f680390e86398a02cce7b1cae368c12e81ed0072084439187290f921e0c9d780e11cce301468240018d3e00dc0dc80070042164400e80690b4e17a402c83b50002395a034c23307ea023a02cc0590b2219ec33b869f0b5617a41da86511cc639446d7878100d2084201bc0070042007401b803b99b6169c66f865119a500de0038021003a00dc72b8e5f0b4e19447314037800e00842c8801d002e1be437b803b0b4e39dc119808f07ea356c1298dab180a00e410880371cdd00ee11180070b22007433d86770d3e16ac2f483b5012e00040578e5100761e043db87a30e5e1cac07182111a1e463c6d740af8ca2001a000c017284e1a7c73d8e4304ba000470f82ef05920b3c71a81771a55025e00b86f90dee356c1298c05012e368c7338039189e084204bc6511b5e39c401c8211006f01a494140078042164400e80170df21bdc7078e091976169c0738e011c220f0c01b80af19e602ec125819f1be603ec1678df91a3e09a40bb8001000e025c6fe40bb802e00740108e0f1c02382401b87af1b1902be00b8e0f1c1200dc6c686f90dee023412987ae806f005c34f8d5b231e06e46fe8cf304460a5a010c017004232ec00e8e0907b2023c2db85911c020fd41ec80171ab6363401b880e812f3014702403788c64d02010c5b70b22007401086591cae0f2404783f51ab607cc00b94270df21a7c37b8da30072244c7338c051a0a094c1158ba91509008600e865919a50076010803701e200742db83f6807b16e455740378d4200dc05d86a113ed00de0578cad024a03c4010817b012e0ed400b842d091e114406f80371c0236340f8860a806f037c0f9803d1b3633a401b81b4807b00e410887230e4a1c9c397803d19f6245423483710b22164c1d986471a1d02be6568021076a049400b80af085a110c2288d9f1c0a054467f40af815e30146b740af8d4202ec656812501e200841da8e8101be005c0ae80af1b3e381467f81ef1032488c09c40af8d420dd41d240978b6e19ec33b827b03f9008608a80f0803b03c434f872d01e2007c09280170df21bdc0bd80f9042611dc13d801d04a6092c077802101b500760bd80f9039603c42db86770cfa007429884d12442119404b819f0d3e21a42fe409782f60074268821304f603c400f80170de21a7c44183330bf9008633e895b033d00760bd821304f611dc078801f024a1be437b87d5044e025c07780af1a2e008406d801d23a605147c3422781e22ea434f85ff01e1025e00b809719e633a41128cee842703c42db867b0cee07f634f81fc81f303c42db867b0cee1a7c07c81fd8b5628f207cc17b04f603e20e5d41101e105ee07885b70cf6) (ReplayFast.packedGroup 6 0x18c4020800917fe2e2457b829880af1ac40398575003a00940cf85b4803b007414f8057105e1e1c15a80091665034e37081230fca0d5c6d0831906ae083c0d740898aea022406280d504120fba00ec0730aea062c37088710039034635b8ba70bf902ce10a83cb0d0a084c179407381a2015c417800919ea3252035c009000d01565a481ab00a9016e01185fc8083002451d401b8c56092c099825080271b840938230801300240398003026e016c004c5c90082004c09b807301a218ac89080090166042400d818f0d7a02da00dc34b0036004c00480b3169601ac4f640b38c3a0d2c009813700e603443159121064217ac00d822316ba1a9c35d882f105a20e440087950f221c640598bab023625a4a0240b396ba1a9c0c789f9016d01061a5804080272e24009871f01a603ec07a801300ae20e438c882f1712006c30e8bab01f20a9c81b80730aaa02ca069c0130036034c821801b24ea0592069c057105e20045c491110cc619a406940fb80262e2438f801b1692006c5c48057105e200407d81ab2486315207dc0f500262e2400d87d317561f4c039862b0dc2215409f8bc281f3004c5c4801b0e3e2f8207ac6df02f1034e02b882f0716439c24c40138026010600d8c3a8027006c06980f501f20a9c00980b71652062a009c0d301ea03e415382f500ae20bc40887e710022e24039822301f6240c632857123560ffc2178041070607e40098313095a4e2207dc0d301ea03e402b882f10022e249218c6481f30a9c03982f90c3a015c41787e710022e2431587d31992025c0c7813102c606ac05b83fb0cde162207ac61d00ae20bc34b8bed0bd9034e00d87328187030c06940e9936218b418c86e50eae082c31b80e90e6a054407a812081d30e4c123405b804601ca00dc05b023e015c417801b01d206ac0d880fb00e618b410787d3026903a608f8057105e2e24059877a8037047c02d8057105e006c521877a817b051c41240b583760834259803280fb125420a8b9680b7047c02b883100e61adc05e807d016a18740ac80b700b61c140fe40b58c3a02f408f80b5199a03e2071c4ef0c3101f608f80bd0fa6015c03e882e817b047c02b8b3b0db6293a05ac057105e01cc1208829016d01f62f78ae880e701d40048057105e20045c480730e7e490a039c61d00fa01cc55889a880e7187403a80091712015c4178801016a163c1c085890ada2e9c41a871d00e602dc7d390590c621204537407380ea002430e8072816b01d4004861d00fa015c41786970f0a013c6fd8a488163119405b407d80fa18c403a80091712015c41782ff0c4a200434b8ba70e7e2a742c4856d1f4e02d203ec0750012015c41a871d1712158c41782ff1385018692c80b680b318a418d83b1054e1b9410f806109220164208822680d70ae400481370d6e093415c80d10bd6002435385d10d6e17f435d8223105e20b441c88010f2a1e4438c806b12a601f40d5843d02362bea03ec2b901a200244a986a70ba21aec41c8719105e1e54315940515f501ae03585c912a901ae35386bb105e27a457489211791019655d8b2f032628d202ac21d16f50036006831f01d21bb437086e519da370c0b6400d801a02f437186eb0dca0c7c1b2806b02d1003600786e30dc20154006807d00ca023c0588f4d110e0eda058c07d063e1bb4008921480fb0c7c11f8a4702d9019637186e105f601949e7840906be11ec328836a80cb1b8c37086e50f9e464c9598d7a80ab1b8c372816906aa48c404d82fb237602c437086e50d16335c43f40458e0608dc02a806b18d22884022832c80ab01f459180e3046e094c0328e55045a11d424d8054845b409c11b40e3846e01f41298b2300ca395495b849b0926015602a82ee80fb08dc12980e3045a0a3c03e86810d12268412192b7205a36542d542438dc64f5484c407d851e0a4472a831f027e090c0b6825517e601f412f42558a1208da129c515012508de001812d01c60c7c381823716920e7439685e909863f620b1c147041e058c1ab845f0e1e15d49bf424f8d3a20fa0c7c14b041e125c0c788dd08661f5a024c049016d093619085fc81331a9c2778c5f00160262124c0a700b618b4008825305da47e466042478736237a09ac319266e04d204fc6390a1e1e3404f8bb2848b18b409f423d8d3a207a0b0c3b907e6023a000c00102c108ee00082fc8473000454b423780020a2211ac001081d042e000810a8467000426e423180020e5a117c001147d08b600086e8845700047fa4229800240c2113c0010f8508960008c78842b0004583421380020d42108c00117e90806000886683fb00043b841f1800223da0f7c001129907ae00082d8839b000429d41cb800219d20e4c001237d070e00091ae838300041a941b580023b720d7c0010a59069600093ca82e300040b841918002304a0c5c00121b505ee000893482ef000496a4173800234e20a9c00123e105460008560828b000445d413f8002443a09cc0010349049e0008d46824b000437e412380021a5203dcbd1167a325c5648c9d0ae247dc3c58191054606cc03d91ee822b0004347815281f7411c3bd40f980ae20bc34b817281c3000435a8b690d2900ae07d80e7023e0e7407080f90056023c2e7813701a21a5c53f86bf105e20e441887950e3204545b28b1f187650648cf862327da)))) (q (q (ReplayFast.packedGroup 6 0x144410693c12076061c03580f517660df406d8d2504f21a1c04485b5007a03ec0db4003817a022403e80070d32063c00d80990e0a08e407a81d70006088409389d48133006c0c7831711ba075c13480b6803702f403e86dd003601ac04483ff000e1b7404486990e7a000c093401b831e001c05e80890c46006c18d862b041e3324188829f064604a40a68041013206ac977892c831f02f400d81430296063c10785750c56072c3f28471013626ec4bd8ee4831f052c09880bd000e01ac00180df811201d4093825a817b063c5a08003014e18b405e401b84fa052c00d8b410111006e13e814b026a001c216822301be01ac07d827b1ff60fec00d812684fb09f403580df800e063c04486230c5604d42b7807d01be1b941118a3d04fe206c4009295087a049c0d594031ec61c1213fc20f027e18ac32d84390c620a040e0c70f10e9063e107862b0dca029c0e491930e0a07040c7427d826a01f4003831b04fa022431686790fba000c720807484fb0ffc13dc5eb000e04d42b7822301f628f465240638db6223403142778636445418881871a7909a60fe81ff0e2d088e244807c838709a484240e98296088a008c7cf0c5a37dc0748011022606f2008c1c30e021f3c3168df701d2029c19082ad041600440ce92871e8e27ec1b78d610e6a1334997427583ee0882139c571009624ec020425d843a0972138c06d1d9109ae0b4855684d3422c28e8f8e84cf0cac12c835e84cb0e441c9849c8037006c11042638b6e28f498b86af04c6273c2e68b7484c7170c2dc89cc84c3094c846425f8d6a006212ec1d70161096e255843a811f0f7404742598782023a12bc3bf011d09561de808e84a70f0c047425187b2023a126c3c9011d01b6036808e8497171c04742478ba6023a122c3bb011d090e1e9808e848313d4047423f8916023a11bc3d7011d08ce276808e84631764047422f8a321532116c519081108ae28c8428844f14648aa40b788fe02da111c46b016d088623380b6843f0dcc05b421d882e02da10dc41d016d085620f80b68427104c05b420d8a8202da104c543016d07fe2a480b683fb152c05b41fb8a7e02da0a5c14b016d07de25e80b683eb12fc05b41d7896e02da0d4c6e3016d03a63e780e882530a4c09440a580a602920cfc2a7033d02a631480a8812f0be404b41158d160452042c0850351041e340810683ab187499841cb85261d2a055c629015504fe18d813e837737a42a641af944a08ba0cfcffd12c1053e34c814e832718749c8410b8556042a0c7c74f1125062e1ca8c1e82f3011401441698b96023a0b2ca75035a27820adc387011d05667df86cf1fb90546299808e829b45c4020413f855e09f209bcd53011d001e0038c9680f7001c03d4135800e326a099c0071509049e00384e28243001c610411f800e130a08dc0071d8904260038f388203001c3f04095800e025207dc007195d03e6003889c81eb001c9e140e7800e4dea071c0071165037e003894081a3001c61c40c3800e252a05ac0071489028e0038ab68133001c6034089800e315a03ec007191501d60038c6680e7001c53c4071800e2972035c007167601ac9e187f9192d01ae0038a4080af001c10d8c9680ab489c06d404f800e289a025c007159101060038b3c805b0c249584025a1e602da00ec1fb03a9006e25880b680331b94153812280130a2c5a64007803201042eb815b105e1e1c0038009179247dc5994007803a001c00c86b7003600942f0802b005a0a5428f90ed0372001c18d807300822d240a681cb0f9e44e41ae835914fa23e449b402d8032001c00d802b0d6e1784012804103720bbc811402b833e076c8f39286804b01cc107862b000e057400c80410d6e28f42f09121031e056c41a876d004a3d8c01591930e1e012a015c1ab041e088c2f58281051e08fc0fa81f707520d540ff904c804b1adc00c80090bc201cc315801b000e0c6c07e804105d632442e28b7a803701cc00d862b0c52034200dc0730032001c00d831b07620a9c0278497041e025c0d48cc9266e1e340a38024803b001c18d801900e600ac02783b1003a18ac24b820f012e06a499b91f90f1a00966d2937f13f6202c2fd82ed13e10076039802b0037013c03a40078012001c039801b005a045a00dc0410bae00640ad882f0f0e002459987af056d0066004801d003201042eb8220803301cc00c820f0aea0d5c3f283190dc21ac401280d31fee0abc11980731692006a012c0730aea00641ab83190526002400e80e70dc210540128305048a230c4ef402580120074073800b251d0066004801d01ce01cc370804100ae00943e7824516f6321462f8e5909de20bc41b870700aa154c240801901c602da00cc2930146006202ac7d90a720d045d180b6804b01cc3158057063a00941158b49001200740738e8f0aea1b8435884b7024625ac2db80550a722dec6258c8509121a9c04c84a680ab15d435886e1096e048c49784e8804b01cc004801d00ae15d40388025243616dc02a4057803a01cc02b806b00e201f4012c575033e075c31d802480fb002400e8ea500e615d407a928080d7015c00e800900e6039c37086b700d605c43828321014e0224149862b060a01f40618b410536040406f405780e60a4c004801d01ce15d402b8f6f159e02d400c4057803a0024752805701eb) (q (ReplayFast.packedGroup 6 0x163a001c003095e008c000850701264d941c080530372004c0528111003e009401489190c3a1ebc3b7402d80024d9405284af0046014c08880250052141c35a802d0f9e0e4409e81230dd606a429a822b045100b60009365165a029402985070d6a12bc8dc806906ce048c15488d10c6e09940d38775211100a608880530a0e1ad401184af15b6073c5fc837b072207c43798ca8804b4cbc0e7844c803f00049b284af0046141c04983810372004c05280291082187400f814b005a16dc0b485b90316411c012402d9efe161c2f88998805312bc01180010a0e024c9b2838100a6000c0dc8013052a1ad405281111082007c0d48061044222f41ba802d02e604e456d87cf0896110c2e0863d0bc63c3c32a80691345007e36e93650702008c30e801f0b6e05a42dc818b004b246c4d3401f8d3229ca009c295010e022c00f822100361874009401b8dba22941e2886a800700049b285070d6a1bfc647886f00063c843ba40038046000428386ff037200d408893650d6a323c3dc85b700a60e0404984af0f9e46dc14a8003117220f4009c40712760eaa001c3930ea223440a281d30406041a000c05b00021de4011813303721cb42f48fa48003133c25791970046000400181090702004c089811100360e4c56d807a8037000c08881130046000408483810026133c01480250d6a12bc0d480f103fe006c017803106f20e440f781eb0eea2f640908133202500be0808381095e237c0b9813512de001a016cadb278100a635a84af030a1392012c0010006044400d8227276e08bc1c080010046001c063847d1b9602ac3e7826b00d5006e18f8023168a140c5f7857317e607ec3b3822702d9000e0118001014a2d1400381010006246c0204013800e007c46a80f92616038a001c071018601cc912926901ce0254054825d043a04740fe81ba8003000c00089728007008c00090f7000e042400980a5142e006c09a87470bbe35fc001823f1ae1006e0118109054e001c6dd806b0e5a09ca009c0770003004c00d8001013a0bbc0dc81331f39006e0208007006606cc012803d0c4a0004317801b0dba16ca012c6e50051006e18d814b004a006c7fe9115005a180411081f527c5006e18d814b0342006c34982af0442022c017403d800218a402b40338002012a016c1130636052c00d81a111bd00a61088012804b052c3728025011602fc06480cb019a450c07482110e2d0096372831b024a009410880290342006c01681f5005f474c019402d863600b400d81a100021b9405b82210aba08740b691d3008602b4477803317ae03fc0e68ea0805b1a3c34881c7044100a601481d7044100a601280290dca084418d8001005a02dc6ee816d23a600bc88a82771186031410980ac805f0c6c3aa91290426228c460402d804a00a4000831b0d2607dc88a9359084a085c0034029841a00f2012c6e506360494000844d0052009410d80e9044211f47cc402986364c3c88a83110d2250ba012c001089a006c18d81a10dca05b48e988ef118600cc88a802503ea03fc4158187044203ac303817b09ae0b34750401b83ee08541104013800217f2001c0a3165a06cc0a740018dca000c02291430036050c0a38049005a0c1c000806b0c56058c0178029067202143c6829b00a2073c43a8da501221acc009927101a6132c02c8219036a02ca014c62b228635843af81c08003006c0018045009200b40a581430262001c0008d61232600a406f40018bd6006c024830700060114016814b02861b948a183390d6a013c022862d014e464c0008c4113f6145a027c003008a00a4003801b029604c406f404980060114014804916ce253c0fc8207000e000c022801b0296013c02a806b028604c48a1869910e615c434c8cd107f602242dd8a8c8093006c0a5804900ab12ac03a40498006006c0a58131008a001c02487e900aa01ac315816307f6277403a40558d32185c9f640498082006c185829f029604c40038699225e012403582b310e606ac3ab8088809344bc0018041053e006c02292e3005f18ac8a1810d1dc9006e003831b003600bc188830f03f2083c020829f00d615c45a080551a6a204a017cb41000600bc0318045030e450c18d80490d260c4c692820b02290126001802f00c6001c022851100d615c4027801b009204fc02081f900aa183c36e824e80c70c6c8e94049800601140178511009e061c81d801b000e0c6c024807d1a4a0d14343869104f201042da806b026a03ec031808880fb01ac2b882a7046a0c4c09a81f900aa204c093873912ed01260bc8002805f000c0228029168200bc001804522860c6c8e9816d009201f495585d480fb023408d801b000e0a9c042831300d607e42b880551026205c3ed86d522de10fc0684055885e0222024c003005e01148a1811f00920ce44418f9a8093000c18d91d3005e011469282af023100be00180452286001c18d80d501ae060c5a091d3023600bc013811100920102017c31b0006474c5a0801b008a450c3728031005e00a40d78f5b0c8a047c1ce87470bbe21d411686d8809301d409383fc807b075c05b401b863605b4001804522860c6c050809b007a083400d820900a9006e00180452286028401e820d01360c6c0c3801b176609d42ea403d804a02dc0fb80268037000c02291430092046c00386990636) (ReplayFast.packedGroup 6 0x2e605c800281e7003408740f1801a0bda075c00d0c4d03a600689fa81cf1d3400140e5801a48ea071c00d108d03864f1800281bf003419240db801a2f3206bc00d1d450356006890c81a700349bf40d1a456000a066d3170005032e0068be48193243c00140c795a6000a061d11f000502fe6ef8002817b148400140bb8a1a000a05bc48d000502d6365800281671bfc00140ad8d5e000a055c6ad000502a63558002814b00344fa40a3801a2fa2050c00d17b9027600683428137003419f4099801a0cf204ac00d1365024e0068af48123003457d408f8bba000a046c00d0529022e36780028113100c00140878802000a042c00d149502060068b4c80ff00345ff4071801a300a02ec6c90005013e7948edf03d23bd201cc0030072143403383f88073000c01c8fc30d9e177402e80711f560b3c03f826d009e076203fd05b02563de202ec00703c6017201cc07f00ba00e415c807080bb000455f8fa08073079c07280390102017203fc001157e4f1c00380031f8607cc0f6901d1fe61b3c2ee901b03b60b3c0958f7080ef000c36386cb242a06940cd80770ff901f600682e880f70f1458b4079800614340364077844a43940dc407583ca078c0f08f2923ea4172039d343000501c600682e91f8501ae00681d101f901a60b8839c80c309040348c5a806701b40198f0a80b3000c27581510b6e1b3c0ac8b6f04aa3ef2026c00d03721ebc08782951b1d010e00681b90f5e043c14a900a800f28ec0038a150086270a025c50b0005001e51d80071385010e021862307160ff2003c001022e187400380030dfe080493489e8800f28cc0008a1f031a1b748238a4303ae052c00340438002287a016cc5b006e316c5968241099100960008c5b165a321401b81691fda3d12009cc5f001a2fa458f8943143d00360018013004a000409d802d00861d640068116805b000c016813b009606c4021c003005a08c4012800100b2316c11f804301261b3c036804d203a0fac769404d80022afa009c003005a0094000805918b6010c04986cf0096004c61a81b10b9a04ec11f849d009a3fe480e4013800604ec001802d00c21734012800100b2316c244809300861b3c24e839d002501860128060805b000c09d8003004a000402c8a190c3a012c93489db0e0201ac0e48116804b0094001866d0cd6012c8d68092804b01c400186130126010c367802d0e02009402440718006024c2758149009501ae001804301261b3c000849d073a05bc4fe8169214101860008c5e808b21bc00140438092010c0308001073a01ac022804300e2018424e80ae80e301ac021807e80d7000c380831f06c60da4137915b0006010c030831f0e020da44138065800204da031c1b90f5e3e72030c0030276000c380800100b2024c18f89d9001a0da473988b5015d016e07b895e80b304b4001400d80061c04006817080af091c8a8404b8006024c285813b165a08fc02540558dda003c71187c707c603cc406404b9386000c049813b00da012c00084eb16662c7c01b861d011e33843df404b800604ec025404f80024f1a026c06d04623ca2025c169046226f2021c13b000500b6001813b00061bbc372916b00860814024800d005a0cac12283290ece3d82024c001022d010e001870110f21e7403c40418486091478e403da1560954794402d84ce081200cc0191e0200640169080806b31440974033800616dc99f823080633bf480881ed209d00be00c9080805b094483d40299f5202ec44288470031009618f812480472dbc75e82571d75007e026819715a9006e0e1864d04a641fc7c6851d20f1006600c824d04b23c1200cc2611e15002e7e38a531f91001e10e82208007010405a8949000d0006001800b0e5a002c001800105de17a47e3401382b64282005c505000212bc70a800300161f3c04a8135000e178451e856f0006001c34c8133037216246d6910880071ab42838c1b0003000c495800300024d94052811100a6141c0498023095e004c2db801f26862acc0df8379039e15fc0128295132218f400e81a3201e40ac01881e51379004e00180230026295c000850701262bd400c86ff137a0a0c9b2886f27321ad464780a5095e0a5417d801b01c1006600180010a0e024c0098af50046295c9b289bd24321eac38e80a5095e014c088802500522cec571802d13ae2acc0324013800600049b280a50222014c2838093004612bc009802500320a544c880310372403200cc00126ca0294257802300a6044400980250006141c049801903721ee401882ba8033004c01786b5095e008c078800126ca02940298111004a00a4001850701260a544c8803120061b2c070812515660062018c991121a4ab40b2402f895e008c0009365014a014c0888013004a00a40018b8d0d3a141c04986f50a6a038455985e30f9e3a244c885b3281a2432009c00126ca029435a86ff191e004c00dcab31e42178a00cc5e30f9e18ba009c0230002141c37f81b926ca21bc9cc84af01c21ebc15d4003895e00049b28507000615b400f80930d6a00642b880a500262cec01480870116006c110401f8d6a16dc3a6848d0dd60382009c0030ce200042838023095e15b415a878b0c2215c49b28381003e14d400986e101c1007e35a84af000615b400c857100024d941c08023075a00a4009d4070f0a))) (q (ReplayFast.packedGroup 6 0x46e47604027800213ac03080b3016d0096000801f16662c7c01280270002007c0a0861d165a13c452f8091050e0d3c3d380cf26f900960398001011a007c5968061047e0034491802500123ee46aa8d590053194c9be4025810a02541428024804f02ac066402580da08c405c4023831a3144013401f803e01cc0008007051625241a787a718be31442788c84803f001c4a4807e80370524335866d1c61000e07a800280330b3c0014011816a000a007c08b0005002e03e800280130a1c1458994800b49d411c8e888007011402480030022008c00780050036007c012801901c600a416a80090b46002a00cc011001e00a416a80090b460062004c01104760022014c011015a3c8c2da4025803e000c0118011015a0b7c1558009130a00b200dc0090036009405d80050022008c0078003005611dc056800917e2129424e87530aea03bc314810b02da2614113821d08b5009600d84810c62008c00280110dea0c8418d80dd011a06e42db85a7149a24148238fb31c19006e00280111f86006c37a832101ba023c11f80288037000c0118011015a0024012802f05b60b7453880c909b20aa405d80af0036014c474402f800a008c00485a7005d00960088003015a00940c0817d05b62e9416f4025800a0044011800f000600ac05680090062017404785a10b4e064416d8a71015e089c26c80010162049422480248063008c004802f81760062015c011015a002415392a10b5208ea001c009017600140088009000612740ba8753005e027402e83ad0062074c071802b0d1e18fc00180050022038c01783ad02ea1d4c04e849d17e2027c031402b8022097c0bb85750c0600ac226403180120014001802f00ba05d43a9809d002200c412f85751a45000e0118003003100c6008800909aa0f2a001cfc30046000a017c49d02ea1d4c0e4809c800b00bc75b8005001202ec2f14005801202ec000801101ba1bd4002402f800e01e4004401b8036087a016c0590011009e3fa8d42804b127409b4011801202ec0228027165a00444e582a1005a28b2008d1b9002201240048025011a019445a8734804b00447e18045004e0124012824900da3bbc01d804a805b000401640258372259c1384011808a009c01280a90092120424e80e30ea60154014862d014e26c45a0897f002212d40d240298372259c7ce4027808a0024013801f00520a2c11f8fc301c60fac0368eee805718b488d4029808a007c11f8fc302ea1d4c0718041004e0124004805507d63adc7da8287005201740e4817101323e444c38996805300247e38243116a3ef2013c0270002028a013c009017613040248045001208fc7e1805507d61274013805d00663f1c0b480a4804f05c455f80d51f39009600480bb00920114014849d1f8600947d491e725364dbc01580268053001c0118049008a002401781c9005600a2017c049008a008c0078009013600e40ef929b03ba4a5c8c980c501b200c425280db01ae02bc125808308aa00bc02e816b024900e60078009007205c4014c05d005100e604685e31109009e7e1823f01be1e22012c03b008208fc5538c3e8047002405d91b8803f02ec004c007003e013c0048023166e25246484023808a000403584f1163e16f462f4009803e002402780d31c4a001c06186f3007a030459b87f91921007e0048045004a038c0134009800e002405480bd011e021c37980b3004a000400f828b047e01fc0518fc3006e08cc0ab803f20e9007e00480bd011e02a404380b30002009400390531bea08cc01c400981ce16dc0048b3700e2001c648828b0c3a37d4227400980c6001c00f8fa9038a0024062802300ce011c05680870de61bd43c74023800e007c0af8fa8803f373c05f86f50de6007c0314009801201446df80f30f5e400a004c0071f5207140118089015a00244a34023800e3ea40e2802300ce178c1f68fc3008e02b4070808717d60004035848900be2ccc048828b1bea0f1202fc5b7000e017c03f861d05a5017e03183e707da019c003806f189625947458a22808f2b645bd806f0101008e0038a4d1b3a017c31e89bf1f86008c02381bd00c606640ce862b1b49017e02f800680d72cb42de8c8480bf3ea438686a50b3a4142028cdcf03ba36fc0568ad5010d013e04780bc8097283414580a0808305bc24e8fc2807f36746ad9014807b1bd46e7804300d6373400f4027847e3f0a011c23704ae3c02001c5b7004608dc1298002801b0034975800d004e3f0c04591b9007a013a013c007001a46e4013804b007d00f6020803c809f3c54850824d212d00fe006800125d646e40b0403980be317a013c06d00c23c9a006c00d000d005637a817e801b00047e1800d270603ac07f80f6801b032c0068039002a3b7c37282f51f86013c77a81e11d9e014490a897b23f237fc0dc8077250a009c0c481991e2a05740b38eeb007e3a7200ac0cb0dca003401c8fc300ea02d404780e501d2023487683191e562afc03e811725563b3c0cf8171012e03b41d28425003a00540d88b1280eb3b7c03a8abf1d9d032e01c8ebd001a3f0c03e875d015a4e0c07f810301960b9207bc0bb25750036006875d018a00049c193c7020a076407f80bb1cd1003601c8ebc801300340044029801a00a2001c1590005008e01180028023004400140dd81ba000a07ac1550005) (q (ReplayFast.packedGroup 4 0x66120806d0069005e00a8ac101e6001c00a8009035a01fc72482b6802300440014015801216f400340098012001a007c5e3000500265998003002e0024047804d0f5e053c59b4009803200dc04880170012000c00785b700861ebc52f8193046e005200cc001163d005e00c8003002e023c0488b3712ee2024400871910360754318863316761e4c1918b8510ba2ba200cc0010006004458f838b1626006436f802115d100661e28090802f000400b8037163d005e0008b1f00060044007806d048201248dc8acb00d23c5a00ac24700ae4a6400b400d811e000e00f8b330006001c2e6801f01220a2c00640038002000c00c8025003e02ac5968b37163e02cc0668241004206545894003800e007c0128019000600540638b2d051600342e68b32801b0004005802500320c6400f8fb9022e03c4006895909122c4a001c0010152009c003806d04624bac001802923723c62014c00100b5000e000823100da0c6431686a30006054c08b4019803e02ac01580cd002a00a405d80188053000459684f1136e2fb403d4019803e02ac01580cd165a00547f380190d36001c574828b0dbe00a200cc001136e173458b40158002007c05580cd165a002c051809509e200b405d80b7002a2afc8208019060500b604a85cd012500ae003806d0462) (ReplayFast.packedGroup 2 0x400680031922001400340018002001c0098019001100164a480088007005403f8001001200540018c5f190a13c400d8c510dce1e9c01140038016007c0048007002e00544c68011057216440688b8f0006003c131863d003a0084002823c804300440b8896506d5007e000815d022d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35853 : (runProg 6 (evenMask 217) (s35853,get4 s35853 0) p35853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h74 h76 h80 h84 h90 h99 h107 h110 h114 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35853 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,Z7510,(R u1 Z4 1)⟩,⟨Z1047,(R (R Z5132 u84 84) u114 114),Z1047,Z1047⟩,⟨Z1885,Z5645,Z1885,Z1885⟩,⟨Z2755,(R Z6506 u99 99),Z2755,Z2755⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4192 u90 90),(R (R Z7752 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5240,Z1182,Z1182⟩,⟨Z2030,(R Z5838 u114 114),Z2030,Z2030⟩,⟨(R u121 Z2954 121),Z6700,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4584,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1472 u30 30),(R Z5355 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2263 u43 43),Z6079,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨(R u126 Z3303 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),Z5034,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R (R Z5505 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2572,(R (R Z6346 u16 16) u80 80),Z2572,Z2572⟩,⟨Z3545,(R Z7275 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,Z7566,(R u65 Z25 65)⟩,⟨Z1075,(R Z5165 u84 84),Z1075,Z1075⟩,⟨Z1918,Z5691,Z1918,Z1918⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6551 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z290,(R (R Z4251 u63 63) u127 127),Z7810,Z290⟩,⟨(R u57 Z1239 57),Z5270,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u120 120),Z5902,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6748,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4679 u114 114),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u126 Z1546 126),(R Z5390 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2316 u46 46),Z6192,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3341,(R Z6867 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),(R Z5065 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u114 114),(R (R Z5531 u63 63) u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2640,Z6380,Z2640,Z2640⟩,⟨Z3610,(R (R Z7406 u16 16) u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,Z7628,(R u1 Z45 1)⟩,⟨Z1115,(R Z5188 u84 84),Z1115,Z1115⟩,⟨(R Z1950 u46 46),Z5736,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2874 u120 120),(R Z6604 u99 99),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4346 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5302 u63 63) u114 114) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,(R Z5991 u28 28),Z2136,Z2136⟩,⟨Z3102,(R (R Z6791 u16 16) u80 80),Z3102,Z3102⟩⟩,⟨⟨Z625,(R (R Z4732 u63 63) u127 127),Z625,Z625⟩,⟨(R Z1602 u127 127),Z5426,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2429,(R Z6268 u99 99),Z2429,Z2429⟩,⟨Z3390,(R (R Z6938 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5086 u84 84) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1824,Z5570,Z1824,Z1824⟩,⟨(R u56 Z2672 56),(R Z6422 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3658,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4116,Z7729,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),Z5208,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),(R Z6648 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4491 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,(R Z5332 u90 90),Z1391,Z1391⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6028,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6814,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4971,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1654,Z5469,Z1654,Z1654⟩,⟨Z2497,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2497,Z2497⟩,⟨Z3498,(R Z6997 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z971,(R (R Z5109 u84 84) u114 114),Z971,Z971⟩,⟨Z1856,(R (R Z5607 u63 63) u127 127),Z1856,Z1856⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6468 u99 99),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3715,(R (R Z7479 u16 16) u80 80),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3783,Z7516,(R u1 Z11 1)⟩,⟨Z1053,(R Z5138 u84 84),Z1053,Z1053⟩,⟨Z1895,Z5653,Z1895,Z1895⟩,⟨Z2766,Z6514,Z2766,Z2766⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4206,(R Z7759 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1198 56),Z5247,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u56 Z2044 56),(R (R Z5849 u63 63) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2958 121),Z6712,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4627 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R Z5361 u90 90),Z1487,Z1487⟩,⟨(R u107 Z2273 107),Z6084,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3318,(R Z6845 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z811,(R (R Z5041 u63 63) u127 127),Z811,Z811⟩,⟨Z1726,Z5511,Z1726,Z1726⟩,⟨Z2582,Z6354,Z2582,Z2582⟩,⟨Z3566,Z7338,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,Z7586,(R u65 Z29 65)⟩,⟨Z1082,(R Z5170 u84 84),Z1082,Z1082⟩,⟨Z1922,Z5700,Z1922,Z1922⟩,⟨(R u126 Z2806 126),(R Z6562 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z294,(R Z4267 u90 90),(R Z7823 u99 99),Z294⟩,⟨(R u121 Z1276 121),(R (R Z5276 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z5964,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6761,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4691 u63 63) u114 114) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1577 u63 63),(R (R Z5397 u90 90) u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2334,Z6212,Z2334,Z2334⟩,⟨Z3357,Z6876,Z3357,Z3357⟩⟩,⟨⟨Z859,(R Z5069 u84 84),Z859,Z859⟩,⟨Z1771,Z5540,Z1771,Z1771⟩,⟨Z2652,Z6392,Z2652,Z2652⟩,⟨Z3616,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,Z7641,(R u65 Z65 65)⟩,⟨Z1123,(R Z5194 u90 90),Z1123,Z1123⟩,⟨Z1956,(R Z5741 u114 114),Z1956,Z1956⟩,⟨(R u56 Z2881 56),Z6614,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4391,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R (R Z5312 u63 63) u127 127),Z1372,Z1372⟩,⟨(R (R Z2162 u10 10) u46 46),Z6000,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨Z3114,(R Z6796 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z632,(R Z4919 u84 84),Z632,Z632⟩,⟨Z1606,Z5431,Z1606,Z1606⟩,⟨(R u107 Z2438 107),Z6292,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3433,(R Z6949 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z940,(R Z5092 u84 84),Z940,Z940⟩,⟨Z1828,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1828,Z1828⟩,⟨(R u56 Z2677 56),Z6430,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3666,(R (R (R Z7452 u16 16) u28 28) u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4124 u84 84),(R Z7736 u28 28),(R u12 Z158 12)⟩,⟨(R u7 Z1149 7),Z5215,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),(R Z5817 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),Z6656,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4510 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6046,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6822 u99 99),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u74 Z684 74),(R (R Z4978 u63 63) u127 127),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R Z1658 u80 80),Z5486,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z6320 u16 16) u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3506,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z977,(R (R (R Z5114 u63 63) u84 84) u127 127),Z977,Z977⟩,⟨Z1861,(R (R Z5616 u63 63) u127 127),Z1861,Z1861⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6480,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3737,(R (R Z7486 u16 16) u80 80),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R Z7522 u28 28),(R u1 Z17 1)⟩,⟨Z1060,(R Z5143 u84 84),Z1060,Z1060⟩,⟨Z1900,(R (R Z5662 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2771,Z6530,Z2771,Z2771⟩⟩,⟨⟨Z268,Z4223,(R Z7765 u28 28),Z268⟩,⟨Z1222,Z5254,Z1222,Z1222⟩,⟨Z2058,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2058,Z2058⟩,⟨(R u121 Z2962 121),Z6719,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4647 u63 63) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1497,(R Z5368 u90 90),Z1497,Z1497⟩,⟨Z2280,Z6100,Z2280,Z2280⟩,⟨Z3322,(R Z6856 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5053 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1740,Z5517,Z1740,Z1740⟩,⟨Z2613,Z6360,Z2613,Z2613⟩,⟨Z3572,Z7375,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R Z7595 u28 28),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),(R Z5176 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1928,(R (R Z5707 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2825,(R Z6576 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z298,(R Z4296 u90 90),Z7842,Z298⟩,⟨(R Z1282 u90 90),(R (R Z5291 u63 63) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2115 121),Z5974,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6779 u16 16) u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z599,(R (R Z4707 u63 63) u127 127),Z599,Z599⟩,⟨Z1581,(R (R Z5406 u90 90) u114 114),Z1581,Z1581⟩,⟨(R Z2344 u110 110),Z6232,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3375,Z6913,Z3375,Z3375⟩⟩,⟨⟨Z879,(R (R Z5074 u84 84) u90 90),Z879,Z879⟩,⟨(R Z1790 u43 43),(R (R Z5550 u63 63) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2663 u99 99),Z6400,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3620,(R (R Z7422 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4058 u90 90),(R (R Z7690 u28 28) u99 99),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1127,(R Z5198 u90 90),Z1127,Z1127⟩,⟨Z1963,(R (R Z5746 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u56 Z2888 56),Z6626,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z328 71),Z4416,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,(R Z5317 u90 90),Z1378,Z1378⟩,⟨(R Z2183 u110 110),Z6008,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3118,Z6802,Z3118,Z3118⟩⟩,⟨⟨Z644,(R Z4945 u90 90),Z644,Z644⟩,⟨Z1633,(R (R Z5453 u63 63) u127 127),Z1633,Z1633⟩,⟨Z2459,(R (R Z6300 u16 16) u80 80),Z2459,Z2459⟩,⟨Z3446,Z6976,Z3446,Z3446⟩⟩,⟨⟨Z954,(R Z5098 u84 84),Z954,Z954⟩,⟨Z1833,(R (R Z5586 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2681,Z6442,Z2681,Z2681⟩,⟨Z3677,(R (R Z7459 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4168 u84 84) u114 114),(R (R Z7741 u28 28) u99 99),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z5223,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z5826 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6670,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4539,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5344 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2255 12),Z6056,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3200 126),Z6830,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4989,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z5490,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R (R Z6328 u16 16) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z7210,Z3519,Z3519⟩⟩,⟨⟨Z986,(R Z5119 u84 84),Z986,Z986⟩,⟨(R Z1865 u99 99),(R (R Z5631 u63 63) u127 127),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2732,Z6492,Z2732,Z2732⟩,⟨Z3754,(R Z7494 u99 99),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7542,(R u65 Z21 65)⟩,⟨Z1070,(R (R Z5151 u84 84) u114 114),Z1070,Z1070⟩,⟨Z1908,Z5680,Z1908,Z1908⟩,⟨(R u62 Z2780 62),(R (R Z6543 u28 28) u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z286,(R Z4231 u114 114),(R Z7799 u99 99),Z286⟩,⟨(R Z1232 u120 120),Z5263,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2071,(R (R Z5865 u63 63) u127 127),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6724 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R u74 Z490 74) u76 76) u90 90),Z4659,(R (R (R u74 Z490 74) u76 76) u90 90),(R (R (R u74 Z490 74) u76 76) u90 90)⟩,⟨(R u126 Z1535 126),(R Z5377 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z6178,Z2295,Z2295⟩,⟨Z3328,Z6861,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z843 65),(R Z5059 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1753,Z5525,Z1753,Z1753⟩,⟨Z2625,Z6370,Z2625,Z2625⟩,⟨Z3594,(R (R Z7398 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,Z7621,(R u1 Z38 1)⟩,⟨Z1106,(R (R Z5181 u84 84) u114 114),Z1106,Z1106⟩,⟨Z1940,Z5715,Z1940,Z1940⟩,⟨Z2863,Z6592,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4312 u63 63) u90 90) u127 127),Z7851,(R u7 Z309 7)⟩,⟨Z1341,(R (R Z5297 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5984,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3092 u64 64),(R (R Z6785 u16 16) u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4719 u63 63) u127 127),Z615,Z615⟩,⟨Z1590,(R Z5413 u90 90),Z1590,Z1590⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,⟨Z3384,Z6926,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5080 u84 84) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1820,Z5562,Z1820,Z1820⟩,⟨(R u56 Z2667 56),(R Z6412 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3645,(R (R Z7442 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4091,Z7708,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5203 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u110 110),(R (R Z5767 u63 63) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u56 Z2897 56),(R Z6636 u99 99),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4467 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1386,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1386,Z1386⟩,⟨(R u107 Z2222 107),Z6020,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3124,Z6807,Z3124,Z3124⟩⟩,⟨⟨Z650,(R Z4960 u114 114),Z650,Z650⟩,⟨Z1641,Z5459,Z1641,Z1641⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z6307 u16 16) u80 80),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3455,Z6988,Z3455,Z3455⟩⟩,⟨⟨(R Z966 u84 84),(R Z5104 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1837,Z5596,Z1837,Z1837⟩,⟨(R u56 Z2685 56),Z6452,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3708,(R (R Z7466 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4184 u84 84),(R (R Z7748 u28 28) u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z5233,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),(R (R Z5831 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2950 121),Z6683,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z387,(R Z4567 u114 114),Z387,Z387⟩,⟨Z1461,(R Z5348 u90 90),Z1461,Z1461⟩,⟨Z2259,Z6071,Z2259,Z2259⟩,⟨(R u126 Z3206 126),Z6837,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z723 7),Z5000,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5497 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R (R Z6338 u16 16) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z7243,Z3530,Z3530⟩⟩,⟨⟨Z1023,(R Z5125 u84 84),Z1023,Z1023⟩,⟨(R Z1869 u99 99),(R (R Z5637 u63 63) u127 127),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2744,Z6498,Z2744,Z2744⟩,⟨Z3762,Z7500,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R Z7512 u28 28),(R u1 Z5 1)⟩,⟨Z1048,(R Z5133 u84 84),Z1048,Z1048⟩,⟨Z1888,(R (R Z5646 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2758,(R Z6508 u99 99),Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4194,(R (R Z7753 u28 28) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,(R Z5241 u114 114),Z1193,Z1193⟩,⟨(R u56 Z2036 56),(R Z5841 u114 114),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2955 121),Z6702,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4585 u63 63) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1476,(R Z5356 u90 90),Z1476,Z1476⟩,⟨(R u107 Z2269 107),Z6080,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3306 126),(R Z6842 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5035 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1718,(R (R Z5508 u63 63) u127 127),Z1718,Z1718⟩,⟨Z2576,(R (R Z6348 u16 16) u80 80),Z2576,Z2576⟩,⟨Z3550,(R (R Z7301 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3831,(R Z7578 u28 28),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z5166 u84 84) u114 114),Z1076,Z1076⟩,⟨Z1919,(R (R Z5692 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u62 Z2789 62),(R Z6552 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z291,(R Z4254 u90 90),Z7815,Z291⟩,⟨(R u57 Z1242 57),(R Z5271 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u120 120),Z5918,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3018,Z6756,Z3018,Z3018⟩⟩,⟨⟨(R Z519 u43 43),(R Z4680 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R Z5393 u90 90),Z1553,Z1553⟩,⟨(R Z2318 u46 46),(R Z6196 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3351,(R Z6868 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z853 65),(R Z5066 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u114 114),Z5535,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2643,Z6382,Z2643,Z2643⟩,⟨Z3613,(R (R Z7407 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7632,(R u65 Z62 65)⟩,⟨Z1118,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1118,Z1118⟩,⟨Z1951,(R (R Z5737 u63 63) u127 127),Z1951,Z1951⟩,⟨(R (R Z2875 u120 120) u127 127),Z6610,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4362,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,(R (R Z5306 u63 63) u127 127),Z1368,Z1368⟩,⟨(R Z2157 u46 46),(R Z5992 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3103,Z6793,Z3103,Z3103⟩⟩,⟨⟨Z628,(R (R Z4905 u84 84) u90 90),Z628,Z628⟩,⟨(R Z1603 u127 127),Z5427,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2431,Z6271,Z2431,Z2431⟩,⟨Z3422,(R (R Z6940 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z917,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z917,Z917⟩,⟨Z1825,(R (R Z5571 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u56 Z2673 56),(R Z6424 u99 99),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3661,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4119 u63 63) u127 127),Z7732,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),Z5211,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z5784,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z6650 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4498,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,(R (R Z5334 u90 90) u114 114),Z1392,Z1392⟩,⟨(R u107 Z2238 107),Z6036,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6816,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4972,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R Z1655 u80 80),Z5471,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2501 u110 110),(R (R Z6314 u16 16) u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3500,(R Z6999 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z973,(R Z5110 u84 84),Z973,Z973⟩,⟨Z1857,(R Z5611 u114 114),Z1857,Z1857⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6471,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3725,(R (R Z7481 u16 16) u80 80),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,Z7518,(R u1 Z13 1)⟩,⟨Z1054,(R Z5140 u84 84),Z1054,Z1054⟩,⟨Z1897,Z5656,Z1897,Z1897⟩,⟨Z2767,Z6516,Z2767,Z2767⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4208,(R Z7760 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1200 56),Z5248,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u56 Z2047 56),(R (R Z5852 u63 63) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2959 121),Z6714,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4635,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1490,Z1490⟩,⟨(R u107 Z2274 107),Z6092,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3319,(R Z6846 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z814 1),(R Z5045 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5513,Z1729,Z1729⟩,⟨Z2584,Z6356,Z2584,Z2584⟩,⟨Z3568,Z7348,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z7587,(R u65 Z30 65)⟩,⟨Z1088,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1088,Z1088⟩,⟨Z1923,(R (R Z5701 u63 63) u127 127),Z1923,Z1923⟩,⟨(R u126 Z2807 126),(R Z6563 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z295,(R Z4283 u90 90),(R Z7825 u99 99),Z295⟩,⟨(R u121 Z1277 121),Z5287,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z5968,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6765,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1578 u63 63),(R Z5399 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2336,Z6214,Z2336,Z2336⟩,⟨Z3359,Z6877,Z3359,Z3359⟩⟩,⟨⟨Z864,(R Z5071 u84 84),Z864,Z864⟩,⟨(R Z1787 u43 43),(R (R Z5541 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2660 u99 99),Z6394,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3617,(R (R Z7418 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3879,(R Z7648 u28 28),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1124,(R Z5195 u90 90),Z1124,Z1124⟩,⟨Z1957,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1957,Z1957⟩,⟨(R u56 Z2882 56),Z6616,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4392,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R Z5313 u90 90),Z1373,Z1373⟩,⟨(R u74 Z2166 74),(R Z6002 u99 99),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3115,Z6797,Z3115,Z3115⟩⟩,⟨⟨Z635,Z4935,Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5432,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R (R Z6294 u16 16) u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3437,Z6955,Z3437,Z3437⟩⟩,⟨⟨Z941,(R Z5095 u84 84),Z941,Z941⟩,⟨Z1829,Z5577,Z1829,Z1829⟩,⟨(R u56 Z2678 56),Z6432,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3671,(R (R Z7456 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4128 u84 84) u90 90),(R Z7737 u28 28),Z160⟩,⟨(R u71 Z1158 71),(R Z5216 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z5819,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),Z6660,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4511 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5340 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2242,Z6048,Z2242,Z2242⟩,⟨(R u126 Z3195 126),Z6824,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u74 Z695 74),Z4981,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1659,(R (R Z5487 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R (R Z6322 u16 16) u80 80) u99 99),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3509,(R (R Z7194 u16 16) u80 80),Z3509,Z3509⟩⟩,⟨⟨Z980,(R Z5115 u84 84),Z980,Z980⟩,⟨Z1862,Z5625,Z1862,Z1862⟩,⟨Z2719,Z6484,Z2719,Z2719⟩,⟨Z3738,(R (R Z7488 u16 16) u80 80),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R Z7526 u28 28),(R u1 Z18 1)⟩,⟨Z1062,(R Z5146 u84 84),Z1062,Z1062⟩,⟨Z1902,Z5668,Z1902,Z1902⟩,⟨Z2772,Z6532,Z2772,Z2772⟩⟩,⟨⟨Z269,Z4226,(R Z7768 u28 28),Z269⟩,⟨(R Z1229 u84 84),(R (R Z5257 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2061,(R Z5858 u114 114),Z2061,Z2061⟩,⟨(R u121 Z2963 121),(R Z6721 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4648 u63 63) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1498,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1498,Z1498⟩,⟨Z2282,Z6172,Z2282,Z2282⟩,⟨Z3324,Z6857,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5056 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1743,Z5519,Z1743,Z1743⟩,⟨Z2619,(R Z6362 u28 28),Z2619,Z2619⟩,⟨Z3589,Z7383,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R Z7596 u28 28),(R u65 Z34 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1930,Z5710,Z1930,Z1930⟩,⟨(R u56 Z2826 56),Z6580,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4308 u90 90),Z7844,(R u7 Z302 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5292 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2117 121),Z5976,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R (R Z6780 u16 16) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z603,(R (R Z4708 u63 63) u127 127),Z603,Z603⟩,⟨Z1582,(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),Z1582,Z1582⟩,⟨(R Z2345 u110 110),(R (R Z6236 u16 16) u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3378,Z6919,Z3378,Z3378⟩⟩,⟨⟨Z882,(R (R Z5075 u84 84) u90 90),Z882,Z882⟩,⟨(R Z1791 u43 43),Z5559,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2664 u99 99),Z6404,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3635,(R (R Z7426 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4059 u90 90),(R Z7693 u28 28),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1128,(R Z5200 u90 90),Z1128,Z1128⟩,⟨Z1966,Z5748,Z1966,Z1966⟩,⟨(R u56 Z2890 56),Z6628,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4419 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1379,(R Z5319 u90 90),Z1379,Z1379⟩,⟨(R u107 Z2216 107),Z6010,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3119,Z6804,Z3119,Z3119⟩⟩,⟨⟨Z646,(R Z4950 u90 90),Z646,Z646⟩,⟨Z1634,Z5454,Z1634,Z1634⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6304 u16 16) u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3451,Z6978,Z3451,Z3451⟩⟩,⟨⟨Z958,(R (R (R Z5101 u63 63) u84 84) u127 127),Z958,Z958⟩,⟨Z1834,Z5590,Z1834,Z1834⟩,⟨Z2682,Z6444,Z2682,Z2682⟩,⟨Z3679,(R (R (R Z7461 u16 16) u80 80) u99 99),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4172 u84 84),(R Z7743 u28 28),(R Z189 u76 76)⟩,⟨(R u71 Z1167 71),Z5227,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z6672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4548,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5345 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2256,Z6058,Z2256,Z2256⟩,⟨(R u126 Z3201 126),(R Z6832 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4990 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R (R Z5493 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),(R (R Z6330 u16 16) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,Z7211,Z3521,Z3521⟩⟩,⟨⟨Z989,(R Z5120 u84 84),Z989,Z989⟩,⟨(R Z1866 u99 99),(R Z5632 u114 114),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2735,(R Z6494 u28 28),Z2735,Z2735⟩,⟨Z3756,Z7496,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,Z7557,(R u65 Z22 65)⟩,⟨Z1072,(R Z5153 u84 84),Z1072,Z1072⟩,⟨Z1909,(R Z5681 u114 114),Z1909,Z1909⟩,⟨(R u62 Z2781 62),(R (R Z6544 u28 28) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z287,Z4239,(R Z7801 u99 99),Z287⟩,⟨(R (R Z1233 u84 84) u120 120),Z5264,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2074,(R (R Z5868 u63 63) u127 127),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6725,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u74 Z491 74) u90 90),Z4660,(R (R u74 Z491 74) u90 90),(R (R u74 Z491 74) u90 90)⟩,⟨(R u126 Z1536 126),(R Z5378 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2308,Z6180,Z2308,Z2308⟩,⟨Z3333,(R Z6863 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z845 65),(R Z5060 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,(R Z5526 u114 114),Z1756,Z1756⟩,⟨Z2630,(R Z6374 u99 99),Z2630,Z2630⟩,⟨Z3595,(R (R Z7400 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7622,(R u1 Z39 1)⟩,⟨Z1108,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z1108,Z1108⟩,⟨(R Z1945 u46 46),(R (R Z5716 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2864,Z6596,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z314 7),Z4326,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1352,(R Z5298 u114 114),Z1352,Z1352⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5986,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R (R Z6786 u16 16) u80 80) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4720 u63 63) u127 127),Z620,Z620⟩,⟨Z1591,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1591,Z1591⟩,⟨Z2403,Z6252,Z2403,Z2403⟩,⟨Z3385,Z6931,Z3385,Z3385⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5081 u84 84) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1821,Z5564,Z1821,Z1821⟩,⟨Z2668,Z6416,Z2668,Z2668⟩,⟨Z3649,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4095,Z7723,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5204 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u110 110),(R (R Z5773 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6640 u99 99),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4468 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1388,(R Z5327 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2225 107),Z6022,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z651,Z4961,Z651,Z651⟩,⟨Z1643,Z5460,Z1643,Z1643⟩,⟨Z2485,(R (R Z6308 u16 16) u80 80),Z2485,Z2485⟩,⟨Z3456,Z6990,Z3456,Z3456⟩⟩,⟨⟨(R Z967 u84 84),(R Z5105 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1838,(R (R Z5597 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2686,(R Z6456 u28 28),Z2686,Z2686⟩,⟨Z3710,(R (R (R Z7469 u16 16) u80 80) u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7749 u28 28) u99 99),Z194⟩,⟨(R u71 Z1174 71),(R (R Z5234 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z5833,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z6686,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4575,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1464,Z1464⟩,⟨(R u12 Z2260 12),(R Z6074 u99 99),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3208 126),Z6838,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5001 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),(R (R Z6340 u16 16) u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,Z7244,Z3531,Z3531⟩⟩,⟨⟨Z1032,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1032,Z1032⟩,⟨Z1871,(R Z5639 u114 114),Z1871,Z1871⟩,⟨Z2746,Z6500,Z2746,Z2746⟩,⟨Z3763,Z7501,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,Z7513,(R u1 Z6 1)⟩,⟨Z1049,(R Z5136 u84 84),Z1049,Z1049⟩,⟨Z1893,(R (R Z5649 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2761,Z6510,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4196,(R Z7754 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1195 56),Z5245,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2041,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2956 121),Z6708,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4586 u63 63) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1484,(R (R Z5357 u90 90) u114 114),Z1484,Z1484⟩,⟨(R u107 Z2270 107),Z6082,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6843 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5036 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z5509,Z1723,Z1723⟩,⟨Z2579,Z6350,Z2579,Z2579⟩,⟨Z3563,(R (R Z7303 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,(R Z7581 u99 99),(R u65 Z27 65)⟩,⟨Z1077,(R Z5167 u84 84),Z1077,Z1077⟩,⟨Z1920,(R Z5696 u114 114),Z1920,Z1920⟩,⟨(R u62 Z2790 62),(R Z6555 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z292,(R Z4264 u90 90),(R Z7821 u99 99),Z292⟩,⟨(R u57 Z1248 57),Z5273,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u120 120),Z5930,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3020 57),Z6758,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4688 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1554,(R Z5395 u90 90),Z1554,Z1554⟩,⟨(R Z2319 u46 46),Z6200,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5067 u84 84) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u114 114),(R Z5536 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2644,Z6384,Z2644,Z2644⟩,⟨Z3614,(R (R Z7409 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3876,(R Z7633 u28 28),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1119,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1119,Z1119⟩,⟨Z1953,(R Z5738 u114 114),Z1953,Z1953⟩,⟨(R (R Z2876 u120 120) u127 127),Z6611,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4375,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,Z5308,Z1369,Z1369⟩,⟨(R (R Z2159 u10 10) u46 46),Z5996,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨Z3104,Z6794,Z3104,Z3104⟩⟩,⟨⟨Z629,(R Z4911 u84 84),Z629,Z629⟩,⟨(R Z1604 u127 127),Z5429,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2432 107),Z6272,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3425,(R (R Z6942 u16 16) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z926,(R Z5088 u84 84),Z926,Z926⟩,⟨Z1826,(R Z5573 u114 114),Z1826,Z1826⟩,⟨Z2675,Z6426,Z2675,Z2675⟩,⟨Z3663,(R (R (R Z7449 u16 16) u28 28) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4122 u84 84),(R Z7733 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z5212,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R (R Z5785 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z6652 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4499,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,(R Z5335 u90 90),Z1393,Z1393⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6039,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6817,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),Z4975,(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R Z1656 u80 80),(R (R Z5472 u63 63) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R Z6316 u16 16) u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3501,Z7012,Z3501,Z3501⟩⟩,⟨⟨Z974,(R Z5111 u84 84),Z974,Z974⟩,⟨Z1858,Z5613,Z1858,Z1858⟩,⟨(R (R Z2716 u84 84) u114 114),Z6472,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3733,(R (R Z7483 u16 16) u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,Z7520,(R u1 Z15 1)⟩,⟨Z1056,(R Z5141 u84 84),Z1056,Z1056⟩,⟨Z1898,(R Z5657 u114 114),Z1898,Z1898⟩,⟨Z2769,Z6524,Z2769,Z2769⟩⟩,⟨⟨Z247,Z4211,(R Z7761 u28 28),Z247⟩,⟨Z1203,Z5250,Z1203,Z1203⟩,⟨Z2052,(R Z5853 u114 114),Z2052,Z2052⟩,⟨(R u121 Z2960 121),(R (R Z6716 u16 16) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4644,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,(R Z5363 u90 90),Z1495,Z1495⟩,⟨(R u107 Z2276 107),Z6094,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3320,(R Z6847 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,Z5514,Z1735,Z1735⟩,⟨Z2585,Z6358,Z2585,Z2585⟩,⟨Z3569,(R (R Z7355 u28 28) u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R (R Z7590 u28 28) u99 99),(R u65 Z31 65)⟩,⟨(R Z1098 u30 30),(R (R Z5172 u84 84) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1924,Z5703,Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R Z6564 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z296,(R Z4286 u90 90),(R Z7828 u99 99),Z296⟩,⟨(R u121 Z1279 121),Z5288,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),(R (R Z5970 u16 16) u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6769 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R (R u12 (R Z569 u10 10) 12) u16 16) u28 28),Z4702,(R (R (R u12 (R Z569 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z569 u10 10) 12) u16 16) u28 28)⟩,⟨(R Z1579 u63 63),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2339,Z6216,Z2339,Z2339⟩,⟨Z3372,Z6879,Z3372,Z3372⟩⟩,⟨⟨Z875,(R (R (R Z5072 u63 63) u84 84) u127 127),Z875,Z875⟩,⟨Z1788,Z5544,Z1788,Z1788⟩,⟨Z2661,Z6395,Z2661,Z2661⟩,⟨Z3618,(R (R Z7419 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7650 u28 28),(R u65 Z67 65)⟩,⟨Z1125,(R Z5196 u90 90),Z1125,Z1125⟩,⟨Z1960,Z5743,Z1960,Z1960⟩,⟨(R u56 Z2884 56),Z6620,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4399 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1374,(R Z5315 u90 90),Z1374,Z1374⟩,⟨(R u74 Z2171 74),(R Z6004 u99 99),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3116,(R Z6799 u99 99),Z3116,Z3116⟩⟩,⟨⟨Z638,(R Z4939 u90 90),Z638,Z638⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5442 u63 63) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R (R Z6296 u16 16) u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3439,Z6957,Z3439,Z3439⟩⟩,⟨⟨Z942,(R (R Z5096 u84 84) u114 114),Z942,Z942⟩,⟨Z1830,(R (R Z5580 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u56 Z2679 56),Z6436,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3674,(R (R Z7457 u16 16) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4138 u84 84),(R Z7739 u28 28),(R u12 Z161 12)⟩,⟨(R u71 Z1161 71),Z5218,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z5821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),Z6664,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4512 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5341 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2253,Z6052,Z2253,Z2253⟩,⟨(R u126 Z3197 126),Z6825,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4984,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5488 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R (R (R Z6324 u16 16) u80 80) u99 99),Z2507,Z2507⟩,⟨Z3512,(R (R Z7200 u16 16) u80 80),Z3512,Z3512⟩⟩,⟨⟨Z982,(R Z5116 u84 84),Z982,Z982⟩,⟨Z1863,(R Z5626 u114 114),Z1863,Z1863⟩,⟨Z2723,Z6486,Z2723,Z2723⟩,⟨Z3739,Z7490,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R Z7527 u28 28),(R u65 Z19 65)⟩,⟨Z1064,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1064,Z1064⟩,⟨Z1903,Z5670,Z1903,Z1903⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6535 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z270,Z4227,Z7796,Z270⟩,⟨(R (R Z1230 u84 84) u120 120),Z5261,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2067,(R (R (R Z5859 u63 63) u114 114) u127 127),Z2067,Z2067⟩,⟨(R u121 Z2964 121),Z6722,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R (R u74 Z487 74) u76 76) u90 90),(R Z4651 u114 114),(R (R (R u74 Z487 74) u76 76) u90 90),(R (R (R u74 Z487 74) u76 76) u90 90)⟩,⟨Z1499,(R Z5375 u90 90),Z1499,Z1499⟩,⟨Z2285,(R (R Z6174 u16 16) u80 80),Z2285,Z2285⟩,⟨Z3325,Z6858,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5057 u84 84) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1749,(R (R Z5520 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2620,(R Z6364 u28 28),Z2620,Z2620⟩,⟨Z3591,Z7390,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z7608,Z35⟩,⟨Z1103,(R (R Z5178 u84 84) u114 114),Z1103,Z1103⟩,⟨Z1931,(R Z5711 u114 114),Z1931,Z1931⟩,⟨(R u56 Z2828 56),Z6582,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7845,(R u7 Z305 7)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),Z5294,(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u121 Z2119 121),Z5978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6782 u16 16) u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z606,Z4714,Z606,Z606⟩,⟨Z1584,(R Z5410 u90 90),Z1584,Z1584⟩,⟨(R Z2346 u110 110),Z6244,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3380,Z6920,Z3380,Z3380⟩⟩,⟨⟨Z887,(R (R Z5077 u84 84) u90 90),Z887,Z887⟩,⟨Z1818,(R Z5560 u114 114),Z1818,Z1818⟩,⟨(R Z2665 u99 99),Z6406,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3642,(R (R (R Z7434 u16 16) u28 28) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,(R Z7695 u28 28),(R u65 Z71 65)⟩,⟨Z1129,(R Z5201 u90 90),Z1129,Z1129⟩,⟨Z1969,(R (R Z5749 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u56 Z2891 56),(R Z6632 u99 99),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4420 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1381,(R Z5320 u90 90),Z1381,Z1381⟩,⟨(R u107 Z2219 107),Z6012,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3120,Z6805,Z3120,Z3120⟩⟩,⟨⟨Z647,(R (R (R Z4951 u63 63) u90 90) u127 127),Z647,Z647⟩,⟨Z1637,Z5457,Z1637,Z1637⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z6305 u16 16) u80 80),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3452,Z6980,Z3452,Z3452⟩⟩,⟨⟨Z961,(R Z5102 u84 84),Z961,Z961⟩,⟨Z1835,(R Z5592 u114 114),Z1835,Z1835⟩,⟨(R u56 Z2683 56),Z6448,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3689,(R (R Z7463 u16 16) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4175 u84 84),(R Z7744 u28 28),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),(R Z5229 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),Z5828,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2948 57),Z6680,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4551 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R (R Z5346 u90 90) u114 114),Z1447,Z1447⟩,⟨(R u12 Z2257 12),Z6060,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3203 126),Z6834,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4992,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5494 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),(R (R Z6332 u16 16) u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,Z7223,Z3524,Z3524⟩⟩,⟨⟨(R Z992 u28 28),(R (R Z5121 u84 84) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1867 u99 99),Z5633,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2740,(R Z6495 u28 28),Z2740,Z2740⟩,⟨Z3759,Z7497,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,Z7559,(R u65 Z23 65)⟩,⟨Z1073,(R Z5155 u84 84),Z1073,Z1073⟩,⟨Z1911,Z5683,Z1911,Z1911⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6548 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z288,Z4248,Z7806,Z288⟩,⟨(R (R Z1234 u84 84) u120 120),Z5266,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),(R (R Z5871 u63 63) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6726,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R (R u74 Z492 74) u76 76) u90 90),(R (R Z4670 u63 63) u127 127),(R (R (R u74 Z492 74) u76 76) u90 90),(R (R (R u74 Z492 74) u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R Z5380 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,Z6188,Z2310,Z2310⟩,⟨Z3335,(R Z6864 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z847 65),(R Z5062 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u114 114),Z5528,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2632,(R Z6376 u99 99),Z2632,Z2632⟩,⟨Z3596,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7623,(R u1 Z41 1)⟩,⟨Z1112,(R Z5185 u84 84),Z1112,Z1112⟩,⟨(R Z1948 u46 46),(R Z5732 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6600,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4330,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,(R Z5299 u114 114),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z5988,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6788 u16 16) u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4730 u63 63) u127 127),Z621,Z621⟩,⟨Z1600,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1600,Z1600⟩,⟨(R (R Z2427 u43 43) u63 63),Z6260,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3386,(R (R Z6934 u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1822,(R (R Z5565 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2670,Z6418,Z2670,Z2670⟩,⟨Z3651,(R (R (R Z7445 u16 16) u28 28) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4098 u114 114),Z7725,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5206 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u110 110),(R Z5777 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6644 u99 99),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z334,Z4474,Z334,Z334⟩,⟨Z1389,(R Z5329 u90 90),Z1389,Z1389⟩,⟨(R u107 Z2228 107),Z6024,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6811 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z652,(R (R Z4965 u63 63) u127 127),Z652,Z652⟩,⟨Z1650,(R (R Z5463 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2486,(R (R (R Z6310 u16 16) u28 28) u80 80),Z2486,Z2486⟩,⟨Z3458,(R Z6993 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z968 u84 84),(R Z5107 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1844,Z5601,Z1844,Z1844⟩,⟨Z2700,Z6460,Z2700,Z2700⟩,⟨Z3712,(R (R (R Z7470 u16 16) u80 80) u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7750 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z5237,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R (R Z5834 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6688,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4582,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1469 u30 30),(R Z5352 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u12 Z2261 12),(R Z6076 u99 99),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6839 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5015 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5499,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),(R (R Z6342 u16 16) u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3533,(R Z7273 u99 99),Z3533,Z3533⟩⟩,⟨⟨Z1044,(R Z5127 u84 84),Z1044,Z1044⟩,⟨Z1876,(R Z5641 u114 114),Z1876,Z1876⟩,⟨Z2749,Z6502,Z2749,Z2749⟩,⟨Z3764,(R Z7502 u28 28),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R Z7515 u99 99),(R u1 Z7 1)⟩,⟨Z1051,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1051,Z1051⟩,⟨Z1894,(R (R Z5652 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2764,Z6512,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4199,(R Z7758 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1197 56),(R (R Z5246 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2042 56),(R (R Z5846 u63 63) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2957 121),Z6710,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4587 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,(R Z5359 u90 90),Z1485,Z1485⟩,⟨(R u107 Z2271 107),Z6083,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3317,(R Z6844 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z5510,Z1724,Z1724⟩,⟨Z2581,Z6352,Z2581,Z2581⟩,⟨Z3564,Z7309,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,Z7584,(R u65 Z28 65)⟩,⟨Z1079,(R Z5168 u84 84),Z1079,Z1079⟩,⟨Z1921,(R (R (R Z5697 u63 63) u114 114) u127 127),Z1921,Z1921⟩,⟨(R u62 Z2792 62),(R Z6560 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z293,(R Z4266 u90 90),(R Z7822 u99 99),Z293⟩,⟨(R u121 Z1274 121),Z5275,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2082 u120 120),Z5956,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3022 57),Z6759,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1574,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1574,Z1574⟩,⟨(R Z2320 u46 46),(R Z6208 u99 99),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3353,Z6874,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z856 65),(R Z5068 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u114 114),Z5538,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2646,Z6386,Z2646,Z2646⟩,⟨Z3615,(R (R Z7412 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,Z7639,(R u65 Z64 65)⟩,⟨Z1121,(R Z5193 u90 90),Z1121,Z1121⟩,⟨Z1954,(R Z5739 u114 114),Z1954,Z1954⟩,⟨(R Z2877 u127 127),Z6612,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4383,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R (R Z5309 u63 63) u127 127),Z1370,Z1370⟩,⟨(R (R Z2161 u10 10) u46 46),Z5998,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨Z3106,Z6795,Z3106,Z3106⟩⟩,⟨⟨Z631,(R Z4914 u84 84),Z631,Z631⟩,⟨(R Z1605 u127 127),(R (R Z5430 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2434 107),Z6284,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3428,Z6948,Z3428,Z3428⟩⟩,⟨⟨Z938,(R Z5091 u84 84),Z938,Z938⟩,⟨Z1827,(R Z5575 u114 114),Z1827,Z1827⟩,⟨Z2676,Z6428,Z2676,Z2676⟩,⟨Z3665,(R (R (R Z7451 u16 16) u28 28) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z4123 u84 84),(R (R Z7734 u28 28) u99 99),Z141⟩,⟨(R u7 Z1148 7),Z5214,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6654,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4508,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1427,(R Z5336 u90 90),Z1427,Z1427⟩,⟨(R u107 (R Z2240 u99 99) 107),(R (R Z6044 u16 16) u80 80),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u62 Z3181 62),Z6820,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u74 Z683 74),Z4977,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1657 u80 80),Z5483,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z6318 u16 16) u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3505,Z7032,Z3505,Z3505⟩⟩,⟨⟨Z976,(R Z5113 u84 84),Z976,Z976⟩,⟨Z1860,Z5615,Z1860,Z1860⟩,⟨(R (R Z2717 u84 84) u120 120),Z6476,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3735,(R (R Z7484 u16 16) u80 80),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,Z7521,(R u1 Z16 1)⟩,⟨Z1058,(R (R Z5142 u84 84) u114 114),Z1058,Z1058⟩,⟨Z1899,Z5661,Z1899,Z1899⟩,⟨Z2770,Z6526,Z2770,Z2770⟩⟩,⟨⟨Z267,Z4215,(R Z7764 u28 28),Z267⟩,⟨Z1210,Z5251,Z1210,Z1210⟩,⟨Z2057,(R Z5855 u114 114),Z2057,Z2057⟩,⟨(R u121 Z2961 121),Z6717,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4646 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,(R (R Z5367 u90 90) u114 114),Z1496,Z1496⟩,⟨Z2279,Z6098,Z2279,Z2279⟩,⟨Z3321,(R Z6849 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5050 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1739,(R Z5515 u114 114),Z1739,Z1739⟩,⟨Z2586,Z6359,Z2586,Z2586⟩,⟨Z3570,(R Z7357 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R Z7593 u28 28),(R u65 Z32 65)⟩,⟨(R Z1100 u30 30),(R Z5174 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1925,(R (R Z5704 u63 63) u127 127),Z1925,Z1925⟩,⟨(R (R Z2821 u114 114) u120 120),Z6572,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨Z297,(R Z4288 u90 90),(R Z7832 u99 99),Z297⟩,⟨(R u121 Z1280 121),Z5290,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5972 u16 16) u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3048 121),(R Z6772 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R u12 (R Z572 u10 10) 12) u16 16) u28 28),(R (R Z4706 u63 63) u127 127),(R (R (R u12 (R Z572 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z572 u10 10) 12) u16 16) u28 28)⟩,⟨Z1580,(R (R Z5403 u90 90) u114 114),Z1580,Z1580⟩,⟨(R Z2342 u110 110),Z6224,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3373,Z6883,Z3373,Z3373⟩⟩,⟨⟨Z877,(R (R Z5073 u84 84) u90 90),Z877,Z877⟩,⟨(R Z1789 u43 43),(R Z5545 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2662 u99 99),Z6398,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3619,(R (R Z7421 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R Z7688 u28 28),(R u65 Z68 65)⟩,⟨Z1126,(R Z5197 u90 90),Z1126,Z1126⟩,⟨Z1962,Z5745,Z1962,Z1962⟩,⟨(R u56 Z2885 56),Z6622,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4407,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,(R Z5316 u90 90),Z1375,Z1375⟩,⟨(R u74 Z2177 74),Z6006,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3117,Z6801,Z3117,Z3117⟩⟩,⟨⟨Z641,(R Z4940 u90 90),Z641,Z641⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5450,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R Z6298 u16 16) u80 80),Z2454,Z2454⟩,⟨Z3443,(R Z6972 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z943,(R Z5097 u84 84),Z943,Z943⟩,⟨Z1831,(R (R Z5583 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2680,Z6440,Z2680,Z2680⟩,⟨Z3675,(R (R Z7458 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z164,(R Z4147 u84 84),(R Z7740 u28 28),Z164⟩,⟨(R u71 Z1163 71),(R (R Z5221 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R Z5824 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6666,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4530 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5342 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2254,Z6054,Z2254,Z2254⟩,⟨(R u126 Z3199 126),(R Z6829 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z705,(R Z4985 u114 114),Z705,Z705⟩,⟨(R u1 Z1666 1),Z5489,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R (R Z6326 u16 16) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3515,Z7204,Z3515,Z3515⟩⟩,⟨⟨Z983,(R Z5117 u84 84),Z983,Z983⟩,⟨Z1864,Z5627,Z1864,Z1864⟩,⟨Z2729,Z6488,Z2729,Z2729⟩,⟨Z3741,(R Z7491 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,(R Z7529 u28 28),(R u65 Z20 65)⟩,⟨Z1067,(R Z5150 u84 84),Z1067,Z1067⟩,⟨Z1905,(R (R Z5671 u63 63) u127 127),Z1905,Z1905⟩,⟨(R u62 Z2777 62),(R Z6536 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z271,Z4228,(R Z7798 u99 99),Z271⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5262 u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2069,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2069,Z2069⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6723,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R u74 Z489 74) u76 76) u90 90),Z4658,(R (R (R u74 Z489 74) u76 76) u90 90),(R (R (R u74 Z489 74) u76 76) u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5376 u90 90) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2294 u76 76),(R (R Z6176 u16 16) u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3326,Z6859,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z840 65),(R Z5058 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,Z5524,Z1751,Z1751⟩,⟨Z2623,Z6368,Z2623,Z2623⟩,⟨Z3593,Z7391,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R Z7612 u99 99),(R u1 Z36 1)⟩,⟨Z1105,(R (R Z5179 u84 84) u114 114),Z1105,Z1105⟩,⟨Z1937,Z5712,Z1937,Z1937⟩,⟨(R u56 Z2829 56),Z6584,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7848,(R u7 Z306 7)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),Z5296,(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5980,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3071,(R (R (R Z6783 u16 16) u28 28) u80 80),Z3071,Z3071⟩⟩,⟨⟨Z609,Z4716,Z609,Z609⟩,⟨Z1585,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1585,Z1585⟩,⟨Z2347,Z6247,Z2347,Z2347⟩,⟨Z3382,(R Z6925 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,Z5561,Z1819,Z1819⟩,⟨Z2666,Z6408,Z2666,Z2666⟩,⟨Z3644,(R (R Z7440 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z4079,(R Z7696 u28 28),Z88⟩,⟨(R u7 Z1132 7),(R (R Z5202 u90 90) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u110 110),(R (R Z5752 u63 63) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 Z2894 56),(R Z6634 u99 99),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4431,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,(R (R Z5321 u90 90) u114 114),Z1384,Z1384⟩,⟨(R u107 Z2221 107),Z6016,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3121,Z6806,Z3121,Z3121⟩⟩,⟨⟨Z649,Z4955,Z649,Z649⟩,⟨Z1639,(R Z5458 u114 114),Z1639,Z1639⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z6306 u16 16) u80 80),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3454,(R Z6982 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z964 u84 84),(R Z5103 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1836,Z5594,Z1836,Z1836⟩,⟨(R u56 Z2684 56),Z6450,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3707,(R (R Z7464 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4182 u84 84),(R Z7746 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z5231,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),Z5830,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z6682,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4559,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1459,(R Z5347 u90 90),Z1459,Z1459⟩,⟨(R u12 Z2258 12),Z6068,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3204 126),Z6835,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4995,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5495 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R (R Z6336 u16 16) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,(R Z7241 u99 99),Z3527,Z3527⟩⟩,⟨⟨(R Z996 u28 28),(R Z5123 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1868 u99 99),Z5634,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2741,(R Z6496 u28 28),Z2741,Z2741⟩,⟨Z3760,Z7499,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,Z7562,(R u65 Z24 65)⟩,⟨Z1074,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1074,Z1074⟩,⟨Z1914,(R (R Z5686 u63 63) u127 127),Z1914,Z1914⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6550 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z289,(R (R Z4250 u63 63) u127 127),Z7808,Z289⟩,⟨Z1235,(R (R Z5267 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2078,Z5878,Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6727,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4671 u63 63) u127 127),Z493,Z493⟩,⟨(R u126 Z1542 126),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2313,Z6190,Z2313,Z2313⟩,⟨Z3337,(R Z6865 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,Z5530,Z1760,Z1760⟩,⟨Z2635,Z6378,Z2635,Z2635⟩,⟨Z3609,(R (R Z7403 u16 16) u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,Z7625,(R u1 Z42 1)⟩,⟨Z1114,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1114,Z1114⟩,⟨(R Z1949 u46 46),Z5733,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6602 u99 99),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4339,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1359,(R Z5301 u114 114),Z1359,Z1359⟩,⟨(R u121 Z2128 121),(R Z5990 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6789 u16 16) u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z623,(R (R Z4731 u63 63) u127 127),Z623,Z623⟩,⟨(R Z1601 u127 127),Z5418,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u107 Z2428 107),Z6264,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3388,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5084 u84 84) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1823,(R Z5566 u114 114),Z1823,Z1823⟩,⟨(R u56 Z2671 56),Z6420,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3653,(R (R (R (R Z7446 u16 16) u28 28) u80 80) u99 99),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,Z7728,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1977,Z1977⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6646 u99 99),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4475,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,(R Z5330 u90 90),Z1390,Z1390⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6026,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6813,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),Z4966,(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R Z1653 u80 80),Z5468,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2488,(R (R (R Z6311 u16 16) u28 28) u80 80),Z2488,Z2488⟩,⟨Z3495,(R Z6996 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z969,(R Z5108 u84 84),Z969,Z969⟩,⟨Z1855,(R Z5602 u114 114),Z1855,Z1855⟩,⟨(R (R Z2713 u114 114) u120 120),Z6464,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3713,(R (R (R Z7472 u16 16) u80 80) u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z7751 u28 28) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1177,Z5239,Z1177,Z1177⟩,⟨(R Z2024 u99 99),(R (R Z5837 u63 63) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2953 121),Z6694,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4583,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1470 u30 30),(R Z5353 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u12 Z2262 12),Z6078,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3302 126),(R Z6840 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5020 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1706 u99 99),(R (R Z5502 u63 63) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2556 u114 114),(R (R Z6343 u16 16) u80 80),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3534,(R Z7274 u99 99),Z3534,Z3534⟩⟩,⟨⟨Z1046,(R Z5128 u84 84),Z1046,Z1046⟩,⟨Z1879,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1879,Z1879⟩,⟨Z2752,Z6504,Z2752,Z2752⟩,⟨Z3775,Z7508,Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35853 ok35853)
