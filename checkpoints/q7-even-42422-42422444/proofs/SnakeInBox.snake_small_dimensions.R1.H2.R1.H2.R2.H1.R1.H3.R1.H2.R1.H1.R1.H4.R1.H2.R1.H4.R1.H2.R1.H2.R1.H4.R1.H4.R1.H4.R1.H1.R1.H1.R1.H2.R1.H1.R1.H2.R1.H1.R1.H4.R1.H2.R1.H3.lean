import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s25816 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 981886979388424216) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11879702701) (lf 8265060179407863906358) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672278) (lf 8560081960708442816524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277079)) (node (node (lf 1695879) (lf 7822239228152575868956) (lf 1695879) (lf 1695879)) (node (lf 12819292319) (lf 1116994970223247418) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 7674539171474529533974) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490145)) (node (node (lf 120407060603027) (lf 136350985551916) (lf 120407060603027) (lf 120407060603027)) (node (lf 927851487757353094) (lf 1117018059967332438) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66528037642343) (lf 7453250305681208459296) (lf 66528037642343) (lf 66528037642343)) (lf 954848892238331932)) (node (node (lf 8338730055520019054755) (lf 15435956326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793800333) (lf 7305703361494888349704) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 891817192172601406) (lf 2023635) (lf 2023635)) (lf 1008918476045942860))) (node (node (node (lf 7158066364012550996100) (lf 981896874993221656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416491669) (lf 8412697182392592056374) (lf 12416491669) (lf 12416491669)) (node (lf 12765570287955625001034) (lf 5903633724897170210836) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3195179)) (node (node (lf 1543675923) (lf 7527172387765978988572) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 981894677446475848) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 882806692101259286) (lf 6778806339) (lf 6778806339)) (lf 3506547)) (node (node (lf 33537050976269) (lf 119859250413626) (lf 33537050976269) (lf 33537050976269)) (node (lf 12101532530700077023300) (lf 7231754255613330292744) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040960227) (lf 8560172043696106668064) (lf 16040960227) (lf 16040960227)) (lf 13691347020)) (node (node (lf 819750800901554310) (lf 8264979109117012951084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 8191237149027105013768) (lf 16040714439) (lf 16040714439)) (node (lf 974903) (lf 999913478834339920) (lf 974903) (lf 974903)) (lf 136348502523990))) (node (node (node (lf 13221798021) (lf 1035947767908483096) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925158) (lf 8412616119798322495546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 7231844334202947633172) (lf 6510321749) (lf 6510321749)) (lf 3309887)) (node (node (lf 46731190509573) (lf 8265096193911231774748) (lf 46731190509573) (lf 46731190509573)) (node (lf 55531042054213) (lf 8486484170782192386124) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304034852) (lf 8560289131788860375062) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3539325)) (node (node (lf 990879889489035404) (lf 13690912844) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8560226109437932765320) (lf 5682272789415183171592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693613) (lf 855785095410728998) (lf 7315693613) (lf 7315693613)) (lf 819749699509993516)) (node (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 123159329751244) (lf 7010429357724455305228) (lf 123159329751244) (lf 123159329751244)) (node (lf 1153058410315186360) (lf 8781695136252470034526) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 954848888546885656))) (node (node (node (lf 1663115) (lf 123155772080156) (lf 1663115) (lf 1663115)) (node (lf 102816351084699) (lf 954865383100809274) (lf 102816351084699) (lf 102816351084699)) (node (lf 8265136760400524181660) (lf 1044936278552674324) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391829)) (node (node (lf 86871553228934) (lf 8486511165991677591580) (lf 86871553228934) (lf 86871553228934)) (node (lf 125908377182341) (lf 981901274516242516) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 7453250302382673575962) (lf 57731273252903) (lf 57731273252903)) (lf 9060401176)) (node (node (lf 15100813471) (lf 15301640278) (lf 15100813471) (lf 15100813471)) (node (lf 44535388921869) (lf 6125039683181291503624) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 999900283755282474) (lf 62129856913457) (lf 62129856913457)) (lf 1008906381418037302)) (node (node (lf 792728653582860428) (lf 1035922479812231212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308438262509879364) (lf 7010456379322219577356) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3227907) (lf 16643981336)))) (node (node (node (node (lf 1335429) (lf 102262098051096) (lf 1335429) (lf 1335429)) (node (lf 1499315) (lf 9150503894947532996662) (lf 1499315) (lf 1499315)) (node (lf 16711950549) (lf 936849886958714892) (lf 16711950549) (lf 16711950549)) (lf 3162395)) (node (node (lf 927837191354269830) (lf 8486322014807327686684) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 17248542905) (lf 8412634141893413404744) (lf 17248542905) (lf 17248542905)) (node (lf 15101321425) (lf 7231844335302459260950) (lf 15101321425) (lf 15101321425)) (lf 3391845)) (node (node (lf 120409073868947) (lf 116560447045686) (lf 120409073868947) (lf 120409073868947)) (node (lf 1035941177349128326) (lf 1008926170815397978) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227529) (lf 891813892027105312) (lf 62129454227529) (lf 62129454227529)) (lf 1026906486276390940)) (node (node (lf 125905692565667) (lf 7527091331768779194412) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707800064226900869260) (lf 855785093397463048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 1044939579503476798) (lf 1728691) (lf 1728691)) (lf 116557292945492))) (node (node (node (lf 2483134469) (lf 112157702848536) (lf 2483134469) (lf 2483134469)) (node (lf 11946721428) (lf 8412724203990356328502) (lf 11946721428) (lf 11946721428)) (node (lf 122610245066907) (lf 7453160227091591118868) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 10403094675) (lf 8486403079600620503068) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 1035937872975020104) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 999900282413105174) (lf 15369789603) (lf 15369789603)) (lf 3424633)) (node (node (lf 88521223397525) (lf 12483166266) (lf 88521223397525) (lf 88521223397525)) (node (lf 14027399367) (lf 8559919828922833928200) (lf 14027399367) (lf 14027399367)) (node (lf 16040878251) (lf 8560181050895361425440) (lf 16040878251) (lf 16040878251)) (lf 1138774)) (node (node (lf 8486322024707295297670) (lf 900814489246040108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192781) (lf 8560181037701221892104) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130743) (lf 1071978769453793374) (lf 16712130743) (lf 16712130743)) (lf 1117012563684425818))) (node (node (node (lf 1630343) (lf 123152819290136) (lf 1630343) (lf 1630343)) (node (lf 1515703) (lf 918836584336949306) (lf 1515703) (lf 1515703)) (node (lf 6241820701) (lf 8191075026037589147668) (lf 6241820701) (lf 6241820701)) (lf 3162439)) (node (node (lf 14295408787) (lf 9150539909450900865052) (lf 14295408787) (lf 14295408787)) (node (lf 117111478853827) (lf 8486511192379956658252) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307766132933) (lf 7010483408616565243930) (lf 130307766132933) (lf 130307766132933)) (lf 3441023)) (node (node (lf 14966595743) (lf 126457528238156) (lf 14966595743) (lf 14966595743)) (node (lf 181424519471170) (lf 828744803935240200) (lf 181424519471170) (lf 181424519471170)) (node (lf 1941677) (lf 936849888703545382) (lf 1941677) (lf 1941677)) (lf 981879286095626284)) (node (node (lf 59926403964941) (lf 1008900880974135340) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 5682272791614206427148) (lf 5839167571) (lf 5839167571)) (lf 1711431637323710524) (lf 11543085080))) (node (node (node (lf 112710479093893) (lf 136349911810076) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816283967642) (lf 1026922976333447226) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510338135) (lf 7453367392674450538516) (lf 6510338135) (lf 6510338135)) (lf 3359063)) (node (node (lf 18143619768341) (lf 9150611967044938924060) (lf 18143619768341) (lf 18143619768341)) (node (lf 8412670170696942895236) (lf 9150593983432754987092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008828350631) (lf 936849887898239002) (lf 127008828350631) (lf 127008828350631)) (lf 125353386082328)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947084) (lf 7305631303900850290696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992464) (lf 7674755355251759988778) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 100064618741814)) (node (node (lf 1062946280693858444) (lf 7822257256844736544822) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262509764628) (lf 7305631306099873546252) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3326211) (lf 1008900880973791256)))) (node (node (node (node (lf 1335431) (lf 109956934729752) (lf 1335431) (lf 1335431)) (node (lf 12550856883) (lf 8486457137089800208438) (lf 12550856883) (lf 12550856883)) (node (lf 16644833492) (lf 7231979437793722482700) (lf 16644833492) (lf 16644833492)) (lf 3391773)) (node (node (lf 663565) (lf 7527109337371195686940) (lf 663565) (lf 663565)) (node (lf 17248493745) (lf 8486457146985404858440) (lf 17248493745) (lf 17248493745)) (node (lf 15101305041) (lf 8560009908611962896406) (lf 15101305041) (lf 15101305041)) (lf 3375473)) (node (node (lf 8043618171440365453450) (lf 125356540198966) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 1026943867859796064) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608659657) (lf 1044936279357980704) (lf 128108608659657) (lf 128108608659657)) (lf 11543830572)) (node (node (lf 15369281669) (lf 8264961094718503436332) (lf 15369281669) (lf 15369281669)) (node (lf 14027448523) (lf 936849886690279432) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 936856486981271620) (lf 958549) (lf 958549)) (lf 1026937272601968724))) (node (node (node (lf 10000343173) (lf 119852807929880) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578646) (lf 8486529194683838267446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253801626) (lf 6125012668180596998164) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359035)) (node (node (lf 12013723795) (lf 8043699236229295472668) (lf 12013723795) (lf 12013723795)) (node (lf 13624729795) (lf 8486457149184428113996) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 7453367393773962166294) (lf 1859779) (lf 1859779)) (lf 3539321)) (node (node (lf 88521223348365) (lf 13422477384) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027399365) (lf 6493920521460625080328) (lf 14027399365) (lf 14027399365)) (node (lf 130857723052202) (lf 7453232293481722200100) (lf 130857723052202) (lf 130857723052202)) (lf 15033524320)) (node (node (lf 163831125213227) (lf 900814490990870572) (lf 163831125213227) (lf 163831125213227)) (node (lf 7583965257) (lf 8191291192222633558024) (lf 7583965257) (lf 7583965257)) (node (lf 1693419988264583272) (lf 8560181070686570725444) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1117018061242564708))) (node (node (node (lf 9195012228) (lf 94568469331996) (lf 9195012228) (lf 9195012228)) (node (lf 1531963) (lf 8486421110491804434490) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 7453250299084138692628) (lf 14832853197) (lf 14832853197)) (lf 3342663)) (node (node (lf 14295408773) (lf 1035913683047989276) (lf 14295408773) (lf 14295408773)) (node (lf 117111747322053) (lf 9150611993433217990732) (lf 117111747322053) (lf 117111747322053)) (node (lf 1062977070778040516) (lf 6493992588950267789338) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 1138712)) (node (node (lf 12819095703) (lf 119860995244116) (lf 12819095703) (lf 12819095703)) (node (lf 13758980291) (lf 7674521149379438624776) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 7453340380972290916390) (lf 1957999) (lf 1957999)) (lf 1116987274916986924)) (node (node (lf 33538124849165) (lf 8265123224305089069100) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698586323) (lf 7674521151578461880332) (lf 14698586323) (lf 14698586323)) (lf 17181802716) (lf 13690830872))) (node (node (node (lf 918820095354028164) (lf 7822194192156302082076) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1423171021246398492) (lf 8412697184591615311930) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 123160269373646) (lf 8191246162823429537812) (lf 123160269373646) (lf 123160269373646)) (lf 3359067)) (node (node (lf 1261025489527685140) (lf 112161729380396) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 56629748359235) (lf 1026940568519524438) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870068535266394278) (lf 8560172040397571784730) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 136348502523928)) (node (node (lf 11476967587) (lf 136354072559706) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 8560009900915381501960) (lf 114912724082829) (lf 114912724082829)) (node (lf 958547) (lf 936849889374634032) (lf 958547) (lf 958547)) (lf 109960223178824)) (node (node (lf 16040468655) (lf 7527172402059630149686) (lf 16040468655) (lf 16040468655)) (node (lf 14832804037) (lf 7453223273088327909388) (lf 14832804037) (lf 14832804037)) (lf 3547567) (lf 1116987273641295896)))) (node (node (node (node (lf 1597579) (lf 1035937872303685656) (lf 1597579) (lf 1597579)) (node (lf 12550824083) (lf 1035927976699150390) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7674755338759085572108) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 401441) (lf 8412553052910864777244) (lf 401441) (lf 401441)) (node (lf 140750240546992) (lf 1026930672914841672) (lf 140750240546992) (lf 140750240546992)) (node (lf 17248821409) (lf 828759098526138390) (lf 17248821409) (lf 17248821409)) (lf 3482023)) (node (node (lf 18143888236557) (lf 109963645616186) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729796874309) (lf 999883787524096026) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093924) (lf 7305793446681575456800) (lf 136355080093924) (lf 136355080093924)) (lf 12483354682)) (node (node (lf 1324114369164140578) (lf 7379535393577343860780) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13893198023) (lf 7453340364479616499720) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 999907981276201030) (lf 8121147479) (lf 8121147479)) (lf 119856096297046))) (node (node (node (lf 11074117765) (lf 7516897304) (lf 11074117765) (lf 11074117765)) (node (lf 135802505339063) (lf 1116992771199991862) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321755) (lf 6272613642368306118676) (lf 6510321755) (lf 6510321755)) (lf 3309885)) (node (node (lf 7748434236364146507923) (lf 918820093407363100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8338874188302428700867) (lf 112157702930508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 8560181045397803286550) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391869)) (node (node (lf 720662262378037388) (lf 126457259802696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638077641) (lf 7453151213295266594824) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 8560081973902582349860) (lf 7584194661) (lf 7584194661)) (lf 1106032)) (node (node (lf 12550774955) (lf 8412634126500250615852) (lf 12550774955) (lf 12550774955)) (node (lf 123709085573321) (lf 5903624713299868942348) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130745) (lf 8191291226307494019142) (lf 16712130745) (lf 16712130745)) (lf 10469212184))) (node (node (node (lf 13422895236) (lf 112160655638556) (lf 13422895236) (lf 13422895236)) (node (lf 11584834534455804051482) (lf 8043735281518988918842) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101304989) (lf 855785094202769428) (lf 15101304989) (lf 15101304989)) (lf 3375437)) (node (node (lf 47832447000599) (lf 8486484144393913319452) (lf 47832447000599) (lf 47832447000599)) (node (lf 117111478853765) (lf 116555749441620) (lf 117111478853765) (lf 117111478853765)) (node (lf 1062977070777794724) (lf 7453232287984164061210) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 112159246352408)) (node (node (lf 53328528777241) (lf 14227996756) (lf 53328528777241) (lf 53328528777241)) (node (lf 14698504387) (lf 7453178234893030866952) (lf 14698504387) (lf 14698504387)) (node (lf 131407076245678) (lf 7453277332776530870314) (lf 131407076245678) (lf 131407076245678)) (lf 100064618528822)) (node (node (lf 97318390243469) (lf 1008900882047959084) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 6125012663782550487052) (lf 14698569875) (lf 14698569875)) (lf 210014640521278) (lf 15033171992))) (node (node (node (lf 1433739) (lf 774704905331245084) (lf 1433739) (lf 1433739)) (node (lf 12819325111) (lf 1008908578629353530) (lf 12819325111) (lf 12819325111)) (node (lf 123160269275294) (lf 5903651740395191353366) (lf 123160269275294) (lf 123160269275294)) (lf 3318163)) (node (node (lf 87421711769747) (lf 123156845821996) (lf 87421711769747) (lf 87421711769747)) (node (lf 1468229559387742274) (lf 1026943867054456918) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 9076870067985174806694) (lf 7453223284083444187168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 819740903416971292)) (node (node (lf 12013854883) (lf 136354475212896) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323589) (lf 7674593206973476683784) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 7453340386469849055280) (lf 811059) (lf 811059)) (lf 954875280517398604)) (node (node (lf 12819226791) (lf 900819988549009462) (lf 12819226791) (lf 12819226791)) (node (lf 990909030104334484) (lf 7453250294686092181516) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195157) (lf 900822184887795736))))) (node (node (node (node (node (lf 1106053) (lf 1008908577555300376) (lf 1106053) (lf 1106053)) (node (lf 11879694508) (lf 8412634131997808754742) (lf 11879694508) (lf 11879694508)) (node (lf 12618104419007622332438) (lf 855785093665898508) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326231)) (node (node (lf 1433759) (lf 8043600157037493141532) (lf 1433759) (lf 1433759)) (node (lf 860289795624386718) (lf 918844280918343752) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457348640) (lf 6051252714582900473878) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3514795)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (node (lf 8486430125394151096454) (lf 126451354222678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 7231916398394055458848) (lf 62129454243913) (lf 62129454243913)) (lf 85771235803164)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 7453277314084833198088) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 909831590682116158) (lf 2023603) (lf 2023603)) (lf 1026932874555457612))) (node (node (node (lf 1089541) (lf 1008918473160097816) (lf 1089541) (lf 1089541)) (node (lf 12349489316) (lf 8486484158687564480566) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287955625000986) (lf 6493929535256949604372) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3244331)) (node (node (lf 1812111379) (lf 8043681221830785957916) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 8486511190180933402696) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 891813891356016662) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 123157785346106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12101532530700077006856) (lf 7305541231908302716936) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040960203) (lf 7453376406470775062560) (lf 16040960203) (lf 16040960203)) (lf 14228185172)) (node (node (lf 1035923583015338118) (lf 8412553061706957799468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 8560172030501967134728) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 1044949475108126800) (lf 7986798647) (lf 7986798647)) (lf 1008926172627337306))) (node (node (node (lf 1122439) (lf 119854284357656) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651925142) (lf 900822187572265018) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 7305631310497920057364) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 10182728842672787832836) (lf 8412670146501176623132) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 55531042086981) (lf 981896876469731404) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425509) (lf 6125039693076896153626) (lf 128108474425509) (lf 128108474425509)) (lf 3359103)) (node (node (lf 10805829787) (lf 119860458373196) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 5903633718300100444168) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 882806693175001126) (lf 7315497005) (lf 7315497005)) (lf 918828891312324652)) (node (node (lf 26941055131685) (lf 8412670155297269645356) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751240) (lf 7231790286609372577804) (lf 123159329751240) (lf 123159329751240)) (lf 893021) (lf 1008892084880637976))) (node (node (node (lf 1155085) (lf 125354795368476) (lf 1155085) (lf 1155085)) (node (lf 104466155454634) (lf 9150539925943575281722) (lf 104466155454634) (lf 104466155454634)) (node (lf 1826911) (lf 1071957876316946452) (lf 1826911) (lf 1826911)) (lf 3424597)) (node (node (lf 100065692762246) (lf 1008892085954936860) (lf 100065692762246) (lf 100065692762246)) (node (lf 8412670172896167502018) (lf 9150566961834990714964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 828759098794573850) (lf 61029808136231) (lf 61029808136231)) (lf 119855827861528)) (node (node (lf 15100813469) (lf 15435874390) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 6493974564656153624584) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 1044936280029069354) (lf 62129856716849) (lf 62129856716849)) (lf 1026920779927552054)) (node (node (lf 1062946280693907620) (lf 1116987273641852972) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308438262509879316) (lf 7453178237092054122508) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3260675) (lf 918828887084204056)))) (node (node (node (node (lf 1597573) (lf 1116994970222805016) (lf 1597573) (lf 1597573)) (node (lf 1532083) (lf 8043735279319965663286) (lf 1532083) (lf 1532083)) (node (lf 16711852233) (lf 999900281742016524) (lf 16711852233) (lf 16711852233)) (lf 3244315)) (node (node (lf 106505) (lf 819740901605031964) (lf 106505) (lf 106505)) (node (lf 12819243169) (lf 8486421118188385828936) (lf 12819243169) (lf 12819243169)) (node (lf 17248821471) (lf 7453205264187376533526) (lf 17248821471) (lf 17248821471)) (lf 3424613)) (node (node (lf 6862900449933387776138) (lf 12214517814) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 909828290536620064) (lf 66527500738633) (lf 66527500738633)) (lf 1035913685262712860)) (node (node (lf 15369281699) (lf 7822239236948668891180) (lf 15369281699) (lf 15369281699)) (node (lf 8707854109071898132620) (lf 882806691161735176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135255098540210) (lf 1071961177267748926) (lf 135255098540210) (lf 135255098540210)) (lf 116557561380948))) (node (node (node (lf 4630618117) (lf 1026937269984591896) (lf 4630618117) (lf 4630618117)) (node (lf 12349374612) (lf 8486511180285328752694) (lf 12349374612) (lf 12349374612)) (node (lf 122610245001371) (lf 7674521155976508391444) (lf 122610245001371) (lf 122610245001371)) (lf 3408183)) (node (node (lf 12013707411) (lf 900805694897848348) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 8043735291414593568844) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 1044936278686892054) (lf 1892579) (lf 1892579)) (lf 3449251)) (node (node (lf 88521223397517) (lf 136351925076026) (lf 88521223397517) (lf 88521223397517)) (node (lf 114912455614601) (lf 5534689829625983565832) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040681643) (lf 7674755349754201849888) (lf 16040681643) (lf 16040681643)) (lf 14630838362)) (node (node (lf 1400875) (lf 8043681230626878980140) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 7674755336560062316552) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 1071984267011932264) (lf 16577781943) (lf 16577781943)) (lf 1026943869671735392))) (node (node (node (lf 1677795333) (lf 1035953265466703896) (lf 1677795333) (lf 1677795333)) (node (lf 16711622839) (lf 8043699252721969889338) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 8560009907512451268628) (lf 6241755165) (lf 6241755165)) (lf 3211591)) (node (node (lf 10537312389) (lf 981870486714236956) (lf 10537312389) (lf 10537312389)) (node (lf 125907571876035) (lf 1008918474234003532) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132901) (lf 7453205266386399789082) (lf 130307766132901) (lf 130307766132901)) (lf 3506559)) (node (node (lf 10671579287) (lf 13691125836) (lf 10671579287) (lf 10671579287)) (node (lf 120410416455883) (lf 7231799291609604079624) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 999900283486847014) (lf 15906676941) (lf 15906676941)) (lf 1008900883859898412)) (node (node (lf 33538393350181) (lf 1026915279752052780) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107603027) (lf 828744804203675660) (lf 6107603027) (lf 6107603027)) (lf 2105581) (lf 12214255640))) (node (node (node (lf 112711552835717) (lf 6715389547731715719196) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094124077) (lf 102262098280506) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 7674728321559367811092) (lf 6376087639) (lf 6376087639)) (lf 3408215)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172895966150788) (lf 1026937270790029396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 999900282681540634) (lf 135805726941383) (lf 135805726941383)) (lf 126452897726488)) (node (node (lf 2885984291) (lf 125358956118106) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114897932) (lf 7453205256490795139080) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312605488510992432) (lf 8560199070791429079082) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 900822189115768890)) (node (node (lf 11879702699) (lf 8264979114614571089974) (lf 11879702699) (lf 11879702699)) (node (lf 14295916741) (lf 7453205258689818394636) (lf 14295916741) (lf 14295916741)) (lf 3449251) (lf 1026915279751708696)))) (node (node (node (node (lf 1597575) (lf 981894675969933336) (lf 1597575) (lf 1597575)) (node (lf 12282388643) (lf 954863184077553718) (lf 12282388643) (lf 12282388643)) (node (lf 16644735176) (lf 7453340366678639755276) (lf 16644735176) (lf 16644735176)) (lf 3490077)) (node (node (lf 270345) (lf 7822257242551085383708) (lf 270345) (lf 270345)) (node (lf 17248493729) (lf 954873079682203720) (lf 17248493729) (lf 17248493729)) (node (lf 15101304993) (lf 828753600967917590) (lf 15101304993) (lf 15101304993)) (lf 3408241)) (node (node (lf 8043618172539877081226) (lf 126456051843126) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57729796874311) (lf 9150612004428334268512) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 1071957877122252832) (lf 136904835915977) (lf 136904835915977)) (lf 11543863340)) (node (node (lf 1026915284114751620) (lf 8412535047308448284716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 999900281473581064) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 1044942878038360132) (lf 2023543) (lf 2023543)) (lf 1035944471588290644))) (node (node (node (lf 11074084997) (lf 123151745466392) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957927) (lf 1026920778115612726) (lf 101717107957927) (lf 101717107957927)) (node (lf 990912328639266970) (lf 6272586620770541846548) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391803)) (node (node (lf 14161207443) (lf 8265060165114212745244) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 954875278705459276) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 7674728322658879438870) (lf 1859747) (lf 1859747)) (lf 3187075)) (node (node (lf 121506840682645) (lf 119860189937736) (lf 121506840682645) (lf 121506840682645)) (node (lf 114912455598217) (lf 828743704423596040) (lf 114912455598217) (lf 114912455598217)) (node (lf 129757540335786) (lf 7453250307880231714852) (lf 129757540335786) (lf 129757540335786)) (lf 15301927012)) (node (node (lf 163831125205026) (lf 918828887755554860) (lf 163831125205026) (lf 163831125205026)) (node (lf 7584096337) (lf 8560226073697495678984) (lf 7584096337) (lf 7584096337)) (node (lf 1693419988264583272) (lf 8191291225207982391364) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 126453166243942))) (node (node (node (lf 109960357789828) (lf 100066027552796) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638710399003) (lf 918836586081779770) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853149) (lf 828759098391920660) (lf 14832853149) (lf 14832853149)) (lf 3457353)) (node (node (lf 954848892909928580) (lf 1116978477548617756) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840344261) (lf 1035940071998275660) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062977070778040484) (lf 7453223280784909303834) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 94567328481304)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (node (lf 14698520779) (lf 8191029983444245594120) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 8191246172719034187814) (lf 7584211047) (lf 7584211047)) (lf 900819990092513334)) (node (node (lf 97318390292645) (lf 981879284283686956) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 8191029985643268849676) (lf 14295916739) (lf 14295916739)) (lf 7449862207) (lf 14227767320))) (node (node (node (lf 918828891447050372) (lf 774704903586414620) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564735) (lf 981886980865081402) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 7674755343157132083220) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391835)) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 1035947767908483158) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 7453376403172240179226) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 10470088732)) (node (node (lf 12013838499) (lf 125359358771296) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849541) (lf 7674584199774221926408) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 999900284157935664) (lf 974947) (lf 974947)) (lf 981894679258415176)) (node (node (lf 11745452199) (lf 8043681236124437119030) (lf 11745452199) (lf 11745452199)) (node (lf 14832803989) (lf 8560027917512914272268) (lf 14832803989) (lf 14832803989)) (lf 3383707) (lf 1026920777309929496)))) (node (node (node (node (lf 1335443) (lf 109958679560216) (lf 1335443) (lf 1335443)) (node (lf 12416606373) (lf 100063075024950) (lf 12416606373) (lf 12416606373)) (node (lf 52233044189211) (lf 8560199054298754662412) (lf 52233044189211) (lf 52233044189211)) (lf 3227943)) (node (node (lf 663585) (lf 8486340029205837201436) (lf 663585) (lf 663585)) (node (lf 140750240546976) (lf 109958679674952) (lf 140750240546976) (lf 140750240546976)) (node (lf 9445746397716005126304) (lf 7453277321781414592534) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3506545)) (node (node (lf 33537319477275) (lf 112162668904506) (lf 33537319477275) (lf 33537319477275)) (node (lf 44535120437257) (lf 5460866824533992112136) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 7453367399271520305184) (lf 128108541542600) (lf 128108541542600)) (lf 12483387450)) (node (node (lf 100617059360931) (lf 7822257251347178405932) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966972619) (lf 7305793433487435923464) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 1044943977549987910) (lf 8121147447) (lf 8121147447)) (lf 125353386082390))) (node (node (node (lf 13221601413) (lf 136347495612440) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669463) (lf 7527172404258653405242) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869909) (lf 6493974571253223391252) (lf 6241869909) (lf 6241869909)) (lf 3211583)) (node (node (lf 1220629) (lf 9150503880653881835548) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1117004865827684428) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 7674755344256643710998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3416479)) (node (node (lf 990879889489084564) (lf 13422690376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14027399305) (lf 7674512142180183867400) (lf 14027399305) (lf 14027399305)) (node (lf 7584194637) (lf 7453250308979743342630) (lf 7584194637) (lf 7584194637)) (lf 1138800)) (node (node (lf 12550791339) (lf 918828889500385324) (lf 12550791339) (lf 12550791339)) (node (lf 123709085556937) (lf 6272559594774731063308) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018089) (lf 8560226107782356140102) (lf 17249018089) (lf 17249018089)) (lf 774704900767711256))) (node (node (node (lf 1155211) (lf 116558702215196) (lf 1155211) (lf 1155211)) (node (lf 11584825526706189451290) (lf 8265096210403906191418) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832804045) (lf 891813891221798932) (lf 14832804045) (lf 14832804045)) (lf 3391821)) (node (node (lf 1252030384833749010) (lf 981870488190664732) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 125907571875973) (lf 1117009263874195540) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 6494019610548032061466) (lf 1892455) (lf 1892455)) (lf 112159514787864)) (node (node (lf 6509830169) (lf 136353669906516) (lf 6509830169) (lf 6509830169)) (node (lf 8043708269824413548682) (lf 7674539163777948139528) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856946281) (lf 8560081977201117233194) (lf 62129856946281) (lf 62129856946281)) (lf 100064886964278)) (node (node (lf 130304007577765) (lf 9150593961442522431532) (lf 130304007577765) (lf 130304007577765)) (node (lf 981901281160872082) (lf 6272586616372495335436) (lf 981901281160872082) (lf 981901281160872082)) (lf 17249018081) (lf 15301640216))) (node (node (node (lf 1695883) (lf 9150359765465805717532) (lf 1695883) (lf 1695883)) (node (lf 12819325103) (lf 9150593969139103825978) (lf 12819325103) (lf 12819325103)) (node (lf 122610177917086) (lf 6272586621870053474326) (lf 122610177917086) (lf 122610177917086)) (lf 3375457)) (node (node (lf 102815008792731) (lf 125355869110316) (lf 102815008792731) (lf 102815008792731)) (node (lf 113812943986883) (lf 1035951066443415638) (lf 113812943986883) (lf 113812943986883)) (node (lf 1908841) (lf 828753601639006240) (lf 1908841) (lf 1908841)) (lf 900805696441352220)) (node (node (lf 15235080355) (lf 126459138850916) (lf 15235080355) (lf 15235080355)) (node (lf 114912724033677) (lf 8560036922513145774088) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 7674728336952530599984) (lf 679987) (lf 679987)) (lf 112159246434380)) (node (node (lf 16040452263) (lf 9150485880549023481910) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 8560054939110678544396) (lf 52232641372183) (lf 52232641372183)) (lf 3162391) (lf 918836583665713176))))) (node (node (node (node (node (lf 1138821) (lf 1026922976333217816) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 8486421108292781178934) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 882806691430170636) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3490073)) (node (node (lf 1695903) (lf 8264961085922410414108) (lf 1695903) (lf 1695903)) (node (lf 12819308721) (lf 8043699260418551283784) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401323032608) (lf 6493974572352735019030) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3539297)) (node (node (lf 120407194820755) (lf 109963377180726) (lf 120407194820755) (lf 120407194820755)) (node (lf 1035937878814244998) (lf 8412724223781565628506) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755017) (lf 7453277327278972731424) (lf 66527500755017) (lf 66527500755017)) (lf 981870490002604060)) (node (node (lf 1315075282931302404) (lf 16643981424) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8707854109071898132676) (lf 7674638242969750470664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 936853188446388286) (lf 1859795) (lf 1859795)) (lf 112159246647372))) (node (node (node (lf 1409359877) (lf 1026932871938015256) (lf 1409359877) (lf 1409359877)) (node (lf 12349489300) (lf 981884781841825846) (lf 12349489300) (lf 12349489300)) (node (lf 12765570287955624935450) (lf 828744804740546580) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3260715)) (node (node (lf 1812127763) (lf 8265042150715703230492) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 1008916275210747976) (lf 5033730115) (lf 5033730115)) (node (lf 1876195) (lf 909828289865531414) (lf 1876195) (lf 1876195)) (lf 3375481)) (node (node (lf 85837127663781805736280076) (lf 125356808634426) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912455614661) (lf 7453115184498247565320) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960171) (lf 7674737335355692335136) (lf 16040960171) (lf 16040960171)) (lf 14228217940)) (node (node (lf 1035927981061849222) (lf 837764096207568940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 7674737322161552801800) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 1071971072872398928) (lf 7986667575) (lf 7986667575)) (lf 1026940571136852058))) (node (node (node (lf 1237127) (lf 1117012562409111576) (lf 1237127) (lf 1237127)) (node (lf 9076626847213796245654) (lf 9150485882748046737466) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 7453205263087864905748) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 10537312403) (lf 8486457122796149047324) (lf 10537312403) (lf 10537312403)) (node (lf 97926681079912863791333380) (lf 9150566957436944203852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497681061) (lf 6272613645666841002010) (lf 130307497681061) (lf 130307497681061)) (lf 3383707)) (node (node (lf 10805829783) (lf 123158993305676) (lf 10805829783) (lf 10805829783)) (node (lf 50032947060803) (lf 6051207670890045292552) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941733) (lf 891813892429758502) (lf 1941733) (lf 1941733)) (lf 954857688331354156)) (node (node (lf 26941055131661) (lf 9150539918246993887276) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329734856) (lf 7453151215494289850380) (lf 123159329734856) (lf 123159329734856)) (lf 892989) (lf 85769423388696))) (node (node (node (lf 42334217805837) (lf 126454307012636) (lf 42334217805837) (lf 42334217805837)) (node (lf 104466155454618) (lf 981886979388653626) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034775) (lf 7453340371076686266388) (lf 53332690034775) (lf 53332690034775)) (lf 3473749)) (node (node (lf 100066162565254) (lf 9150593952646429409308) (lf 100066162565254) (lf 100066162565254)) (node (lf 7822338331541218279556) (lf 8412724220483030745172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777095) (lf 7453277323980437848090) (lf 131407277777095) (lf 131407277777095)) (lf 119856096296984)) (node (node (lf 123156108132508) (lf 917590) (lf 123156108132508) (lf 123156108132508)) (node (lf 44535388872717) (lf 828750301493461000) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695761) (lf 7453367404769078444074) (lf 62129722695761) (lf 62129722695761)) (lf 1035927978913873974)) (node (node (lf 1062946280693907596) (lf 7379535399074901999670) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308434414017740820) (lf 6272613637970259607564) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293443) (lf 94563771711512)))) (node (node (node (node (lf 1138823) (lf 918844280247222296) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 8265096208204882935862) (lf 1466531) (lf 1466531)) (node (lf 16711950537) (lf 1044936278015803404) (lf 16711950537) (lf 16711950537)) (lf 3277083)) (node (node (lf 270349) (lf 9150404801462079504412) (lf 270349) (lf 270349)) (node (lf 17248542881) (lf 918844282663174216) (lf 17248542881) (lf 17248542881)) (node (lf 15101321377) (lf 7674566193072293806102) (lf 15101321377) (lf 15101321377)) (lf 3506533)) (node (node (lf 8043492070650799079562) (lf 119858981978166) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535120453701) (lf 1026940569324912730) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 936849888300892192) (lf 66528037642313) (lf 66528037642313)) (lf 85771236016156)) (node (node (lf 11611185285) (lf 819749695953223724) (lf 11611185285) (lf 11611185285)) (node (lf 8707854107422429315212) (lf 891813890416492552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991349) (lf 891820490707484740) (lf 991349) (lf 991349)) (lf 981901276328181844))) (node (node (node (lf 4630814725) (lf 116555749425176) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 1008906379606097974) (lf 1499191) (lf 1499191)) (node (lf 999920078253867210) (lf 8191029990041315360788) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424567)) (node (node (lf 14161191059) (lf 7822338307344378200092) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 8265096220299510841420) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1071957876451164182) (lf 15504007363) (lf 15504007363)) (lf 3473785)) (node (node (lf 121506840682651) (lf 112163608428616) (lf 121506840682651) (lf 121506840682651)) (node (lf 15638012103) (lf 5903624711100845686792) (lf 15638012103) (lf 15638012103)) (node (lf 130857723248842) (lf 8191291205416773091360) (lf 130857723248842) (lf 130857723248842)) (lf 14630871130)) (node (node (lf 32438613270563) (lf 8265042159511796252716) (lf 32438613270563) (lf 32438613270563)) (node (lf 7583965261) (lf 8191264170624869285896) (lf 7583965261) (lf 7583965261)) (node (lf 136356019617974) (lf 7674737355146901635140) (lf 136356019617974) (lf 136356019617974)) (lf 1035951068658057312))) (node (node (node (lf 4899151881) (lf 125351842578456) (lf 4899151881) (lf 4899151881)) (node (lf 16711622839) (lf 8265060181606887161914) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 828753600833699860) (lf 15101305051) (lf 15101305051)) (lf 3260743)) (node (node (lf 117108525670533) (lf 1008892084881113116) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289283) (lf 9150593979034708475980) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474179749) (lf 8191075029336124031002) (lf 128108474179749) (lf 128108474179749)) (lf 85771235328024)) (node (node (lf 12819095707) (lf 136353133035596) (lf 12819095707) (lf 12819095707)) (node (lf 13893214411) (lf 7305586267904576503816) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 1044936279760633894) (lf 15906676909) (lf 15906676909)) (lf 1026915282369413164)) (node (node (lf 26941055082509) (lf 94565516886060) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 7231799293808627335180) (lf 6107619411) (lf 6107619411)) (lf 2105565) (lf 12482723864))) (node (node (node (lf 112711552966797) (lf 7379472334386467536924) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124061) (lf 1116994970223034426) (lf 4094124061) (lf 4094124061)) (node (lf 123710025195727) (lf 8560172037099036901396) (lf 123710025195727) (lf 123710025195727)) (lf 3424599)) (node (node (lf 18143619768329) (lf 102266124582956) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412670172896167501956) (lf 9150611997831264501844) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805189808295) (lf 1044936278955327514) (lf 135805189808295) (lf 135805189808295)) (lf 9060614168)) (node (node (lf 2886000675) (lf 126458467762266) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 7674566185375712411656) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312604388730732592) (lf 891813893100847152) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 918844284475113544)) (node (node (lf 11879702695) (lf 8412553067204515938358) (lf 11879702695) (lf 11879702695)) (node (lf 14295916693) (lf 8191075021639542636556) (lf 14295916693) (lf 14295916693)) (lf 3482023) (lf 1035922479140667416)))) (node (node (node (node (lf 1204363) (lf 1008916274136809496) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 9150539923744552026166) (lf 12282388627) (lf 12282388627)) (node (lf 16644833480) (lf 7453367388276404027404) (lf 16644833480) (lf 16644833480)) (lf 3522845)) (node (node (lf 401417) (lf 837755298369716252) (lf 401417) (lf 401417)) (node (lf 17248428193) (lf 981894675970048072) (lf 17248428193) (lf 17248428193)) (node (lf 17248821457) (lf 7453232285785140805654) (lf 17248821457) (lf 17248821457)) (lf 3441009)) (node (node (lf 1286173) (lf 12214730806) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 1117018059967430756) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 7453340377673756033056) (lf 136904835899593) (lf 136904835899593)) (lf 12214919222)) (node (node (lf 161631833481250) (lf 819749697698054188) (lf 161631833481250) (lf 161631833481250)) (node (lf 14966989007) (lf 1044936277747367944) (lf 14966989007) (lf 14966989007)) (node (lf 991351) (lf 909835988728627270) (lf 991351) (lf 991351)) (lf 1117009265149542484))) (node (node (node (lf 13221568645) (lf 125351037157400) (lf 13221568645) (lf 13221568645)) (node (lf 101717107957911) (lf 9150611981338590085174) (lf 101717107957911) (lf 101717107957911)) (node (lf 999919527894007962) (lf 828747003763834900) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506491)) (node (node (lf 12013756563) (lf 8412634117704157593628) (lf 12013756563) (lf 12013756563)) (node (lf 15235342531) (lf 9150539935839179931724) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 8560172038198548529174) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 121506840682637) (lf 123158724870216) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638012101) (lf 7231790284410349322248) (lf 15638012101) (lf 15638012101)) (node (lf 130857051963562) (lf 8560054952304818077732) (lf 130857051963562) (lf 130857051963562)) (lf 15301959780)) (node (node (lf 11745468587) (lf 8043699245025388494892) (lf 11745468587) (lf 11745468587)) (node (lf 114912858317001) (lf 8560289124092278980616) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161204) (lf 8560226106682844512324) (lf 206716307161204) (lf 206716307161204)) (lf 1117019160754192486))) (node (node (node (lf 109960357789828) (lf 102265050841116) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638576050203) (lf 9150503897146556252218) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 7453277320681902964756) (lf 15101305045) (lf 15101305045)) (lf 3195211)) (node (node (lf 1237015) (lf 8265123215508996046876) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 1117004865827897420) (lf 112713432342661) (lf 112713432342661)) (node (lf 1044961022799544484) (lf 6272640667264605274138) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 100064886702104)) (node (node (lf 14966841503) (lf 125358553464916) (lf 14966841503) (lf 14966841503)) (node (lf 13893198019) (lf 8559964864919107715080) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 8560289140584953397286) (lf 16040911055) (lf 16040911055)) (lf 918834388870463542)) (node (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 8559964867118130970636) (lf 14295916691) (lf 14295916691)) (lf 210014640652382) (lf 704536))) (node (node (node (lf 7527046286980775231620) (lf 8043555121041219354652) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228341815) (lf 8412724206189379584058) (lf 4228341815) (lf 4228341815)) (node (lf 123160269373598) (lf 8191291198819703324692) (lf 123160269373598) (lf 123160269373598)) (lf 3440987)) (node (node (lf 50031738724379) (lf 11543429164) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468220762355195970) (lf 119854284357718) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9076843046387410583718) (lf 7674755346455666966554) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 10470121500)) (node (node (lf 15235063971) (lf 126458870415456) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 828753600028393480) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 1044936280431722544) (lf 974931) (lf 974931)) (lf 1035937874518523976)) (node (node (lf 12819226795) (lf 8265042165009354391606) (lf 12819226795) (lf 12819226795)) (node (lf 14295802005) (lf 828753600296828940) (lf 14295802005) (lf 14295802005)) (lf 3227913) (lf 100063074762776)))) (node (node (node (node (lf 1597587) (lf 1117002666804314136) (lf 1597587) (lf 1597587)) (node (lf 12416606357) (lf 1116992771199778870) (lf 12416606357) (lf 12416606357)) (node (lf 52232909840411) (lf 8560289126291302236172) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 663601) (lf 837755300114546716) (lf 663601) (lf 663601)) (node (lf 140750240481440) (lf 8265123239698251857992) (lf 140750240481440) (lf 140750240481440)) (node (lf 1859683) (lf 7674638250666331865110) (lf 1859683) (lf 1859683)) (lf 3359091)) (node (node (lf 15944730714125) (lf 116560715481146) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259970569) (lf 5534653800828964536328) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093896) (lf 7674728328156437577760) (lf 136355080093896) (lf 136355080093896)) (lf 13422878792)) (node (node (lf 127005338427555) (lf 837764094462738476) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040714443) (lf 7453367386077380771848) (lf 16040714443) (lf 16040714443)) (node (lf 974951) (lf 1071965575314260038) (lf 974951) (lf 974951)) (lf 126452897726550))) (node (node (node (lf 11074183301) (lf 1008926169741606936) (lf 11074183301) (lf 11074183301)) (node (lf 105015642841255) (lf 900822185827434554) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869901) (lf 828750302298767380) (lf 6241869901) (lf 6241869901)) (lf 3244351)) (node (node (lf 46731190509587) (lf 954848888681562140) (lf 46731190509587) (lf 46731190509587)) (node (lf 46734412161093) (lf 8265123241897275113548) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678058756990325784612) (lf 8191291199919214952470) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3441021)) (node (node (lf 990879889489084556) (lf 136352864600136) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128107132035209) (lf 8191020976244990836744) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194605) (lf 828759099599880230) (lf 7584194605) (lf 7584194605)) (lf 16644104312)) (node (node (lf 12550758563) (lf 9150503889449974857772) (lf 12550758563) (lf 12550758563)) (node (lf 1008921229322191048) (lf 6493920523659648335884) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018041) (lf 8560289158177139441734) (lf 17249018041) (lf 17249018041)) (lf 837755296490422296))) (node (node (node (lf 1269899) (lf 10469687324) (lf 1269899) (lf 1269899)) (node (lf 11584834533905444192282) (lf 8412670162993851039802) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832803997) (lf 909828289731313684) (lf 14832803997) (lf 14832803997)) (lf 3457357)) (node (node (lf 1252047977019793426) (lf 9150566931048665137180) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 125908377247941) (lf 8412697198885266473044) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 828755800259641370) (lf 61029942616135) (lf 61029942616135)) (lf 116557292929048)) (node (node (lf 10805829789) (lf 14630469718) (lf 10805829789) (lf 10805829789)) (node (lf 1679437) (lf 8559982879317617229832) (lf 1679437) (lf 1679437)) (node (lf 62129856946257) (lf 909828291207708714) (lf 62129856946257) (lf 62129856946257)) (lf 981884783653765174)) (node (node (lf 130304007577741) (lf 1026915280557473836) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 6493947545257412608012) (lf 1744981) (lf 1744981)) (lf 2105593) (lf 15435874328))) (node (node (node (lf 1302663) (lf 7379517370382741323804) (lf 1302663) (lf 1302663)) (node (lf 12819325087) (lf 1026922977138868282) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 828747003898052630) (lf 1843297) (lf 1843297)) (lf 3408225)) (node (node (lf 120407194837147) (lf 126455380754476) (lf 120407194837147) (lf 120407194837147)) (node (lf 127007083520195) (lf 1117015860944044118) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243941) (lf 7453232291282698944544) (lf 62129454243941) (lf 62129454243941)) (lf 900805696709787676)) (node (node (lf 12013887651) (lf 15301738596) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301325) (lf 7453250292487068925960) (lf 121510062301325) (lf 121510062301325)) (node (lf 13651122103079349665842) (lf 8560289146082511536176) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 112159514869836)) (node (node (lf 16040583343) (lf 7822338321638029361206) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 7010555458514021908492) (lf 65426780905495) (lf 65426780905495)) (lf 3211543) (lf 954865381221548056))))) (node (node (node (node (node (lf 1204357) (lf 1035930175722176536) (lf 1204357) (lf 1204357)) (node (lf 3959873587) (lf 918834387058524214) (lf 3959873587) (lf 3959873587)) (node (lf 15101239497) (lf 909828289194442764) (lf 15101239497) (lf 15101239497)) (lf 3522841)) (node (node (lf 1695919) (lf 8412535038512355262492) (lf 1695919) (lf 1695919)) (node (lf 12819308705) (lf 8265060189303468556360) (lf 12819308705) (lf 12819308705)) (node (lf 15101321437) (lf 828750302432985110) (lf 15101321437) (lf 15101321437)) (lf 3375461)) (node (node (lf 120409073901723) (lf 112162400469046) (lf 120409073901723) (lf 120409073901723)) (node (lf 1035941177416278150) (lf 8486511200076538052698) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66528037642341) (lf 882806692772347936) (lf 66528037642341) (lf 66528037642341)) (lf 1008892087766876188)) (node (node (lf 11611185315) (lf 7379517379178834346028) (lf 11611185315) (lf 11611185315)) (node (lf 8117504253868195217548) (lf 8560081958509419560968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 999903583229689918) (lf 1859763) (lf 1859763)) (lf 1117004867103031372))) (node (node (node (lf 1409392645) (lf 1035940071326973976) (lf 1409392645) (lf 1409392645)) (node (lf 101167016476820) (lf 9150566945342316298294) (lf 101167016476820) (lf 101167016476820)) (node (lf 12765561280206010400794) (lf 7305586274501646270484) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3309867)) (node (node (lf 10134659219) (lf 8412616103305648078876) (lf 10134659219) (lf 10134659219)) (node (lf 5033746499) (lf 1026930673720262728) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 936849887629803542) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 85837127663780156267462668) (lf 126456320278586) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490512069) (lf 7674476113383164837896) (lf 13490512069) (lf 13490512069)) (node (lf 15906463915) (lf 8191246169420499304480) (lf 15906463915) (lf 15906463915)) (lf 1106006)) (node (node (lf 1035927981531652230) (lf 9150422824656682041388) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62127843418185) (lf 8191246156226359771144) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130791) (lf 1044957171689521246) (lf 16712130791) (lf 16712130791)) (lf 119856096477274))) (node (node (node (lf 1368199) (lf 1026943867054456856) (lf 1368199) (lf 1368199)) (node (lf 9076653869361651826838) (lf 7822338323837052616762) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 7674566191972782178324) (lf 6241820749) (lf 6241820749)) (lf 3178821)) (node (node (lf 117108525670547) (lf 954848890426392604) (lf 117108525670547) (lf 117108525670547)) (node (lf 112713432342723) (lf 8412724216084984234060) (lf 112713432342723) (lf 112713432342723)) (node (lf 125909316706469) (lf 828750302701420570) (lf 125909316706469) (lf 125909316706469)) (lf 3408255)) (node (node (lf 12819112095) (lf 125358016593996) (lf 12819112095) (lf 12819112095)) (node (lf 1486237360156401730) (lf 6493929528659879837704) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1941709) (lf 909828290939273254) (lf 1941709) (lf 1941709)) (lf 94567328825388)) (node (node (lf 24741897609229) (lf 981879282807259180) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 7674512144379207122956) (lf 1728595) (lf 1728595)) (lf 761917) (lf 1116978477548142616))) (node (node (node (lf 95118293049477) (lf 10469900316) (lf 95118293049477) (lf 95118293049477)) (node (lf 104466155389082) (lf 1008908577555529786) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510338139) (lf 7305793440084505690132) (lf 6510338139) (lf 6510338139)) (lf 3490133)) (node (node (lf 819742003734659206) (lf 1026906484464451612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8412634141899923931268) (lf 1008922872280514644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 909828290133966874) (lf 131407143526599) (lf 131407143526599)) (lf 123154362794008)) (node (node (lf 1335331) (lf 16643981398) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114947140) (lf 7231844327605877866504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454063665) (lf 7453376411968333201450) (lf 62129454063665) (lf 62129454063665)) (lf 1035927979182309430)) (node (node (lf 1062944631225090188) (lf 7527109351664846848054) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726246480931749908) (lf 7010483400919983849484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3318163) (lf 981879282806915096)))) (node (node (node (node (lf 1204359) (lf 954873077803057176) (lf 1204359) (lf 1204359)) (node (lf 1466515) (lf 8412670160794827784246) (lf 1466515) (lf 1466515)) (node (lf 15034122440) (lf 1071957875780075532) (lf 15034122440) (lf 15034122440)) (lf 3293467)) (node (node (lf 401421) (lf 7379535384781250838556) (lf 401421) (lf 401421)) (node (lf 12416589985) (lf 8412670170690432434248) (lf 12416589985) (lf 12416589985)) (node (lf 123710025113761) (lf 8191075027137100775446) (lf 123710025113761) (lf 123710025113761)) (lf 3285391)) (node (node (lf 8043618172539944263818) (lf 123157516910646) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 57729259987013) (lf 9150612001129799385178) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835916005) (lf 999900283084193824) (lf 136904835916005) (lf 136904835916005)) (lf 1116978478823964700)) (node (node (lf 15369347237) (lf 8043600165833586163756) (lf 15369347237) (lf 15369347237)) (node (lf 8707854109071898083468) (lf 909828288926007304) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958565) (lf 909834889216999492) (lf 958565) (lf 958565)) (lf 1008922874092453972))) (node (node (node (lf 9463472261) (lf 1117009263874179096) (lf 9463472261) (lf 9463472261)) (node (lf 34638307581975) (lf 9150593966940080570422) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 8559964871516177481748) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522871)) (node (node (lf 10403111059) (lf 918820091662532636) (lf 10403111059) (lf 10403111059)) (node (lf 15235326147) (lf 8412670172889455689804) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 7305793441184017317910) (lf 15504007331) (lf 15504007331)) (lf 3506553)) (node (node (lf 86322065875085) (lf 116561655005256) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512009) (lf 6124985639985762959368) (lf 13490512009) (lf 13490512009)) (node (lf 130857723248810) (lf 828753601907441700) (lf 130857723248810) (lf 130857723248810)) (lf 15033491552)) (node (node (lf 163830185680930) (lf 8412616112101741101100) (lf 163830185680930) (lf 163830185680930)) (node (lf 62128917192777) (lf 8781559980984648679432) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 8191246189211708604484) (lf 2039929) (lf 2039929)) (lf 1117015862219309152))) (node (node (node (lf 1188989885655097348) (lf 1117018059967332376) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 2039993) (lf 8412634134196832010298) (lf 2039993) (lf 2039993)) (node (lf 14832853205) (lf 7453232284685629177876) (lf 14832853205) (lf 14832853205)) (lf 3293511)) (node (node (lf 14295474325) (lf 1026906483659030556) (lf 14295474325) (lf 14295474325)) (node (lf 125908377182403) (lf 1026932872743518284) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 6272631660065350516762) (lf 130307497435301) (lf 130307497435301)) (lf 1105944)) (node (node (lf 14966579355) (lf 14227783764) (lf 14966579355) (lf 14966579355)) (node (lf 120410282221763) (lf 7453160220494521352200) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 1071957877524906022) (lf 15906480301) (lf 15906480301)) (lf 94567329038380)) (node (node (lf 33538393350157) (lf 1116987273641639980) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839151171) (lf 7453160222693544607756) (lf 5839151171) (lf 5839151171)) (lf 1941725) (lf 13422362648))) (node (node (node (lf 774704907278172292) (lf 7527046286976412385308) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094009373) (lf 8265123232001670463546) (lf 4094009373) (lf 4094009373)) (node (lf 123710025195679) (lf 7674737328758622568468) (lf 123710025195679) (lf 123710025195679)) (lf 3490135)) (node (node (lf 18143619751945) (lf 109962706092076) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 1035944470044786772) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 8191210137324945391642) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9329049624)) (node (node (lf 11208532131) (lf 14630649946) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323595) (lf 8191075019440519381000) (lf 130306155323595) (lf 130306155323595)) (node (lf 974965) (lf 909828291610361904) (lf 974965) (lf 974965)) (lf 954873081225707592)) (node (node (lf 12819243183) (lf 9150422830154240180278) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 7010501415318493364236) (lf 117112149942421) (lf 117112149942421)) (lf 3514795) (lf 94565516541976)))) (node (node (node (node (lf 1335435) (lf 1026930672914726936) (lf 1335435) (lf 1335435)) (node (lf 12550824099) (lf 1026920777310191670) (lf 12550824099) (lf 12550824099)) (node (lf 136354475966664) (lf 7674728317161321299980) (lf 136354475966664) (lf 136354475966664)) (lf 3227941)) (node (node (lf 663561) (lf 8043618171436002656284) (lf 663561) (lf 663561)) (node (lf 104465954111648) (lf 1008916274136924232) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101206689) (lf 8191102048734865047574) (lf 15101206689) (lf 15101206689)) (lf 3457393)) (node (node (lf 18143888236565) (lf 136351656640566) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729259986953) (lf 765696606900404250) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 8560145022098342395936) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 12214951990)) (node (node (lf 161635054706722) (lf 9150404810258172526636) (lf 161635054706722) (lf 161635054706722)) (node (lf 16040730831) (lf 1071957875511640072) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 936857586492899398) (lf 8121147495) (lf 8121147495)) (lf 119855827861590))) (node (node (node (lf 10000375941) (lf 126450683002904) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091735) (lf 1035927977370370102) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 7010456383720266088468) (lf 1810525) (lf 1810525)) (lf 3522875)) (node (node (lf 14161240211) (lf 8486421093999130017820) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 1026932871938097228) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 8191246163922941165590) (lf 57731139018789) (lf 57731139018789)) (lf 3375485)) (node (node (lf 121506572181645) (lf 125357748158536) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490495625) (lf 7305577260705321746440) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 7010555471708161441828) (lf 1941613) (lf 1941613)) (lf 15436177510)) (node (node (lf 11611234467) (lf 8265060173910305767468) (lf 11611234467) (lf 11611234467)) (node (lf 123709085573325) (lf 5534689831825006821388) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130793) (lf 8560289157077627813956) (lf 16712130793) (lf 16712130793)) (lf 136348770959472))) (node (node (node (lf 13422895238) (lf 109961632350236) (lf 13422895238) (lf 13422895238)) (node (lf 11584834534455804051498) (lf 954865381355978810) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305037) (lf 7674638249566820237332) (lf 15101305037) (lf 15101305037)) (lf 3342667)) (node (node (lf 47830433718291) (lf 8412697168098940895260) (lf 47830433718291) (lf 47830433718291)) (node (lf 125908377215173) (lf 1026937269984608340) (lf 125908377215173) (lf 125908377215173)) (node (lf 1062975421309026468) (lf 828753601236353050) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 109960223064088)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 828747002958528520) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 8781650069469870669862) (lf 16040911023) (lf 16040911023)) (lf 954863185889493046)) (node (node (lf 95119232770189) (lf 8486511174787770613804) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 6051225687487578062860) (lf 14698569923) (lf 14698569923)) (lf 210014640652350) (lf 14630469656))) (node (node (node (lf 1302667) (lf 8412490002516081475612) (lf 1302667) (lf 1302667)) (node (lf 174826577150006) (lf 8486511182484352008250) (lf 174826577150006) (lf 174826577150006)) (node (lf 1008928926708908190) (lf 8560226080294565445652) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490139)) (node (node (lf 1270046982634954770) (lf 119858310889516) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1468229558448218178) (lf 1117012562409111638) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9076870068535266164902) (lf 8560199061995336056858) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 774704907143184412)) (node (node (lf 11476983971) (lf 15033303136) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301381) (lf 7453232278088559411208) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 1071957878195994672) (lf 811091) (lf 811091)) (lf 109960491827272)) (node (node (lf 16040452267) (lf 8412616117599299239990) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 7453232280287582666764) (lf 121510330671253) (lf 121510330671253)) (lf 3178773) (lf 1116992771199516696)))) (node (node (node (node (lf 1597603) (lf 112155958018072) (lf 1597603) (lf 1597603)) (node (lf 12013838485) (lf 8265123229802647207990) (lf 12013838485) (lf 12013838485)) (node (lf 50033349713947) (lf 5682272796012252938260) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)) (node (node (lf 1204243) (lf 9150422815860589019164) (lf 1204243) (lf 1204243)) (node (lf 140749837828256) (lf 8486484168583169130568) (lf 140749837828256) (lf 140749837828256)) (node (lf 6913040483) (lf 855785094336987158) (lf 6913040483) (lf 6913040483)) (lf 3391859)) (node (node (lf 18143888187405) (lf 12482953274) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874249) (lf 6493884492663606050824) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080077512) (lf 8191237162221244547104) (lf 136355080077512) (lf 136355080077512)) (lf 13691314252)) (node (node (lf 127005875298467) (lf 8043618180232095678508) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972615) (lf 7674728314962298044424) (lf 14966972615) (lf 14966972615)) (node (lf 974935) (lf 936859785516154954) (lf 974935) (lf 974935)) (lf 9060614230))) (node (node (node (lf 13221666949) (lf 1026940568519524376) (lf 13221666949) (lf 13221666949)) (node (lf 7010591510958326464662) (lf 8265042167208377647162) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 7010483405318030360596) (lf 6241869853) (lf 6241869853)) (lf 3277119)) (node (node (lf 46731190542357) (lf 8043735265026314502172) (lf 46731190542357) (lf 46731190542357)) (node (lf 55530505183301) (lf 8412697194487219961932) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 8560226081394077073430) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506557)) (node (node (lf 990878240020267148) (lf 116561923440716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638012041) (lf 8559955857719852957704) (lf 15638012041) (lf 15638012041)) (node (lf 7315693645) (lf 7453277330577507614758) (lf 7315693645) (lf 7315693645)) (lf 16644137080)) (node (node (lf 6862972516324592599178) (lf 8043735273822407524396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912791199944) (lf 828743704692031500) (lf 114912791199944) (lf 114912791199944)) (node (lf 16712016057) (lf 8781650087062056714310) (lf 16712016057) (lf 16712016057)) (lf 918820090991050776))) (node (node (node (lf 1400971) (lf 119857237147676) (lf 1400971) (lf 1400971)) (node (lf 105015911211163) (lf 8486457139288823463994) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 936849887495585812) (lf 14832738461) (lf 14832738461)) (lf 3375445)) (node (node (lf 819742003734659206) (lf 8412724189696705167388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 117111747289221) (lf 8486484175180238897236) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 7010528444612839030810) (lf 61029942616103) (lf 61029942616103)) (lf 116557561364504)) (node (node (lf 123705863954589) (lf 15033172054) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921925) (lf 6051252706886319079432) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 936849888971980842) (lf 62129856913489) (lf 62129856913489)) (lf 1008906381149601846)) (node (node (lf 130303739076749) (lf 9150611975841031946284) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 828747003226963980) (lf 46734814781461) (lf 46734814781461)) (lf 2105569) (lf 917528))) (node (node (node (lf 1433735) (lf 7527091322972686172188) (lf 1433735) (lf 1433735)) (node (lf 12819292335) (lf 9150611983537613340730) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 7231817313704694988822) (lf 53332689952801) (lf 53332689952801)) (lf 3440993)) (node (node (lf 102814874558611) (lf 11543642156) (lf 102814874558611) (lf 102814874558611)) (node (lf 127007486173379) (lf 125351842578518) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 8560036935707285307424) (lf 66527500755045) (lf 66527500755045)) (lf 918820095219302428)) (node (node (lf 15235113123) (lf 136354743648356) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323533) (lf 7674611221371986198536) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 882809992917844030) (lf 2023651) (lf 2023651)) (lf 981896878281670732)) (node (node (lf 1450033) (lf 8043699250522946633782) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672326) (lf 7453277316283856453644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227927) (lf 102260353220632))))))
set_option maxRecDepth 524288 in
private def p25816 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x124182430780920c1a30ec2b11bfd00d601a8df48363011c6e4409f8362027c6bc8ed31d6d038e2a585d0813f06c464d809f1d863b4c768863b1d8201140b68ecf01c5183e59c811d1649037e0a280450c39027e0d88ed519ca34fc6ac825502da06cc31386790c1e027c68280df1db6315206fc0a3022e03da04fc045028a037c003809f1d093b5664d8ed51d813b7625880209db7029c76bc04501c53b5664d81b11daa18ec76b8ed9812a2d6276bc0451db63b5c76c4edb82da028c3068117012a2daa76cc09516713b5e05380e29d0b016c30681151d093b560d88ed3828a039602280e49d97016c742c07100de1ad40b24de18bbe378264dc1b1008a326c6728d3f1ab209540b681b30c4e19e4307805117fe3b2c7698d05023218340518e8518a93b4e022814501bd3b2e04f80a701ee047462a4c9b993606c2742ce8501bd326e64d80511d953b4604c8cca9d9f027c053860d1d9b3b3408c811717893b365f5811d18893b2e04c808f17d53b260e281c317e1183612a860d01ed3a9e04c8cfc80a300bc0228050993701140a28ea68d6b177c6f141b18d6a06c464d8d789d6f026468a4c9b9d56023c60941b18362339469f8d591c9e326a0d8ceab03623adc75fc08f17f13ade75b808f179d3ade117816d1c9e39765f181c51cb9393e117863c8363010c69d8cd9192a2fdc12a80a5038a06c431386790c1e03dc08e8e4f189d3a561178e948d6b3afc35a8eb71d922d6404a8ce49d9318f47608d589d8f124c762c4990ba11ad669f863b812a2dda310c1c50362188435a863b0d1d3b0e5c1808b17fd0c2602483088c3706cc31186a30c36391a760c09516f93afe6bc8ebd812a2e62306c60d03653aee246814908f13ae670684789d2315240f2460d9d22183275bc22f193602545a7463d8d1e391c30d86a30c791ace6a38657845e3292321c469138d187e32186568c131acc30445e58002179430f4eb5814203a406d4ea980ba053c7544eb383da080a758c16f03250156021803300a9014e01780529d5f125c0b24ead806637da755c02f1bed3aa61ca80889d4f037c003805080b300d402c46558d6a1952752c05f03d60222751c08704053a8624b83c29d3f020c101469f8d761a7c2be468f84aa09da31fc68f0c7d3a760f78e768c1717fc3054e9b814e089274cc04502a6038274bc0a71c91194632186508c8309dc07b86410cf2183a74ac0a501b53a4e21c83cd08ca108a720c0471c813a062c68e808c671aec3194e918d1e1892747c0431c9d3a3612482429cc3016c0ec8e609d17060c11445e58cf21792744c1ed034116ce2d98e878b921a9c35d86b89d0b01f472745b58b1a16d22f7c5ef0ccd39060f68e409d07384c2414e818b2a16ca339c6bb0ce539fe2ff86228d531aac3544e7d8cde1a0c36545b58b6a0f2c21d86a707c6198635d86609cbb39747234e7b82c60a7273cc59f08d2176273bc14d050539d627f8de69ce7391414f4e71840e09d412c4e6f872e0222724c04502a23922736c51f09e139ae351861a8beb1a8c2fa46318d8a18c2734c085050537a62be85c91bd21a72733c6c30bb139962c68e3b0d8717246f486c29cc7375c3434e4d8afa39343434e61807201ba72fc16d1ca239760d78e5b8c32396635a86209caf058c14f4e5580b600bc0374e53873611ea728c16d032d0be615383fb05f1393e01880508bff1a8c2ff4e4580b604c472245fb8d6617ea324c6b30c91043e02e810e8c3b029c06f46018c021a3c30e45f98d6a17e2726c6c50d39179e2f3861e9c9700bc0284e49846e037a723c16d0329391601b806e9c87011c0fc8e4182de068234bc04703f205bc0d145ed8bda1a5a71fc2731bb716542eb8dd90b610cce01a833282270174089462f8b2a376a2f8c5f10c5d05ee0bc817b0b1517be2f786ae9c7b11140ac84829c6f163471e8e36824703d40914e3d84e6118c2f9c6a50be61b0c71dc5950bb138e610482249c6f16542da4e359c020082719c4830b220f2433f866307c538c60b88039032538be2d085d88c531b143144e2d810e11e2715c4810cc21aec33e4e298b1a16d2713c3c91c41389606c82308cc71aac33146058bde1812338c03d032518d633b86830c6918b636286708bd717ac31682309c47197c334c6c50cd138862d28e1f81b2100270ec1f5037d386e22d854b05ba0e1270cc54708a20d4c1c24e178b6238562408e138d521aac33f4e118b220f241f04e0f800e0074172417382e605c41344475856211d2706c08502c90c0602483009c171a3c3004e098416088a703c07b01020082702c5390b1e1304701c5c90d161aac35e4e0182e605d42c54dff80920e641804dfd8b7e105a029c0430676014a6fdc3a3011137e605683da9bef010c0284df580860cdc0294df3814e034a247c48f072a0f0a6f8c04300a937be0f8855888eb01841cc835a88e311d404284708667010c19980529bdb06440c580209bd7117c2e84de98d8a1ada6f3c58d0b6612ec6f2c6a70d131aec3444de38a9e378622b85d09bbf10e42114ddd877202226edc5b30bae37663528dd78d8a1b0a6eac58d0b3216d26e9c0b7021937462c2858109ea13bc0fd81a09b9f16346e6c59b0b69372e1e983d5004137260bb81f30351371e21c84651b8b0f3421043678a76110c1b345b18b1a16c26e1c2f30641) (q (ReplayFast.packedGroup 6 0x15a5becb6b1d56306211ac3291dae08d46ac4b7782a20382359c15508f113ae2598edc89cf139c275858a8caf106423d46198c32322c0778c288c3303ac0768c448c030a3c7228131006e07740ec80711ba6116c67a427785160a3c0b68d831d860a3c6c1816d04aa06cc312863f04ee08b432b8c5d028a039c05180071d0917fe22e85d08beb0a145cc42479d9e3afc1234303813e08ec0b683031d1e2d641458dff17310c0e04f828f171e027c1478ce7013e08ec1478eab0516329211dc30316ed08d611a823b056b0ad4159858a85e3391401b81dd05e10c0e747804f1d5a34c40b58cd9189e028c1818cfd01d2045c6a38c950c1a39246a84303813e3ab46988c4f19b205ac7558bf70c323872027c09f009e0c0c028cb7d012601446804303809e0c0c680808d1d562fe2181c04f013e01461478d5c809f027c0288093009e3a2466542f1826e33d2150c4970789037e11780a11c8e180406d404f80a2022c0498dfb013e013c5f582a105e205b412a81b30c4617fc7358e95179e037c1168e4685430a84178c28b18250a860b6828f1d85013e0288093013e0a840278051012637ec04f82f11d4e3452178c16d1c8a07040d786231cd6391c11680df051e1acc6c1404f80a2027c027809305430a2c1428d0a809f014404b80931bf605b46798d15188a34ac12a80a3004a06cc31185f51cd61784150804f1ca20c2c17884db0606348a679c051012e37ec04f8cd3051e3174051802519e6360a67ac2950ba133ce0b682550366188c2fa8e6b0bc2013c72882a106160bc426d8d9506070e4c1814cd3851e367a028cdfb00a22d647558be3012233d4756805719a60cac19e81c719e633dc2708e5e80a3027c73f80509da30ca418346b983ba1ae273fce7f050a0a2c75b4c199da2023404d8c189da32fac0488d2a9d6f301c0468d0a9cff3aac75f405180a239fc75b8e8f164a02345b54eb79d562e64753c25504ce1f3273fc051013e0a3c307ce8f171d0a4614885d080a337ec0b6809f00a2091c3078eab1cab3954051860d1826023468a4e55988a02345e2460f9bf6027c028860f1d6d32966c1816d1d85183e147809e848f2e641238b3880a301447668eab1d9d014608a860f051e32946038051171d32960b68ca502da2e645a782551d2a39fc0d94ca5980e39540e081af0c46360c7538ca49d9f2ce408b8b6a9d9708241114ec39d86301a764c5470a653b0e30c8c5c9d83151c6f54ebf850a2e3a724ce49000e37da75ec4a509a13a261478ce698cb07c4101460f80c605b408e8c651732183c6ffc25503663a243124c659bfe3a3c6324dff82da09540d986250c7e0a3c6ff8c5c9d6f360c0b6860d014631725d7cdc9175d3a9e2ff8e949d1318fc6ffc28f0d1e08b406f86b29bf737fc5bbcb771bf6024c67e4e5d88b6174272cc25501ed37ee6fd809e9c3b0a2c6a84dff813e3aac6fd8cfd011a2fda6fdc28f1a8d37d613e80889a0b05546824dd381a602ac1114dc98ab235be255853286fb0a8c17a409f813e0df46b74d7987461b12682c1fd1bf52ffe2528532970712ac27a437d811e027c1be8c068c37029c070409f813e2e0c30d8bff050e0234682461b8132027c30d82871a012e0e04f8eab06fa2e0c14380931a0935661c9830097e3086c2c545e39c16178a1beceab17e23b020efc1df0ba104de09b837d00e134fe318869c99cb007c1734c159c02064a5f8c0990c351b160fe85588d83082c134461b812a186a35fc2890ba11af611b86ab82a20392310c2a31a45186e31086ab013a023c5928c19066630540b68ead1d922fc40d7802d0c351aae355809f1d560a1c5c746bb85460bda35cc37f00e51aae7558b6a8d4714e432d46a18a8e1742058c0b104491a662a58dea8d171334174463d86f601ca310c6211d4d0abe15782ad0b1518866a38287013d186e31181958c2e061204fc09f0c4206546728d591af205b412a822d0c35186608e8246832b065430c8ebe832b18840b68619013e08b472e816d032a06cc0d78255038a304a30cc621013e08b430c8d7919ca18f46ac41958c4639ac0ca4619813e18641248d5c8d070c2c20a463b806e04c476546198c423aac04f8ebd045a05b472386191cb206cc12a8ed8848f028c306423f847e160c1234621813e08b466c8d511a7634fc12a863b0c422fda31dcd3f1d5618ea25ec58f097912fe2c784be86cf0ea41b343e58b220f921f4c59107d10f9e2c883e687c716441f143e18b220f82260c58f098112e62c784b88977163c25d466d8d5619b2340c6ab0d15196e35d86a08c8b1aec32d46118d7618422f0c6a30bc1185e35186168c6f191431b46158c8a1852303c6450c0d19e634186808cef1a0c33b466f8d0619ba333c6830ccd184e34186128cbb1a6432e46538d32194a2f4c6c50bd109c633c82708b931b042e446b78d7e1722350c6b90b911a7635b85c88c731af42e4457d8d4215f22f4c69d0af909c631c8270800317a400045e38bc600022f0c5e10001326e0238e8898ab017c70e435b80c20d6a03ac05b00e901ce02d80728343011c0d041a9808e06a20d2c0470349068e02381a2834f011c0d341bf80be06fa181c0490605039e02280e680af010c02b407180b601c2037c05b00dd038602280e08c4f01746e9410d80ba0432085c05d0215044602e8110860b) (ReplayFast.packedGroup 6 0x47c5e04bbb8e4a173403c807717ae2eea5eec5f50c712f5e2e781c100b60a1c5eb825517fa30cc5f74bd78b9e07045ee8bd71867088461f47259d9e093c39f81c118660a3c14387250e522f746628bd68e5301e400b81a100be017463d8cd519be08bc38b47258e62018402e86f50e2e1b4407a872d086610c45ec8729078e118c63c872497fb071c0e18bfc98673b3c127873f0e6230e461981c100f233141018ccf00c2017c03d80791de6336c67cc5471991336e37f80f50efd333e03d807700c2017423c8430998b0184002805f002e3312619c1c100c2001402f8017186633e45ee8bd7198b01440c94c3380f2070402d805f00ba2f6c63d8c33199e07341018cda9867017c02e8cc50442046461980e90d992f7602d805d038e070c5ee4bef97de071469b4c398bbe07045f2c07900ee080c5ddc2830539046602f8eeb1776046408e8c3897773bac02d805f1776045c5f24ef38e5a1bd402d805f00ba03d40328bd717ba070c5ed4cf9838233e2398c05b00ba1cc4712c45902c604f2398c07904d601ec03b800d00b601747128d3f08be0ccc09f82930176033c2e885370e4a1cc45acc44116b13896135858d0a863894778c6391ddf1aa45b54c3f80c2001402f8017187d2d662c686b70c72199c5ac4eed8b1a1d5c743ce871b99389602d805d086e111c221813f019e1e3a69fc26b0b1a016c02e87550f02373435487830c7210dc220813f019e1de23c1c06100be15043c14cd187960f8a5ecc06100ba113c5ec4c21983e2edc08c8c20998716947124c798892169406c80bf0802388c1f14c31802a00140694bd780b6017c02e8bd7199e07146684bd987a210ca0f0c05b00be01740f081e7051e2c5e2e7813c823f2c5c1178c1f18f2047c5e44b1780b601746618c31023e2f6212dc05f00ba096c58b8d3e9dd7016c02f805d17b6331408f8c329dd309d43ae4ee7831e079a772c07b00f2018402f8cc99b9214c2361c6c30bad1e0e0288782987f0144299819317cf161c1144be18a0e1cea5e0c05b00ba2f045f046b18b361ac25e0cbc1187e04745f345eb8bd61b225f0cbe119913b8e0ed8202986b016c02e8cc717be047c61a46b1846238a42f886b09dc3199c3578dce9dbb018402f85411db9399623182751cc93b7e23384229dbb01443b14ed98aa214c276ac5ef07c53b3e00a807701cd33e603c820296fb2df431c4c3799f20f822d9c58d0b652f8661b811f17c12f0608b811917813b360f9817703453b0e0f68eb682ff00ec039417d82fa05fc2c54ebf8ce619f42414eb782de068a753c59d0bad3a5e0a380889d1305240444e8587420c1a73fc1eb03a639de0b881be9cd700746ff8dcb01a5397e29c8d509bcb141c2608de50b613956724808900ba09a25e1c36106be2f0a728c56b1c9f17b4356461f8a6a151c1ad40018c3e0002725c6790d6d392602f81f50111391e2a3852e9c8b07e40d04e33816a044a305c0a1023a03de07b860b01b9387602080209bff12b46fdc5ab0b1536560a580af01cd35ae0ee80729ad309e410882629acf09d46e78dd90bb135960f782829abb375c2ea4d2b8b8e11a46958d5d0c1b09cc3064d5d8b8e38ca6a8c49f097534ee1e483e29a570f246954d33890634c633c86ca9a5739e41f18d238cc61b2268dc5dd0ba1345622a85d09a1711542f24d018152042a308c2731cf10bb6308867c85c70b8c00582ec99fb161c26b4cf98cce1ada67bc5db0ba133d62338cf38872120a673c6610d1212e42bb83e099c30f441fc4cd9831e08a2669c20b045132962288595094a0d4c2168ca50a59332e2a885d4994b154423185d4992b118c71d4c8b85ba135a62ec20b18a306e41344c4f88c610ba622c5070b613066252852c97ff177c0b1829a97f309cc1324beb88a20d4c2164baf88a62eba5f1c67d09012ebe081842e884b119c2124bad8cce2e663578e2896fb198c1f14b6b8b2a38a25acc6a907c615d47144b4f875214ec1b446b98952129c010468f87a210b2213c43b084d057e0af80888c7f033c1144625837214ba310c1b904c518660dc86178416098a307ce930bea19d2306c157053517d63548e288bcb177c2e844278796109a19ec1f504be39da199c45f0112016c09e432b88a210ca181c2a9064e0c0213bc4ab0a59091e22c8140847700bc03842358a9e0e320d9c1ef0405065e05a820b0215036e11780da830b02a40a181290215027e0c9820d044901462a28bfe809f042c08780b70859012e04f804b1a76013c02841378406021c1df40a387ea104a027c043009e35a40488e4b17f1013e6708ead1a660ccc6b2802d02d23a3c628805701460cf41958d6b1ace138415185e5032d012e027809f0476091c04980970096022c13b8d2b17d6342c0b68185006e1ae409b8290830b332c30c8c45030a0a1468a41858146095430681b3022a188c73086170bc233e40c281c100de001c01d82350c42346a13bccd3051e339c147827705e2301a123c303048e2d646658043011a392c5f14247860608ec04f8b7d048e183c0b68e8f16d6023459280370d7217d45a78e97014e2e6412a81b30c4a18fc347822d01ce020c0428153175a174c5d745f59d1e393c2fa4c13892a1742123c16d048e304c19d8df1005e3ada609c0431c963b341428e5496fb0c0c60c8b7d1d56026c5d54bf78676))) (q (q (ReplayFast.packedGroup 6 0x49e03c8017034103062c48224817b392c241400d83c23b3c030805d0b1a1c4c135800d0daa072476e86f90ec2096c3ab8449017a1d74226843108661d6c23183c70b0216142cc87410d3a196c3378dd70d4e0ffc2ea85b105de13742a884fb09de1d9a05ec75708923b74135858d00b6017c02e80f50b921a7430a862d084e107c3aa8065068a2f6c5e48127024a06b406080bd0bc63ad220fc4570f49096e2ef8bd908aa1d7407a805b00ba2f7c03286a10ea9072676781e10e26003436a841f17b21b7c12d81c91a161e8a0e4c58d00f2016c02f801700ba10fc07a820704d633745ef8c7d0392172431b8259045e068466b425b8e26003476781e10daa107c36f820704d6163402d805d0a6e1c1421f80f50b92096c5ef8c7d0c6e071412c8ce3045e3acc66b47059d9e0784006841f17b201ec00c80050f461c143728407092e1e643b983011be203646518b49062a329a382c5cb17c91bfe101829e8dbf2f643838bc10e0a34543b1859b04d61634030805f0a8e1bfc21e865b0d4e16c436f876304d6163421e869d1bae166c28384ff0f65107e389800d03c21b5420f870d00f601e4030805f0ef21e0c67c87808f071e3c030805f00a21eac02d8019000a0d74032878a8ef31c4c00681e10daa107c386826b00c2016c02f805d0f0601443d287910ef21504032844b17be03d43c68e6508611e0e389800d03c21b5420f870d08921e943c18537089209ac619c58d1d0d1e0e103859b04d61634030805b00be017429885330aa2161424e84330f06150c0328bdf0d3a03d477487a79bae175a3d2c06100be014402d8019000a1e92386c1e100c2016c00c800500be1c1c380870d0dfe01443d2c54718651c363b1826b0b1a111c31c86810d6e199c030805f00a21c24161870d0a0e381425c81830aee08ac05d83e6883f1c4c00681e10daa30fc22b844d086e173c103859b04d6163420f806100be1d8c3808705079614cc24e8de8883f081c135859b0b1a01e4030805b00be005c02e80510a66127425581a900961e0c2a180650c7237a45ef8681083e1e343d387a50a0e0b0c25c47838f061de46f483cb0efd30fe21b85cf040e166c135858d00c2017c3c78c3f08a21e8c1e580510a661eac24e85411bd130fe0f087070f0201943c7806100b60064002805f00a21eac3c5c2eb0586301236acbbb0e4a1e3c3b082070b36163436a85cf086e117c22987810f460f2c030805f00a214cc3d5849d058615f4394c66707c11b56392878f0ec2166c02d805d027e02ec66786d48e43111c5ee46d58b6a1e8a006c71303c21b54390872900191d8e030805f0ec51ca65ec826b0b1a018402f8bbb0e0a10e439447638a821b7e0288708801b0784390858d00c201743b1800d086e110421c86df0f1a373421884330d4a1e2c23183c70cd23882006c00d02ae09ac2c6806100b61d0433c8485074a373c353865b0a6e150c3c1833388be0e2a006c47d04d601ec03c8077001a016c02e8139066602ec69f854316b23bb23b1c1e10e421c042208762978301ec03c806100be172c664476384d61634030805f0e53014461f87088e4309ac2c68edd0df22eec3ab84410d6e199c33c844100b601743948157027a04e422987208e531104030805b090a120c231876308be114c3aa875d07961ca41f047638882018402d805d027e10c4390c0bb19a21d7236ac1e10ec62f043ab8bd90eba03d408a847d00ee017439086d49783078438987630b1a11141358bc1187f15047434c398ab214d25e0c06100be014423e807b00ee01743c88bd90f4a11dc07a846719d51d8e222871304d61634030805f0e862f042cd8e290d4e1a9432d8dd70a6e1504298876317df15442eb4bc19dba2d6405f86d48f67018402f87b3095614d42a882750bad1d3632d874b8d4e3a023a1c06100be01423a0c26b0b1a1abc35b8dcf1db91c4e0f087410e261d143a586f7089209b4103859b0b1a018402f8e290d4e196c29b874d0e862fbc5e0869e97df018402e83c707960cac3a4474b8b361c943a58bef079630e4229874897df1104030805b00ba38a435386af0cc219e45f783e307c2055c05d8485027e117c3a1872986ca0d7c60347138e8207847678bd90e921c4c22e84550dee03d4394471397b21d2402e86d30e261bdc07a8c7d01b21d1a394c6f70da601dc02e874b0e4305940ac8cc68e27016c02e872883c33b3c127873f0e421c6c0f087129873018402e83c7079610cc3a44c33871a0e2c1dd82e898630b441e14bfd8b9218dc738474d80c2017c3a64bef80b6017409e813908a602ec66887488e9b14fc028874c83c31c5c5eb873b00f2005c0d0828f050a047c0f0859b0b1a2fbc29b854f0dea09b408c8c3117b22ff432d87350d4e31125fec44b087e1dfa5f7c59b00c2016c02f81e70306088471486a70d12046438485070a7212ec5e0c49d0a65047e02d805f0a9a3b9a08cc1191782095408f4bd780b6017c74841e183c2088402d805f00ba04e409f828f0b9e0792390c7210e352eee02d805d0e631174394c0cf027d1c9602d805d1c491c86127873f1d9e016c02f805d0e621c945dd86f50e5204646188bd908b61cb439080f500ca2f6a394c6f5050e1ca407a872d00ee113c2268c3102ca0462317c58d04ea18ba3b1c2750ec52eee03c81c104062eea08fc05b00ba) (ReplayFast.packedGroup 6 0x12461ecdb9091a024c6924c1f8f4a1eb460f8489091a122c0498c3c987f004c00182e90a960b9261ec30b0092004c0018c351853346418a8d1c983f0c2c02480130006024c6148315183e30c461ac3f5184f0ba461382e4986336cc24b8d1e983f126424a8c1e9853012400980031b5e349c1fa82e905ca1264613c54b179130961df8c218a96147a60fcd2d062a349a60bc5b11aba1a92608c30b0a3d1e963d687a50092010c59b8c71008a309c24687ab18852f7e24483c28f4b2f7c39787a5062a3044244848d0126311a608cc75092e024c6244b3d81020efa3d2c043167a0c2c3d28043091a2cb4244809b16752f96185874497bf11f43d64bdb861e2e7a5e6c4a309a52f2600780031bd6034a5e0c51f0a3a128c26b4bb780fe147c2a68202970701f468e8165051e04c46bd808f182d13de24f84b889e713dc2bf84f296a71d145a6cd9716830c446c8468b8026000c34547858ba2152c3c24b35899217423dbc5950ba91ed61a9852c8f63153c036838e8f5b0c2c3d2c1ad08291e7603e800f1bd604323c8c44f0ba11d7e3ad8b8c875f0ebc3af478f8092010c5c68313172904662d283c902320f923bec049008a010c5aa831316991de6024804316e20c4c5b441ad8d9e1ebc0d6477580862e2a3b4c0490ed20c5418d8c668ed301240218b37061a2cd23b2c04500861e923a9c4391ccd06b63a981ad0ec90ebe1d787688ecb16fc02280430eae2d220d6c09703591d6e18a831b1b191d4e2ee81ad074a0124021824d0ea6102c1a082bb049e17042c985a70f1e1de43c8875b09c2369a3adc7650f261eb43ce8441079203643ad424d8b5209341a247538ea606b4024824f0f1e1df418a8d988ea717740248047008a1d4c3d8824f0b82169c3c78775192e32dc2708cc08f6715342e847b181b21dc23d7c5a904961d423d5c0ed0d9d06b63c781ac8f4b1e643d28b33008a010c3d4c0e916911e96022879900862d923ccc79901da03bc6124799987a03ac643470b9bd61c2a3cacb5101d22cea3c7c08100fa11e23c5c0eb194d1e1e0768d0e835b06b412787868efb010c5c94773808a010c5a98b6f01d22cf20d6c6cf00fa020423c878b008a1e3c12787730efa1d940d6879c8f23011c1278d4a8f1f020403f8049008e136c2ac878d8f1a35546a984dd1aad1e363c68dbd09be36fa3c6c4e109c637023c5c5bf067236823c3c7451b411e0e6cc84e31b511df602480470b4e2e0a3bcc0491b311dce2d483448edb114c081813a8e8f1d1c7104767845e345a3b1c0ed01de30aa3b0c74905d11d7622985d08eb7100471183e08dd71bac36b82f30dc11d5e367872701b21c523aac54d031e33f41114751808e011410482448e93012402384a309e91d1e334867a8e8b02041e14741867e015a39bc14b01c117862558534805300a40b581c70bc2188c0d747318852044a38bc17b03411c4e14382628e1f04f412380a902251c36353868909711c262cb85b0806300c46f8470788b2126a382c57707c50f7e2bb83df097d1c0e09e813b006e01ca37ec3530719185625186148df3083c06482288def10e423384208dcb0b2c16d80208dbf00ec03a46db80c2017c6b746d5817608aa369c2990d9b07fc2b5469596ea350c1888d448bc71cec2f1800d00c2016c02f80510a9214cc39a81e503ce14c424e853903fe060c2a8856b09761a0634086948bc7078427d86cd0bc60d1439d86d30e7d178e39d86cd0bc61b4e28087368bc7178c39f46cd8d9a169c39d873f00c2017c28380510e691b3639d800d0d9a141c08f87348d9b078427d83450e7d107e2d383458bba1702006c00d0e35049e2c6844517b9046632f804b8cd21002006cecf0e2e107c392800d00961d1c37b806100b60054002805d0812034c3a286d3079202fc06c8c79183e30a46108463083a124c2188748809707843928ecf00961c0c0308019000a017c02887090812103438086cd0dfa0ba406c82c11941012e0f081270e4a3b3c08c841901ea017402d8bdf00ca00540028409081a034c61a8493092e123467580051be2018400c805f00ba01443d2804b05d21df436d80d906890466093872500c2017c02e804b08121034030805f00a23b3c02d8019000a0ba408c8457089a12443cc877f0dca03640e441198f4a04622f1c07b00f2018402f857f0b4e30e208ccecf00b6005400280d302321e643c6877f0dca019405f80d9176d0466767807900ee018402e84310506123408c4427889202fc69d400d883e1c9438b800d03c21d4438784270b47115c2ef86a0884f018402d805f00ba1e1c0328051084e178c3d444278f621e1c03c807700b600640028bd90f2a0bac14182c304ea304220fc00d083e078421385a317b21ea43a8805b00ba1b54398870e8dab1e1c02d805d00ca178e07a8bde8b4701ec030805b08b6151c1c68c310715109e006841f0ea209ac3d78717040e1e542c88441084e178c3db853d0b45185628884d08b47018402f85470a6612742558de90b461ed22f1c06100ba0f1c1e5832b0f51109e03d83c103c2003420f87af0f6e1e1c3ca80610032001402f83a900a21ec417582c31b21107e2ee81e100f201dc141820305310d1602d805d03921dfc3b6841d1682320418d8c7e84b7018402e8453086107260e48bd106be2f320e4c36106c632ca0d6c0d91951)) (q (ReplayFast.packedGroup 6 0xde2026c3fb01b900a6014804d0d9d1dee03e800302ca01c424983830bc91da61c182e68e8b03ac367431f863e0c6c18e8dba863f36b418f8db087ff11f43a243818b320ffc3378b9880530124021830b171a0e045b4802901362e94248808d0ed22c8a3a2c47f0f591bb60eb806e87030124021830b0dda0e043a28ba48ddb058c024804300fa05941478497170202745d241698026000c22a816887030124021809d051e2e0206bc58507f100a60218049171a0c2c127841480030c2c04080010786035c014804900860e045c68b8b061a2e421c0c02901ae0dcc00083808dbb16fc20a463b8092010c5b38b6d061a2da21b9c0490086038c5cd8ba506322ea2071c3b117460c345d9400181ae00a4000807d0092010c376877b01c62da459b8497174a18ec0488b2281c71b74185804500860dcc5a58b6707f6125c76283b101c600b45d1437380860dcc24b830f16e216fc24a86dd06160af62e8846305790dce186807d00860dcc5b6863b164e0a3c0478b848ef71bb406b80290092010c5c68b8b16ca0c3424b8b908ed312542e8808106fe0efa376c02901ae000423181570dba17942e5849b0a8e0c2c59e46dd801e000c248845508b2034c1b945db808a010c5a5830d16a10ec61898bda86e7010c3b48b3a857b172c2e783b10935038e021800f000616fc2ed8409167e2e8c3c480d305820af422c879b01c61dea17cc30b008a010c5a5830d061e2d445aa8491092a16fc1d885d081af035c17c83730db3125424885d086e72f9417cc0d706e60c7418d82f900520c2c0248d9718de36ec11085bf1781035e06b8373063600a4185808100922d342a383be81af0dcc18e831b05f20c2c024804501ae32e46dd85bb0f5634a206bc30b01ad0ec60408c2486e70be4014804906e6025c6d643818b7e1a0a1b9c30b01020f0c024802905f2011465784970f5634621a3c50d0dd90be60148049008a0c4418a837307020d1c5a682f919410d1e18a8311000200a40228347090e32ca1a3c381092a0d1c22b8317062200a41d885d1062200a418b8381092e0dcc0768d210b7e0d1c1858c2087630c2c0228cb50b7e30842e8438186e60c541888029061601141d883810db203b43a28cb28db31d145c143b1861601245a943818e8a31aa1b9c02906220c54185800106e60dee1fd86e086e702040228cb30786125c1b6c09319110d1e185802906220c540408045068e0efc6594347890e000217cc0ed092e341a014c30b0026000c01482e507ea00041b98081008a0be418a83bf18560fec02686e085f30c2c00180130052010c17283f506e600040228b2b07f61dec185808100860efc3cf83a7167500a6185834705f20fd401442f980020dcc18583b10702115c36e837b05f20c5c36c8c7685f30d74023804316762cbc59f836d09c22ce417c82a70c961b8e32a834886f700041b9834707620e0436e83fb057613ec2df837b0646194c3568e810f410dee1a385bf07620e0422b830b0f0a022c3ce837b0dc51e7604a8bbc8f0b2edc14846dd88ae0c2c02286d918550e061d8834706161b743a2808b178e0e041c182910dc7025462b46dd808602041e18b3a87630dcc1a38043062a0c4c59f86dd00860b741ae830b0762024404d8b1b165a0e046fe84990f091b761b98315068e0c4c0218b3f0b7e30421b9c04906e61b7463780490086025c59b46dd868e0c2c009800307ea0b94014c0290b7a104a1b9c30b17ca124436c434786e60c2c1a3808107861b660518c128b77125c3a243738092010c1b983f51666316c18a8c5e86e7010c18583730b76317c5c883171b461b740498d0c8b7700041b9830b068e010c23183150f1e2ccc36e86d9093616ec20946d9987e1b642e8437380860c2c0248c5b171a365c18f8d9b06e61b76009800305ca00a424c86d98b76105a1b9c04300922e340498d08868f0c2c02485cd07e21b641b9834718b51b6602183f10b9a0d1c59943738b9e0c2c009800307e20b942e684510f3a0dcc1bb8001008a0c546538d9f19d20fec20e8796890f0fec393447b87f61e7c28687a08147020405143798be63a021a3c0130006309a0b4c45705c9028e1bc83be80031eb418580010922125404086a1077d00a61fa802880031b743d687a50616010c3718c1f00022ec45c98bb5061a16fc0518ba080031e943d686dd0dc6307c18584870916000418680430026000c0b48c35171500a60148bc882d3010c2e880291746035e2df802d8a8a147a014c3f5187d00063d6848b090e174437186dd00861e943d68b91183e2ecc2df830b18421b8c36e80430f4a1eb45c88c1f176630f41fa8b9f054601145a8804716f2000c23d8419019e08840388b73164e00b40b48001175610ac5ad8527014a00a45bf400185460d8c36c877b068e035c0004c4397560d8c5934c3d8b7e0c2c2094c1f8616010c009800306260c3c5cf8bb107ea0b9461f848b17911b8e36e804900861b8c5d24ba78876334223dc08100fa11ea371c6dd008601243d68ba7091a026c5b446dd8f5a1e941858049183e0c6c18e83110dba102422a83ed187a01240228489092e125465b8d2701da1bc437085990b621a9433483ff079a1b8c21685d101020dbc1df46dd86220c6c1858081009201146218489092e124424a8cb71a4e03b436e85d105820efc2a586e89887) (ReplayFast.packedGroup 6 0xe403848c99192112c55a4b7983fe07921efc3df07c12dce23480bc96df098c0a6810c96d3380c25d4b6180d607925adc6a70ce6371a5a9c5a709f12d466e3883e969b11ac2104b498b3e11ac7334b3d9a62120259dc5070a1622aa59cc4831c2616c259bc46915e12cd62cc8bdc965f19cc5f14afb8a722bea596c2730bb11c3615d870c96570f9c593c6670d191e1628087b10f0a1b22384c5010e112c8e1698614963f090c0a5c14b015e043258ec5070ad52bee283874c8f5b143c25187ac8f6316742a985d48f5b169c27747ab98c6158c62f47a588d62bea3d0c0bf0b691e7e0a1829c8f3b2eb41f4479b9c263a022f9c5f31c511e4e23484828f1f13e4278851306011e2e16a838e8f0b1aa4740477d8aa63a9a3bdc14301111da62ca8de68ec31a9c2d8474986720ca4279470f88b21c3a3a2c5a11acd1cde2a38ca4805313fc0144731872a0f0223dc3a508f5048e136812281c7152407143b1862e0ec237ec4510df903de05280f6884b10e421246e188a61b8231dc44f0c75176e0bc85da8e1b117c3d8470b828a0382378c0af0e6d1bae27e8e5e8dd3110469d46e78a8a306205bc14f016d1b8608184308dbb040c217858904d11a2e1d484808bdf17bc6ea468382c61c1a31dc10306e5187e0b781a083db07b40d345db846606922dfc16f034916f629c84b88b7712942a284d28b73187c29744c98416099224cc16d0331125621d8449088e22c21bdc50906f511ee18a831e87ff16ac25184ee87fb24f42808938877b24dc1bdc50d12fd02de05b873086ef05c40c9437387a210ba1b6c14f1a01048e21f8122868f12bc01043238b2a305a17cc2a91ab10b961348282857b151c25883510a59038e0dc81e2814700ec037402d8a7e12e2014c597093e1c342d840118a7e379a000c0450086000400880290616004c00180a301c60af45a185bb052600b45a8828f0efa2d1c6fe83f10ba2023c264876916390af6022830b0102004c0018315062e0af41de802d191a32fc17282e705260fc459a42bd861602041e1830b06220c5417c82bd008a00b464683830526174217cc07d008a117c17c816519190be602285bb06ee322215ec30b01020f0c1858317062a011465f8bd10b7e1e140478c9c81c7024c071416988be0502071c043000201140518be516a20ffc39740a3800200a418580e302d20c442488495092e01142e880a306d905a60718001002200a436c830b01460be2071c045008600040088029061600b40718b510efa16fc3c78029000200b418581690bc9038e1858029000200b40228011062a0c5c65f85bf008a05a43c28095193900b602285db06220c54659400180520124191802d06220c540718001068e30a424682bd18610d1e049802c800300a4016800101d60c2c1fe40e3861616ec071430f88b60fe2071c02d00520c5c188832300220c2c04980e2857b000401680eb06f600a2071cd210d160254681402d8646000400880290616010c1a380e901c611ec01683a5092e12542448491057900b6000802900220c8c1a380e908f618ec24984990ba200a4000834701d20c8c1b9801101c60c2c01642bd96de2d9c18782bd0ec111ee34180e38616010c2df80e3074a16ec3b0830f16cd0d1e014830b068e0ff63bd8414868f0c8c008802900860d1c37885bf01c61b8424483fb17420c3c5da4347864600a400080bb0616012402385af068e1b84375841307f60ff422a83f90b6216042c286a509f2375c665432380021d14008847b0b7e13ec36e82bb0646194c3568e810e79121e21d83cb07c111ee36e80110052000437386e901d60c2c2dc84870ec2010c38585bd01462db420a848d08f62ec2385c08100861e2c14983c316d916f6075830b0b720fc42e845b98086004c00182e905ca30fc2de870b0e9216e420945bd8b7a105c3c5c49509322db2385c04700861d8438584e116f216ec5b0470b8f2602fc38544878812121c0d6476180862ecc2dd8b708dd300a4374876108121dea3b0c0110dd216e418580290026000c3b046e98616104c378830b0dd21052373c30b0dce11f420a86e708fa000407480290ef70dec0d646e7800203a400880290616004c00186e70ef616e420487618ec21baa3bdc00101d21b9c18586f108261ba63bd80290616012402386e105ba1bac1fd83fd0dd213cc2858551182d1dee014830b0092011c009800305ca102437086eb0de20fec1fe84f30aa21de62ea8dd91c511b7600086dd01d21b3a36ec02906260c54185801101221dec3c586dd0ef11e2e03e80430026000c0b282930f160b9417383f10ba213242a6807316511e2e147804308be17441c1809d163d1dee048802906260c541858011008605a43c584990f361dec594479b8b7e17443c7c4c90a3d1dee0b1877a8f170c2c0b4831500861de42df8785013a2d8a3bace4b09091b5620c84728d1702042df8bb70786124414843af87b6162a008c00101761b3c3b2804300520c2c022801116920c542dd878a8023000436780eb0022010c00080bb0d9e1d94014830b0eea0c342dd8b908023010c367800101d60c2c05d87650b762e4436a80030616004c367800101d61e3c26682e70d160fc400883af0a9e064a1d7c6cf000202ec3b28ec5008e010c367800101d62dd405d8765008a1744146823f171208bc1d7478984e6)))) (q (q (ReplayFast.packedGroup 6 0x17ac7174f3d8286042a79dc2a705e93ce614685d09e6f0e441b8807100160d6a611c0ef01da308a624c4a50a5d0dce2278372985b12ac3124773808a1dcc79b8c4901da30b279bc0eb01de323a2f3c59f0bd639e20ccc5e703313cd6081858904c93cce64f83fb1b013cc6221865a8f0f32a43c38b929e5f362c2718d809e5b0d0c296468b88861a2a795c0f51d2536d61888db48f2f1cbc23484670f2d1dc600084690ee1304e2208c129acf119c6b34e4f9c9e16c2794c0eb01d22dc25c6cb7509c62e32793c33507f13b5676a85b09e4b162c1f682289e47111c7084f218d4e19847084c178c4a06e460b46258a92189278fc2d70c2908d603682349bd3114c6f446838bbe1a0a645c54b19151bf62a386fc9c27114c70941898a9a0622735c0a70e150e2600f8e6a870f0e242e783869763163c5d84f1d890234c42ec4f1b8402022278cc43d0c713c5e01f8e0f01a53c562cc85b09e27083c1124f1183061302787c1f11d113c362338e2e9e17016c030838c9e13129c16784d0968f03bc0748b469e0f161c2bf8242848f058c1234ee98b5613d207bc0eb07f603da759c2e11d650626254818909a53a1e0a181129bff08540894b0b984a3a1c5854b65804203fc63b4b3383223ba23d4c2091bfd1e663cc8b650f522cca637c43918dd3c1616783d307f13c0e02e805f04d13bce0308ef29e0305541324eff9236111c48e4efd8c3a13ca709c1011c253bee0f581be9df3082c1124ef7850e132277ac14d02253bce15580209de3021c0df40dd814203725bbc24516ee0902777c1f90345327664e843281f303e409d814501713bb62c6874c9dd709ac7384ee99bda3b3c7744ec58b563b142c54ee9818a0892773c2a91d9d3b7e12280b30b1539967328da09dbb03140104ecf841a083c0104eb3859e3aca762c2131d8918f601d863c9d8b08540104ebf96aa0fec5d4471d80021c720fdc1fb03451de62ca87789d6b15d41f04eb3819e39d2743c46915ed39f608084329ceb1be4114820d004139966d285d31b09397e067822a9c97243471dc467121d38ae23183229b8701b419943a7874e370a68ecd1d107a11ac4194e2588d2119c4ae4e238b5a162a67bca5708d62962056c45919ed02ae05580ad0b1536e62ca8db8846b117c11a43fd87fa24ea70ac43d1691384e1ec842e9c0b14ec2d947218b1a1c826fac27b1be9380e07d82669bfb15246fdc4590bc937c60dc818f0416185c111828501c537a608184329bb30aa4182450b8a16141c49d4dc188d6370257ac3cb07922bd26e6c58f15f537061e68e1e99af335c34e4dbf8b3e35bc2ea4db98b3e168450e44ad849e0a6a08cc46302310ede1db8088868f12b41a34c27984e00826d9c10304c936be23589c89b5b11ac5e04d8d859a0fe26bdc04105ce007c0c94d6f9cfa10026b3c3cb17831a9c35286731bae2f042114d5d9a663a4a2f9c5950be5356622089509aaf39e477786c88097012c3524d559d6213c23d3c3cd0f4d354e76a8e80985313fc4ba47a78b4a036423287a685830b0c1608a8c8f4f30a421146918f4e1a4269fc06902d134de2c88e669a6703cc09d4d2d9a661762693c49f0d3d349621c8ebf1b8d347e2ba8dde8eeb0ea43ba44bf857612fa321c4670c853476233846910613466220843915c1345e220843915b91a1606c84048c0f181c3424d1585f60ae2614cc290801343e1da80889a0f0abc1734d03941e20ac06c8ad698570f342328c2b1d253406161848719f32c9c2604ce383f61c5a66fc6670d5e2daa307c5990c1d1d1e3a3848099bb02141e04cdb9852371a651c0e90905199621c86648ceb119c22085950bea19d43648ca31c7603cc13984c899af18b42114cd59c56121a665c4690f611a6e33c869a999300ec09f4cc7879a11947104cc58dca1342660c2db09a932fe0b784f4997b172c14f470998b6393c3844cb7874a118c2404c3781e630da597c4a309a9199659786f68cbb19743324cb39c2a38a2657c073027d32962518dfa99470f2c76f4ca1888210ec585434b872a0d2c1c24c9d873611e264bc44107d1321e638826295c710e45714c7f887231fa640c0e1047d31fe7498465165d2f762c68bdc98fb051c09d4c7b83d6080a63cc073028131de132826700be31c263ac05d00be099a638c21704320082637c465165e371a633c469167a1eda631ce511d01316e2a985010ad1315e27a84f1188b0e841804b238a962c8a61fc3a9197930f62348322969b0f345a64c3782ae04ea1b4c3a900ca0da261ac4691c7930c60ac80bc985719d43368e20985319b433a46119bae184259bc467166d309e2d584af0b153096235846715f930866108b0b087e2392610c439088a237260fc43910bd30662358af8982f161c1314c139d0638a2608c2bb07f12fe62c68ef097cb2f9445d844311c92f96225844515992f6e5ed8443088a22d25f1c44b10c12f6e563844b11bd2f4622783d1008200f41fc4bc988ce19d43648425178338ec0798bf8976f38547404bb18a82196a394c7290d192d6e5ad85b0957f10ec2238abe970714fc1618b8297570b0c6734ba188d217525ccc49f0b2e39d25c2c5ab04892e0e2c88c36970300e403a46dd88a61b725bfc21104f20992556c3c707c523065bf8aad115a110c4604aad888a112c5564b7f888e110422488b2956b) (q (ReplayFast.packedGroup 6 0x150c7c8500586a60db41ec80d3007e00dc37e50038a6614b40fb85588d231a442b446818aa61a02800c1a703f2098a5dcc4691c410bb60de818082f7090c12281f902f5048e09182ed19e50fbe2a2858907a60f546f68bb907de08a27ffc54517713ff6103869e97df12742b98bef0a5d3fee6ad85851ea90b061608a93057e2aca7fcc3d106a60db41fc4ff7894a356c2a58bb90dfa1bb601c86ec895b177425649a784de09b44d34ee780923b9a5cfc10b0222053c2164b9d973e0d845ce4cb1839232c27fac2b506013fce004801b01a53fc606580c5068d3fbe1c8835a9fdb04f401b813a9fd700f401c813e9fd3152468d4c2784121ea46134fe78d72063c7de4fe5831e39d27f1c0a902193f8601b80709fbf0894653820f1dad33f615a830497e3063c1fbc5cf07ee33f411445c197e217022dcc3d907ae37b2284c08703e207ac2dc45038a1213f428189368a1324e4284897a8f6b151c3da4fdd803e06fc0fb82bc9fb712cc6ad4fd984be02da7ebc01b000e064a7eac26d17b9135635c84d49fa715240dc81e69fa30ea42b44fcf8322334a692c0cb1a493f360658cd29f973b3c1144fc997ce13527e3c2c300590b7e16f830e9983128c2888cc09eaf3d5c79f4fc5819608a2744c57508922df2676ce8101e2181435742559b12358c12a8cec9a4b06346694c01889202fc5be4bfb93c6276c1d489bc97e701841cd8e88838b119469241c3838a30045f981c317f53f0e6538c5f01d62e427e0cac30a7e2c32579caf308d22c1a6ffc2111bfd07ee0fd852e9f7f020c0d146818a7213f424f85690d0212e21cfc39f0d650fde16782e107ee39d27dec54d09ad36b61e68dac9f7709d410380d90d61313e775827501e6313c2f94f118b0616040678f6504520aec78846cd8a923e1c0f185510d993ee61988f649f6f0f24161844707c13ec600380c5195d3a5e2a481b90a65370e0688bd119a5356e1a98ec899430634068822895d301a47d88dcb059a3d92571cca115c62ba269cc5cd0b9601bc1c64d358a9e370a0e6c5870afe09020e3c1fd1d2d07160e28d5b038e34e20e2c1cd038a34d27dacf431c813bce01d8ef29f6715641ce85329f63016c0348b649d770d345dfc54704ed2ef61ca8eba9637086c70e4457877e115c1e1854f0bc905ee0bd81a286930d2458d46bb861a1aea5dcc4a509ad115e1df845707852c6e58d809317722efc5de44ed8a9207a2274c4e909da162a7d7c4e305ed074e0f581d29cdf07c47374bc7861a0df25dfc099012a2ee45df8b1a83a7074c101434997ee2f1c5df809b17710a961528348977f2fdc5df8bc69c3b0abc70e40af815e3a627d6c45d19c12efe04e8bbd977a0a3c5df4fab844638e4639c03d01a531ae22f838497872f0c6354bc5978a31cc1b18bc6978b0d941af8bc499ff09a40a682628ecf32443b38cfe9f53060c0714fa78882111442d40df81d6037a23bc477199e02227d2c0b502152f8618a830d17452ac6224844b15611c862cc87208eeb110c3ba47a38752121239fc7430e7d1e062a5845b05ba3c2a3bfc7a30f0210e43bf47a3887a110c3d1473f8e6a2f8439f4fa38a921b6a6f5c54f1bd51786030805f0bc131662c1858709dd0c7e0758c58862f13ec18b831e8e7f1cfc27d824d0bc53e861e684228bc71b042f14c3980f601e4030805f18711b0602f805d0d813e7e2c18222897f0f1c2bb84bf1ec93e762a584d09efb128c7be40d788b60b7406b8c8a9f37112c32d4b47803a0f5c1958b4708593e662228441118531de010810918ed3e5e0dc8f9580e2079a7c9ce091df200f47c14f9184de111432d4b1d8a722c727c7c1fd0a5d3e361ce86c49bcb14e46f24e4d9c9a12e27c5c6490c8d3e262d0827504da1b0a7c3c5491f0b12ac2974f83837206f40c94f8188b63d2a7bfc14302c905e60fc8e43034205e41114f7d83e613e238bc1f90e2d3b7e120824502a23b7c070436d86560db42164f7b99ce1d8211ec58b09f205ec11e4ce58012339211ec1f9047a06827bcc03700e93dde64d8e411eeb08341114f738a9a063c5e64f718a9a134a787c3a31e1d3dbe1a986e09edb0e8c1cd82769e03053c7804f6b85d6101c1734f69843a09a23dbc4670f6d385e2cc84651c2d35be2cf8d6f0bb100be01780729ecf00e40394d7d8a323d846be425784ea081c12b4f6588ba0fe268fcd8109c235022eac4671bae18b468f85d4880715ec2014f638b22112432d4f619ebe25fc4c284fd1305393e727856c9ebf3d7c4be850112f53d7e27f850713013d762a485e4809f053412f804e864b1064086417d82fa315217cc32505f126be29e8539135d3d6e04283be9d4b081c12c4c239d4a185a5a3c14f0215054e0a980e49663308c5a38b3083e705dc0f981a08733051409d430987320ac41844f599d623d5e1048249007a0892624c54518913d561a9832a9ea737d430b8ea5053133ce2328cf287d302fc1f44d538792354a7a8c58f0b6615cc5b44f4f819e38e27a6c5530a0218ba7a5c5471a35398e2a98d511cc61a24369c2730d261b4a7a4ca7504ea28a27a3c45b071d3d161ac842c9cc71df473186ea9e87092471c4f4184da196a3a6c58d04da112c3a64f3f84923b2a32ec67d0d8e12042af85d48c6b18d42114367888e0d9c32e8e109e433c845b54d9b89c6137c6cd45eb8b42) (ReplayFast.packedGroup 6 0x101c15d87230e4e0f246ea86a70cc20f847d283e5086e111c37980bb0ba21c7c0b1838302d1004e239871d0102004c03887330a221c1c39c85cf089a0d6c25290028e73177c388c5450ba11c1e2a58de080e31c7439e84730b461ce429c84fb0bbe163438f875104921d6471486a70d5201c40b18707053a118c3c440718e3e000c379807108963d0480987190bee1c423a8ccf31cae1d443798de51c52112c0c186a72046382438c4cf385862d0e20387228ea3164c3a8875888e71cf423982490e2a1b3c31dcdcf0d4a1abc6eb86690cf218ec20844738e3a11cc397804500861b3c20882d107ea1c7c7e183a90e7111ce38e804300920d0427d872f0e7a104436787271e2a1abc33c903f04921d5c5a180cf1eca0f442398cf30e552d0e3678f150d5e19e4397807d008a010c3798165088a05642428097168518ee393872f010201f423c8c6f1b8211a438c872b1c7a18ec379503f8d9e1cbc7c18c350de53c6629f8f18a07b003c00180d31caf177c72b4c1b86be0d9460d4fdf9fbe08a23b9c0cf0c7e16247b2447380fa02041e8847302ae1dca81cc07f2072174281dc07d1d9638246b2829aa0733b8c14f50378b4209d469650359bae2f82819c2731f151e5e2178796a06302ec7a1502f83ba080a816c5490a5d33862278ce08ee71e5c3b9501f819e104280cc41906b53f7e2c483f89f6b15242e841e980da153c0f44fa98306334a7bdc53f1ef53e962248e1099a310ec6684f8b841636ca7c1c0cf01823d9275fc7270de61c8c2248d3a9d4f3e0c30b4dbb887e3d026dac7b50b0a2faa690c49f09fa12e25f1c10319c631445f18de899c716243d48cc9837a09a262cc03f19911d662cc859b0eb12ece135826d10f52ea66f7852e86270c4c5d98db51b7521b62c385830b1213d46718c588ef7010404f447b84d609b4436431388f60c4c5d4450b91aa11ac46641179a4233c408b8c6c877b01743bd437b86f6142c1de897c86f726141bd893c9d2b0e247c146bb86ca00ac18682a30d763e2c1624dff9bfe098c0894e91849a104272cc5450c292bb62c7859115d932ee2d784109963372c1fc4bcf8b161ea61ec83d700410ade15b87a8839307246588bcf06ca32ea456c8ad117622bc24a8b349abf145480f4d0d894a32de80c900298bf3a5c1ce862497d307fc7d44be386b231c25eac159113d23262218be28c132c442348afe82db05b40d745fb9d7e2ed22fcc549096606dc297431f863e2e222fbc1b91d21115e75388b9088a2b2a0cbcc65072e115a08ece19196e2faa06dcdab1b36353206ac8c90892111c45d40c389620d6429a40b584de266a037c06517a9009e1e883d901a5009601280271c7208ac112806f1ae23984604820f011a40ba037c22b016a01bc2fb40b5844a083c1158e39004e063407381451bee0352013c027016a35c47558095172102d601380251cc208aa013c22b18be302401380b5194e028401285f71ae23ed46a485fb0516361406d85fd0bf2030c08e8ce90286065a2fdcead1f85065e0cb82248bef023c604406f804a00e403740b598be329c68680e9004a3be41158225011a302402d803900e202d467481170f7100960128d0d0bee023460445f79d56009406acbe91a1900962fb8024816b3e9405a807d08a20d3c767402581aa3f0c112820f1c7205740738ca7004a33a40958c09206217de756822a804b08ac0128ead1721009662f80a11c72045401280c30bee17ec3048fdf1b0a3a5472c8d4903e6357a7efc28b2059035671c80d51fbd40c60458b90a05f039c0a28d0ca05b02546b84be981262e421c5c09301162fa2051c38b01460e12815d02b15a2150c4ef502b8a8214fc4de50298a82409e29f88f0a04b16ec169851ca047163c29c8f4084b318cc33982590af6377a810c3a90ad9407e1698388a03b0e741ad501b94a614fc53e50198aae09da31ac6351d493a9e221844b11c533162a98fd09923375c7534c4b98963ca464842158b0e08546625017928e14e44a54f89904a14e44144ebd8a723e225cfcb9f086502d605a811098df09d473c4be184ea38ba5d5c3a918dd2e8629f8baa968f167c5d0431386262f821a7c34f168d0a961af82a498f7075463d4e3183ae38c26c6c45b1b191a3e227868e9c6b0cec01843898a8a3af200cc01907112cd62c88b3486d311141b4478f8b4e1e3a6e0c59f1b81340629f8d00969f110c5a7434b88a20d2a159c2a905660fe254aca9508d22a721bac03d1c690b9e01d82ab06ea0b9a3afc75f1b2d33f62bf858719f907e60fc81a69d27127c27f8e92a02b3a2c2604f7b88860b0c7bd479b8f3638f278ec48108420e941a18c6a8f47110c3d14b27893e3edc27e8b271f8d33b62348f1c96c3036467642618a9e09845b08c70a023036480a4e839d063752348c5530d210ffe2a883fe9d274044708411b9d26046c6794c138b3211047148c130d5e19e475cc09b0901144e289841e8293052475c501584ea081c2f34fd18a763f42728c20719852df62c88b7c8097012c2d84cd7887e03d466b4d339ca216c2668c3cb19a2108c05d8d329757111c5d54c018b22300276ac0bf1da9404e137853d0c71404659384b88bdf112405f85ef1a75403e2238f20982b0f445e88c14a01b344c65680ed172d402e64080e6a013114c0818cae951f163c2c88a8ea00f))) (q (q (ReplayFast.packedGroup 6 0x24f20d7c0f306e5008e1bd847b035e2464011841304ea279420d88ab1d020de435384630c663a9407980f50555106e29c841a8c4703d421f8bfc8837166c2d883790b661a9c23184370c663a94079841b06e6228c60284450a8e179454e447b835e008c20989f70d9e27e429c859510fa26bc2d9844f089627d42f2854713e106be1bd89050826246401181ae85570dcc55041af8b36033c22e85b10d4e18cc73880f3164a04ea011c023130e0aac23d826d1156229c59d8f4d0c5e22a42a881ae8557008c36e84131d021abc33c888f04de26643fc825d147e38f42348a3c84bb11547ae41af9f0e152413b851f03e63bf20cac4670d1505ae2ef8e7a8047104c4c385c513e62464135893b04ea081c5dd80cf0a0e3d347408ddb06f21a9c352855108c61a243198dd71e2226a44d583d106e61a3c7b280f305560aec12e84c1202a05ac0d787650c46008c0ca49ab9356290454f49a99e1a11ac4d489ad154629067c384ab03e639b24d4c45d1eba26a24f9ca4113cb205c7dd8a98930f104c4f289f304d611744c385490bca1052553c6331ce2095c07981ab1ff516f62e38e19023a16f42c283970f6927ce4f2826d10f926be4fc89f30a723bb238ec71d135e2a9a621c5550aae022238cc71904ed30261f98224980f03d430747a781ea1e9a602c43f08962a124fac87d088a27d24f9c87d087e27ca452c8a50896111454348a5914a110c450471f87f23f7c1ea83d3031a061c01046118c221c7c5444b2582c610521b0cc09164a0d841af8c04964b363c1b28c068007000c621835f06ca2c92604cc091b3e0d8c6c84043808604fa643ca8301b227c2574c20b019e321c66941698416033c30b863f02d205c45744cb1819e3be257dc58f17322bec545843d153d291621c8e168dbb1b745224c7d829a31f2643cbbb019e11746f5818d030e341c6384c799fe608a263bc10d1fc63f5c66940018002338a638c00119610ef600083bc979f00045e747a980021ea21bac00106e90856000821487df00041f7426180020982613c0011fc92fc60008bf089ab000426a4c2380023f2a2dcc0010b712fce0008fe697c700045f9434780020d1a5cec0011fe10fde00083f696cb00046134ae980022ba25a1c0011de52cce0008e1c9637000458d4b21800239ba0e3c001038d290e0008ec493f7000463b46b980021ae223bc00108ed1ece0008c228f5f0004643479780023c6a3c4c0011ea51e1e0008f0e8ee300045b2476f80022cca3b5c0011be91d960008ece8ec3000475943b780020eda3acc0011ce91d5e0008d0e8ea3000463846e580021b9200cc00100311d2e0008e488e7b000472a415f8002057a39cc0011a091cce0008ea88e5f00046f6408980020222395c0011bb9008600080208e5300046e5472780023742391c0710c491c7e29f8539151917d62cc85f48e3b150429c89b08e33187427c471585863a4a2dec3c31c3115d628385c705861b842b985750e5216f237dc54f1a351bce22382c31ef615cc2ba872900591b865d087608dbf117c7a546dd9482141c52146d78a9e01b40f346cf93f2141c4fd46b197421d2a34dc3a50c77118c34146118a7614fc553460580ea1b7c01c8ffe89d73cd46f4449180ea00dc01c8cd288e70f8412f8f5487cb0e8c23c43e18a8e0d4c6ad8531095635e2027cbeb1ede161402743838002370c1e88103019e2f8c7aa90088103114c000810301022ebc0658ce2809f11441a98d5b009e10c20d6c0010f523d14010408199a6082c0818f6f1fd63144657407f8dc21d7429386dc80fb162c038c00109d5011e281893a808b1a6c7e840439d0e0502009c00101963b72001cb9d16410006001807d00260004021824f0f5e08ac70484091ba640f46b28bfe8087004c0d68463008e010c00080030456088c704840b0b12374c022818502661e5a022c0130002010c2ee903b053d0006009824f00021c9a007c4fd1cc5000600080130812102c02240018002003c397801308d206b2007c40d0025000600985dd001e000c02380010dae1dbc1e480710eca034c22c903880e31dbc36b80130bba003c00181630926034c37d85d11df214dc3b5826d1801011e0098045835a1dc43974043849e004e39e86cf00e202ec03f872f00261c546e786a70d5e198430287270eae1ba4078872302b2033c37940138026011c0228043051e0a2c11f404380fe1cbc367808100fa0114021824908f21c9c234878680ff1c745a1807101761b3c39e8013001e000c1ee80d300fe0a1412487150b3616d43958f8b0e323eec393407f801e01c400183dd01a6058c22c873d0bbe2ffc81c827304463cfc10287150eae1ac2038c6cf0e3a01c403f8765080e058c1c1872280ff01c438e8013080e1c8c03f83838de61cf436783dd017e3d0c38a8ee11d7d01fe03f8459048e40bc14840718d9e1cf47a1863b0e2901261e48b7c80271c74024873d00260e9403882490e2a166c6e786af0cf20cc4208872f07c2111421c838287c31c9c397873d0d9e1214659815908ca0e0e379872b203e3eb2038c0490e5e004c03e833100e23e0c3938165207e0a5c308867a80e31044024c73d00261c7439386cf1baa1a9c33083bb0e3e177c0018491092e101c3918447084e3edc69d86f30e6602ec3d98c7880270124021871d0e7a11cc2ef80130682) (ReplayFast.packedGroup 6 0x62c0c88bcf0a1a253c4a8846b079a0e043bc82ef07fd1436013850d09f62f340c8818b164616ac104873f09462f3c26882bb19be121c4ae8f23128514362d5802709f62f340c582090e7e128c0c88bcf09a20aec54b850d125e24cc54a8930952f25bc4ac8965152b10ec7904a4192ae14044ac4505927e112c42d41a3888e21620bdc4a7148105462bf85870b0a05ec05380e1010605440d143fd8a0a16bc1fe45058a1a14144c04a93804e13ec5498cbb05ae0e22549c5af0829184642b8c2688df11bc24d44d3800e0b8430884d2926f215c1fc461189f63c2439f84d10b0a15fc30841fb9d9a07ea0e6c1cd0882110c49f41cd926e254a0d1c4a903460732548c3eb0b15079655a81e489a71cfc27d84d909a60b8435c4a418952215a1a5c34b08f128fe22388b6947b14fc79849f9803e002c0c949f788d232ca4fac44b155d27ce60c8b0493cb111c57249b19cd608fa4d7c15d053526b619883f88c7718ec2f949ab8412092479f8f59048126a679f8f57032526661048e8c930f0f442278939973e02a421942459eb208de11b8244926f11042238944917f10f445f492d87a2162a48cc729148500660058018920b1bc42644237841208dc74d80e090af034442b48ef88f2053c21948a98b2a10e42338cb28c230dd41fc42c182aa0222013c5af1ec20b0428380270b5e0dec09182c10a0e16ac30889290e1f084413c8b7f0de23a32308c2c10a0e25941e480270fbe1cfc387886704da11246008b830a6e378480b4123880e2562013c5af1ec216ac16085070e7e22a408a897712ca1f7c222859902b208241248f3f1eae3d0c05d861108d224a4696812304e625bc1218027014e00641ba48ab842209e458f8b7e91530b04283897710ce25944528959114f09247a748a588d2304a42bc0c9004119761e48c00858325842d7837b10ae0b0443187db0bdf17bc32e48a3a02623ea42bc5af1ec20b0439f870f82c6177c2d5820904923cfc7ab8f4305360a7c0628b9d04f20a040708245033e3d645e781d90e1d1976203895485830b044b94609833e3ba2160c65d05822bfc12486091e9e304c57548198956290a3bec2731aad197616082491e863d3c05d859512aa258422084691a76198432e4777818e00822adc4690b1a156a38ec44308822aba160c24905823d7c39f8e091df2184601e85ab042209e45bf8d69048602a40b8814b068e2f3a2dec7a916c9156e32e855b0cb5159605382448ab715942ad8c6687070a0404442c1870625cc7af82c110c50ede2348778858308242d584ab0b160f441604383870625cc1db8f43017623ec4aa892504d614f45ac43b79f3229f44738aeb13ba16547ea8b6b1e86150c35386af01762b3c330867907c62e9c64b83c7161a0aec08e438392e61cfc1048f3f1eae3d7c43181870b5612ac5e782c1924a2584603896a84c30dec74086af0cf21a9433486a704c21c7449b80230b1a18444fc89b10b7a2a4c40d8383115609bc1608547076d0e0e36083831542370454d45bd8b2a1b8454685471bc22a9422085b30cea339c55082bb0b791cf61a88d388e1b09cc5f746118c221b362a38de10829184620a82610e3a1b3477680231d0224dc3088857089624b2308c71d0d82082c35386890c22154428f84130c7e3c4406783830306091c57d803909563552366c4150b8e008c74086a704c224dc366870c8e47000c07681c88e1b23bc3a988568d9b082c209863f019e3d9c12346118b2a34cc6ed81ff114517de1ac8e96882f376c1a68ed8876f196c7b184451526105c55242c18c223e6c546426192760b0474086a7126e008c2c68539076e098432d44178bbe3972130c4370d5a17b42a484170bee098445485e5088a2a8a2fbc549086e1794452451782b21e8a1dbc9370a720b0474086a51bae1ab42f686a70d12008c2a481b9082e0edc2fb82610a2e22a455186cd0416185c72e8cff1032059414481591a2109860dc8549185a3e8c2a885550aae372458e876b06a207fc131826104cd1b360dc85490b8e2a8c548820b0c2e19d46738cff04f61cf454f82bb0696013a2fbc023037224dc29c82c11d021ab42f6870d185a1b342a88b1d03fe2ad42fb470d804624dc740841712710ede2ef8de30a92179422a83b6882f1ab42f686a70d12154c3758be916390ede0dc8549114e185c139877d17de2a447e38a8a8583008c1db89371d021a9c160858d0a72196c20a84371eb90ede3bb8722858310541608023126e3a042e286a70d12177c7888ae885833a04353893700460edc54985c70b8a339c160806d082e1c3455444179732060c7e943b7804624dc74086a70d5a17b43528dd7076e105a386cfa312090ede2e285950e4a0edc0b581ff163a393c2a983a5120a171c2e28a9112321c3467343b78e4a09cc13e827b06f21df42318683076e241448cca910aea2a2a482c1b9185a15542ab876b1c060222453c1b9114e30b2391c7230372229e2a88e3f0c2d228e139816a911f09cc30c47238416349462880ff0e45096613682751e1a119c07a82590d8d21f60a381648ff311342f2475384de2ec236ec26b17611b3e1ac852c8bd72a54233846b152d11ee06c820704ea11ec66141af84ea375c31881af1c5d179e06c85e688f718ac2f58633035f118c0d78ea48837119c3a942ab81b211ac2f540238046)) (q (ReplayFast.packedGroup 6 0x11342558f8709a613943cc830d101d37ce1278ded9f3e0d12680cc9b1c8a0a7201fc03f09a5205e01f82e8901f205c407880d1a02204a6f1c583153d37766c38ca9045e352a6e8cdbd1b97093c2094dc984da2ac26e1ce411c860a626c7c01d0016034a67ec8ed1dd92ab605d821d155932e60418164972323b42d944f5997e08246c742b5856a13d211bc2090b56090414082090b5608da15ac2b51c0e3fd2393c137092e0a7a122c7171b221e3a0e3c5a7048a2a7c2c3820b043e390c04f800d001636440e3878e862f103c2498f3886270c5c189461f807e010411541e184921b040f043018b0a160439342f38fc2259c48b82f301b232e2179c96705e6260a159c4550996179202cc24919fa16b4792405584420fe415985810b0a0c141808c57010e187a018c03100aa01647ef4b4187ea1d623afcb0108d62c3a186c75f061a2d045c84d2d87ea0b34696475984921d6466981e09b7b00c402a822a8dff021c70686fe848b3cfc1048281048936de2c382b89717215c112483b922e03644b3475b90762bf40ac88d2861b1d6c1868b8a9b23021c7344d8f8446089401e8df28adb0b5c2888a3f1e3e2cbc2e782210ad92df61e48d2b16f90c662668318995b082c7048ef909860fb42c5487190e208aa64cccad194e158c64c4d8d853e06ce0d9829a95930b0c25c4ac18cfa30d254cca99158210e45644d67888610f422588d482bf057c7f64d659aca112c21e88969acb292c21f88909a2f217c21d885a99b3239c07a8b0c960b10fc21e88b295cb218421f89688adf15bc2d949ff8b3216ca46fc1830979170e4ff887f087a220a2b6c18b18e112e63448661097215dc1f34099875214ec3d180990ad912562e184948eff2b9468b843b16091d567828fdf05c21d6216dcbd90efd0b2e582843f11bd047e0c7811f0eaa088c16582db0ec92fc60c38c2288df2fc408f818f08de336478282e10ec935561348cff1fc534e6215814f1ca534b616f82249a43063c16b846e86330c64111476f9f062eec167876e9a1f1f4c683c6e10fa1322e52383a914b52fce16787648ef7390c0f986168c23397c067877b1f0513662228eec8733165c671417b81ca365476d839881af322c3c0817b01ad11be37c8bf31f7a161c6504189823e1534784818909b20b8430842df8b120b7a130c44d08dd096e2d782608103096c04047618ec22a4e5dd8a9295f72eec57d4d058a7234821a7c451069d2bb62c68aec9a070f4c6c64cf388723c723d9c76b0f65339e22890048adf15bc7444ce3888216ca66fc2091f551e26360878898eb11447fc49fb98ea27ea66bc5491f2d0db6228836c86d3150c1b443ef8e860fba5f8c11f17e12fce08f8bf28f5f31d43d7476f8ede2ad2438c03f1ba502d6438826d016921c6449826b10e132fe76d8f131dad1d865dd876098f30ae42c084f4976b36dc6de83111769304e2c4821d18250bae01f82ea98e7340c2238a03156e03644124c679776309e3b98ae90c7d30460c182211822130260cc439088a235a505ca0b089210ec4414a0b941610fc4404c139b1a0b7a510c887087e2882603c3cd1ff93016507844114510b7e106885705be1d92572cd1715c9300613a8e50880703642018cc28eeb05643ba4bfd87a6215a5f4c90304d623aa5e6c7cd12062484663891e974b109c47a493190b609bc47948ed9262215413788ec8f3b171c3ce41239baa1a9c330842702452e6e45c826f13752e0e2e38d669387237c13789d49347270c44c826f1345270e135826d10ed230e4e1826f11852ab6556858a95e32e9c5784b6585a21c7a549c0cf0ee63d940c88a9296b30ffc0ecc1d900e52c9607286ab028a0a6a558c3cd08d6335a456c73f09f622b251fc191198122b643682fd0ec9125624a88ad089610fc55548bf964a2ac451f48ad8b8e125445f88ac967709b43114b37804e2452467c8c31a76233a579c5990b36286a1c7c2d1071d27ce59b89f2957f132430b80fb03760222557c107155e10c42c48f00955f041c2194aa1957e2abc21e8adc949f29742238a4e93eb2a844fa4a198b2e28623d2caf308ce1e924f2c92509fe249a38ec71d13ca2b1a4fac9f511852c9655888c4963f214c13788ea95f7033c7c1822515d30b641648764956b088c11580cb0ec92aa60098228954b004c3b2822493fb27f4222844b14012a8e4648945088a2162550c449088e22d2237c16108dd2a7e11182251fae31ca54ec20d18f11c9e65f8726953709f430b49fd90fe110c44245058a0a27f422588808a0b1124223887e8347141422481a2926724cc7d3895290cb21942258948943316642cd8a18953310f42218b0683cb07940f14a97810e068254ac5510f6d2a4e0c587288763153c72e4319859e083442b4317862e0ec45cd8319174927fe225843f13fd2a46433826f11fd29064ca826f111524ce224844110c10cae2268b9e820b1ea4082832a926309b41358850925f31c43bcc4550829131e2638a908ab7029c783450d80e62c5a269c0ab01a50ffe01c803d02810ff6222855a87d715342f2402795260ffc013840707f9009e54983ff08aa009c39f84fb094615141c48f0909a60fac52143ff87fe0ff401384fb14820e2415d82d30a1a14044b1900f129114364b2900f12950ffe1ff8545004d0ffe01384a30b56082439f84fb179a) (ReplayFast.packedGroup 6 0x784127851f05c2133416788570eb10306012824f032e07840608249022e058420a84551fbe08740aa8856850b0a144334059804a065c22a8fdf043a093c02c831282ab16b4258858a822f009406081170492093c597893d0d9a0552142c58d12de36ec4944155822e009412780c1032e078412486f91dae10540aa85df08aa0a3c64d828505223f7c068821d10ae0d1c6b582b50b261524597837b026e0aac24d82ef0c3a118c15989170ece253439187e0856716c435386a50cd20acc186876706f2024c17f430d91d6214c483830788961d4a159c2b312210bfe5aa822f16f50ace4b086850fb50556012824f0182065c0f08161082a11542f2854902a905862c483d310ae08a20aac0c1004a093c0cb815501a21de47ef4155822e009412780c1165e0dec0cb82490df207844978021068e08742c58593037e14dc2e585cf082a058414e8d0104e605541d28489035a0aac17782b30b622534480897110d2259c4bf843d04de163c5a442b38d5a1a9432986290cd20c8415982ff057e1f444a18dc112810bfe4b084030fb50ace48882bf120d0aae63c852309e50556189849b0c3a0bfc27381550e9614d20b0c415165e0dec1a3858b0b26125c2468161062606b46218fe30c3a14d477b81ab11da09143f08917125625c44b3826184ea081c15542458b6216cc35385c31aca18cc12b41bf804a093c0cb841507e6179208bc0c101ef00941278fff0a3d03060608025049e065c0f08221125e064412480071dae063401c800b19c2086c20a845500aa0fe42c282450b460dec49e85df06263d6c7f784970912043414e8bb504c207d40df825101ee045c59f8b2916aa17ec5ae8b7101d2182a08bc311071503de65a8ba31b6231b4678811701ed098629a81fd05c909160128221032e093c20a845507f216140f0892f031a002c670850904050306012824f032e147c1598414804b36f4012409f96fe09e4378823e808f151c26e4025832e009411583f5004a3cfc04f8a8d1c12011c6f985bb0046088c10685870b06162420a85a30bbe1c9c38b83130c3a030474283071de214d2060c5df09e236340b08c42813f009454e80478456065c023851f0e860c647ff4047832e08ac0688223041a161c2c185891c123cfc2ee871708120fd41f98fff1fd2346c28d8a8d101e011c30e84e50a6a06fc0be8cb90959011e2c385890572148c5a94025832e26a40238041004a2a34482809e804b065c012881c808f00940cb89a9197e0e24023881d151a3f5c4fc84150b46177c22a80c101a226641bb80710986177c1c4837b0e4e0c4c5458360808f00941c48197030617742048345083e3e041e285830afe089406883f31fd2346c1bb89f900ea14dc2618313048a011c13040259352065c01284cd0a3e146c28783f11fd100960cb80250a3e151435e4025832e26a42f5850f0a361294546818b0322203c1f785dd0a8a346c22a86ff060e0ae41a18f81078a10dc3c885b707e632b4012830d12761c643c783a912691e3e4f88a871476228454187a715091c6640d880d102a20445d588128a1f17746e184ab0a1e10244fc86ff0f1e363443e8c65053117ae0cb89a90a92063c685851f0a3617747c08d1b0956169c3c88dc307e61c642728471078a009418685eb012e2e4a4d4c1971e860fd40cb89a9151e3d5c0c1838906f62a744fc8f59046e0c1420a85a30bbe115403a85e50e4e14dc189826104892a760cb881d8a92342c40e4a8f8412147c28e83ef194926a61048f430b520fcc1f6858b1c023fa425289a88e2f3ddc38b8298862b0c545ba493d84b624f2546c6c100192a2e1308c8719552a2634b8ec3053126667308e72920b062c167880e813f01041fa809e90e3163c59d481d882a0d1468d85831811203e3b28b8a818303041fc46bd9a16105226ec45b0719130e30e8c450a690d8612d881c863b0c7426f84e11b390c766a284dd1a9d09866d18d9306ca3032122ca8d1516003c544423d863a0c440498d28832f37440cb41c786ee0c5a0cbc413038e2a7479f824f0bba37cc1118e09045621c42db840f0b12161c6e98fff000a002c28d8197092605847f48c43047a091430e82991df614d211ec5dd16a608f464d8298832f071c6f9824f10e23ffc28d822b1ba600dc005840f0b46088c2c385890b6e38242ee8f3f095a1b640f782450aa213940cb85551b1a0a0c7f48261086e0d6c1868a8f06c22a2451d8a8d11423af44f843159a8a0c546a441c78986071c209820b049e3be4207803d01a6168c0548f171d2a09a227acfb30a5d130e6e584c289971af448244c38826071c77c84cb098606442db84d28997071c28f851b049e12ac2d38ef9007a134a0fbc1f7037d0b8e18b8def1f6612c470341c7838e0b8c20943178a5e14c4030807085c7093c1a2841f049a160c2bf8225007a0b8c20780d30b46124c7078fe907123f5a171c5dd049e12b436c8d8d1b2239fc2a48ba8838f104c2ee82e309ea093c14c81c709960c5a0e3c5dd09ea093c14c851b081e124c7f481c689eb0a3c73f880f0a3e13d44cc480f831e203a4ccc2950516103c2db8493133217447f48e410a8a319428d84ab16a6187429a480f98ca3122171c2e308261b6612785dd053d0b8e209824f09ea17742078d8d0b4616dc1278e7f09f6060c2a4818f031a179436c851b05c6))))) (q (q (q (ReplayFast.packedGroup 6 0x125624a82a917210b863a182e11ffd17ee4e780651575135626a88ff0a86252a2f5c4d917ba110c437450d8a1a2c3c53f80f511d1170e68b843f08922542037c055129a240403788688b6f218c42886dd10a9164e4b9894512a630a437041c79fae071a06fcd6318c232ac6a68b9501be3622291c4fb07110b2e60c82ca808b01143d144d58a7a14ec47843f587ea1352290c1b91aa9147e43d844513b5146e57b80d910890abe15784d68a1f1d8c3ca44e58df20344272416199a6082c36081608a1b2c4c5878b01109e30ac51a412f8416334c628812f1fa5142666b80371fa50ebe5988c3b16c603ac64242af855e0eba1d3c071074e008218bc31700be01c4367802089ff34ec578430d861a215a27bcad316063edc57744e981063202273c0271dd913965ec840289bb0aa4460865a89ab2c4429e89d4899f0f4422780cf1271133627f86f28987201452e8a710f422262246c7a10ff511be5078447140510a628386e111223b543fd4415888229d218ccd19161210ec57342838d82034442b8547063108de11b8282881311ec469440380e224b20b0c6f901a2058403e43f785a23d1a0e4c4630aa236d207bc2c316563f1a001c0f7000603ac0e4423d88c6020209bc23d13c614e44ef4075826e01d459f43f58a8214e44ec42cf89660b3a11bc2370a721faa170c2e117e50fce29c854110f10b3e03882cf00be0c5a1f8c07300850fbe24b850c87b7040c22983d706b210ca1c5c5891b6d0d861b0838b16290f1625883a79fba0afa167c0710a52148403c82ce85630ac417d9002871714e429f8ad485ff007417f436f8a0e1bca0fbc5471d9207dc29643618a7614e456843479f1214ec29f884c8657111455e43218b1e2da218cc2cd06231cf472e430d86b2261a182c4630f090c0e62184f28603315413f84f485c739fc17142ff86b20caa179c9cf13b6265c2d28cec852f26c414b42e78b3a1a42167c4b1062e381c2ac42bf86a23b22159cc9d085d0aae07d827c852b173414a813c81db2e5468880ed19550aa6154853d0a7614e44dc42a9855227742a18ace855314fc2a089ba84fb09f42644283846e1fba122c53709e908f629e8541162908de29e85411099070e55a8187031a2a920dfc7fd02b2224a0cbc95308ce25420c0cbb3134e227a0bbc8e9161e29fc59d8a3482eb329c6c2822f1a9105561fa8ffe82a315146fd4137989603bc0768c2e822f1f6c68787e081ef2f145e18c6881870fdc3aa40c19e7e382414140ad8046030436f80230182177412780c302c6045c07b80ad031e3632056c24f022e032c79f80ac822f395c22c816304562d6412340f78046030412780c31cae1c9406280cb022e3cfc104824d03b203dc1a3851a822f008c06580c10186093c5ff8e5703de11642ee80ad1dc6174207bc4090bba16dc72b845902c604f42e8858b03b61c9c4fc849b08520f6a056c24f17fe395c0b18e09015a35ac74e8b168187008c060840f08ba093c3b78fe90c21030601180c1082a058c39284591cae104c0678f830282187c6fd8d2d1ad5030636680230826033c20a824708ba0784060846f0eaa064403940c18046104c067845d082a058c09d82470bbe07841248dfb01ee00ec1738f6b19ca35ac0b58c7d0182077c6bd40c18826033c28f863f19a60304719868f1af20cf406140f7819e11743b9871f07fe01ca018c4a302a100961248f59046d008e0cb8025049e008c3bc8030818321b415482fe80eb3ca45aa405590761f82011c025049e092406080550046062c49e4023804601540128249049e16ec49e40238046030400f8009004a093c0cb851f03162d02011c0550182083400d8025049e09240cb807501ee062c1108171004633841348a9b021903de0128249003600240f0824f09aa24f203ac025049e030428f818b1ffd01661378eec80ab030402c818b00aa3394012824f0d9901560cb8059004a092412780c10316147c20a845500aa0dec189849704420fe418085e519c205c40ba818700363b5c1798a190b6201d41b78ec880eb0c4c0048f5b00ea189c0b982b3047a2ca40468b7080b3065c01280c1003e00243ac83f5004a093c20a85a301ee009412780c10012078400d84d5032e007c3ac81bf082a092408b8059092e007c182837b00363b5c1798549143216c47f0801f060a006c76b813702aa06f4159823d1652023c5c3411781ee0094060800903c2006c26a8197003e1d640df83ed04923b5c106811702ee13a41898fe1004a093c1bd82490a92055609b81c311f623ac3e488f511e2036415f8cb4822f065c060820d01ee009400481e1003613542578f250b26007c3ac8181032e009412480c1049e0fb40df83f3036e06ac29b837b003606f429388ed173e09144b8892b12fe245c438886881830094127824901820aac49e40c1822e030402082ab02aa15240c942b594fa21345198fbb15fd045e0cb802504921be476b80c1022e093c155837b057607841fa81550452334c60982cf00160bfc6ec82b485ff161c2c1886d18ae2a5c18142cf83c208a46098cd304921be476b82bb049e3b9c43682b585e60acc50c85b085671ab432986a70d1214dc2a488ed056613dc4328dcd13010ace4bd897d128e0e9c4b042ab8182065c01282cf05c2078442b8759099e0556012824f032e10541f885e4822f) (q (ReplayFast.packedGroup 6 0x1a9c330856d02c205dc776826b035e1b344f68a6901b20f246a9804b0176118c157802e835f11647048cd30bca02ec5ce8aad09fe16040818de90a4e3da20b0ce810d4e19840bb85af004627d46698eed017609bc467407f80fe05dc0568a8d184e16bc0118cd3041616bc2d6816109ca06f4189407f82ee16bc7b081af0b2a05dc2c983050552073474086ad0bda1a9c2c685b51f221b743bc87611c12334c05d807f127e255c662895880ff082c74086a7174219d403f8943051236ca2dac8f10dc223ca182c1771d021ab42f6897b128e33144be41af82ee0aa474086a70d5a17b40d785bf060a2e844a585b712910c164ab85b712b101fe74086a7174216d44a5894312920c1403f45bf92f625f42dbc7850d36316a0d7ce810d521a9c0bb82a9151a16bc2c680230346334c77680bb12622a440d78ac90ae3216480988f0835f228c431402f88b2058c74086a70c66177c0bb8229048e04ec2c481af005e365403a87eb0fe6313c402456d82ee0aa228dc1fd0539143602e80610861133e5ec83d1148512a62a88f2c894f150c776414b9ad22dfc766814a85c30b847de449588ba001c066804288f7058c22c87028297052c11f419b833613d2209c9770886252a204c2751e190da612b8d6485e722c44578dc7116500ee66b803b1fa5028e1a987b520060e5c05142e1866a3dc2157c3390d0508c62c384a709522aa20d7c20f02c6363410e813b1c663bd4041820302d505de7ff80ad066a16ea06ac0ad05a63ffa037c5951d0216cc35382311762409a01fc4d51dd9008e037803f035e008c0c08aed2056035435b8667055e161c2c4818115da40ac06a86b70cce172431b85f11b7205dc1b4869104ea095c7388e670d8606ac07984630aa210bc2e7852e855f227c5318a6d084e202a0d7c03f00de02b4203902b030206bc2c7884f146a2c0453f847b0a1906be5f2869d0d6e19e41578177035e102450e87f7186a28ba157c89f101629b461a8a7a846323ec2a1894680df00fc037823082ab24944b08c6f12e501be24a803f8046083c1068fff05c21b942094023804601bc114803f05e501be0118229046200fe7ff803f0b763c5c28885ac80471be4037822902aa0abc069802305e740ac57680d5030218e433182f286d320bc56d8c0114290bce434896712b6109c3f040239982008a157c155045201bc06980ad147e08c60d182a911da2fe20aac229046205542b6892b20560604267834310222f9420482af06d209d45fd82f288131f1c204888c86d30abc0d786590d3a163c5898ad106d22c52157ca39141228d43fb8a2f0b1e1dd2118c2af0ada0604815892b02ef1d640bb88e911ba223446988bb0b1e09d470a41779b7205dc2c7869d0c5208c450e8ab1144d08c610382750c46146c118417782ee28d4587875f0ae209d407a86348adb0abc24ac0ad11da0aa45fc84071545100e3de88951b82225a157c06f015a15b4111406f845216b41578403092a3de476b85b70a323d8403745b78b2a3d842d886a70552068c2df8fd50b6d12562d682af045200fc201c0d108050abe1148f79055e23ac76b84949207234c5368259143923ae11480d10b5a01c479242af8b5a0abc05688e785ae3ffa24ac5191ec201bc7b0859509290ade0628209030e004c59982b70469131e31f84c718292286067845d0c7e131c1f8cfd7008600e41f8489991f2110447942af8a8a1294157404b8b32012a01fc4a5007e3ffa43ec54900e2017c7ca48798e861cbc7ff416d9cb605b2438c869129a0194480486d8fbe0ea43e848658a12334a42ac34d0111183e4b789650c1e25da189c20b04d233fc63b425b88ea3fbc189834104b521167f58cae9077114c0808fb0905b2eec067871f05b20b245f8802086df24a448e892512460dbc48d47739b2a3ec476b417f80e605fc3b941d9807207622bac9530aea251240eca0d0dc22802266c4cd12211dce01c877290373f5c37c4815936a26cc66387e290272f3449144f794322bac27b8a128b7f3bfc2df4811880e02b23b7c8ff04d60e623b0c9e5120624942cd880c898f1d843b78a930436131a406c91d12463dec48d461d8c3a1d8c4be45979226243c48885970a72338a3fdc6a710b6408c4aa47a78f1e23042d98fd50e9622e446386f311cd1e567408eed0d4e09b438b887f1742221a3c8ca79113a1e6c404478f94f2294c53e86f314c11de6431886110b61bcc42c476788ae24a448a886712fa09b430e8c32873326044bb839912b106260c78d210a3a06223b1c53b202d1d663ac88dd087a22ea3acc44b087e2b123abca570aea29223aac5111ee51d2e53c826d11c51cf6533826d11990d9e16183668e4f2bcc414882d0dc22132391c53d0a7223ea38ccdcf12211a4650e888d084e1fda2dfc691124906960d285bf1ee91336484890f120e13344894717941e22048118a128e2b14fc55946cf8b0a14b2366c80517421fea0dfca4714c2296c0df87a28d7b1d5c1c3469fa04a3ffa305c9090dc2241a27bc6610b1a13dc570860b15b11a4648e8927123e187438a891a8c23194c2c685b10d4e18441e586e10d3e127c528461194be184452b46858a7e14e4503465394b21b8452546279942088c0c3880e8237046c3ff8a490a2e29aa30fc8011496225c28b8a728c3b14fc80b4611879a349a305c49f180d) (ReplayFast.packedGroup 6 0x19a4409423b8b2a08ec0e8c17706dd00b604080ad0b5e00b4633841080ff00740628c2280c72564370894a805b00042a4802d1f2a079c297803717cd00b60bb80010102018c2fc8f3f03fe21942a48e810d4e18cc05681ab00be06bc03f86f904e20c142ca825b1c9e3a0435685ed0d4e19cc34482eb2046074413b834305ee0bcc1b29021005a235428585770841074674086ad0bda2c742a981d120422382175ceed04b63a0435786790d4a19a435685ed0d4e19cc1838277050a0d0c81082ea860f3a0435685ed163a154c0e8902114ed096e74086a51bae1a9c2c684571dda1d2c0aa8f411116102446d415594e6119c3c8407f9d021a9c31981af0b2a23043d38e4f00fe408c1d683b3116501fe2ca8e4f11823bb46458757079210a2031c00110ca17e404085491d021a9c31980ad1e7e16540bb85af09da2f5c0f18063035607cc0d781550df2096c138807f194221f4296834305ee0c162e3836913f90bde74086af0cf21a9433486a70ce6191477682f720460bcc5a788d50e7a22146e087c285ef0a145a782eb8c3e046c179428594de1cf44f58dc1100509c6227830d062e0b647ef425b82ee1d9a0aac17711821e9c1b790230ef1020600085491d021ab42f68f3f0b2a09746fe87f910ca02042a88ddb04e605540ff8b1d02c208ee317860a82c316545398a61113a1e8440441558a92177c763829c810300042a487f91bfa02b479f81770b5e17e40aa8c9b0102000479f85af02ee05540ff85490bca10dc6fe88650ff2097474086a70c6616340f381ab02c206bc11e81d104ee0d0c11d90230f2a1efc7dd88ae84773a0435286690b2a279c3298403091a08ea11ec8b91e82294a0e8ce810d4e1654699855314a2408c45b41af8b8a1a1429c82572035058600085490bf23cfc2d7817702aa179421b8dfd10ca1fe412e8e810d4a19a4353859502c2363c0d7827706861b840e8823b20461c5c45e8fbb0f8108ee74086a70ce6165452b8cf71b8a194a0e8c72714262b846e08ad8835f05dc17581ff0b5e14640d78e8f04b506be29f86890a5a12740168c1b1c9e0a120b0cf3f193610dc3fc8177045208142c185870a5a11d427c86a70dc218443fd84f682ab17e46fe85490ff202b479f84ed03c607cc040c07f1fc208a203fc23b0b06161c107852d08ea2d0c79b84f90a320d02025c00102ee012c013807f1bfa2dac3528dd7025e0554488407f804e1654000817710ca01fc12e8bdb056a24943b1808080ff05dc4a3817713ea0004432859500fe14ec49280819faa218a03fc0270569012e79f8177128e05dc025800100fe04bc74086af0cf21a946eb86ad0bda18744928973010205844f9868a82c328cc2048b0c8103152415a90211fa21a2c0ff855108c613b42fc8e1300ce0c5a03fc86502ee187404081771249012e0258177128d012e0568407000237f400081770096152443287f900fe02063a6886280ff1654261404b8a7614dc6fd85370ff2171474086a70c6605dc519886514fa33647384023888e0b0c75a86e080033cfc0bb85af00461cfc1bd82a9005e0004283894b0b2a012c4ac8c271522219c2258bdc8097141c22382c317ba1e7413580bb19a624a2000c17700461cfc2d7837b005e0aa42ca8001184e101c5ed8bdd04de218a000c59502ee008c03f873f005e0aa4025871d17ba2dac135826f12aa25cc492886304162e0c155896b08a60002025c5950e7e05dc4a38955088e2f745b5826b04de1a9c49288630cc206ba017c8fb0a0e23fa011c07f005e02b40258a8d184e16bc01180810b2a163474086a702c215040e88f9110b23a04353858d0a823e4466980bb08863bb43dc8b1f10ba056c5b041d1928a0c1c43041619d021abc33c8a8d0b5e02b4613802311f205843f1886f186a26ca0b0ce810d4a19a412880ad0616136c29f85eb022e1eec435887304e20364234864f080210141e782f6822f3a043578679022e11a461a868b0fdd045e3f28517139902062ca81770b1a16c435386af0cf2020408b8161200e218a0b0c825116a30d455b411797b62b1c4e184a6810327543f58877186a272a025c02f022e07340bb82a90b2a3a04037804b0d4e1abc13581610cf2203466981d1127e254c4ac868b08c602040cb41d1817619840e68d3b09720b0c4a04117805e07340bb8973128e255447d871900de1abc135826f0cf2249443181170cea1a2c11e896a80033f3408180010565045e74086a70cc205dc66980bb1a762bfa017c0ad080e05dc2ca8e810d4a19a4017804b02c2045c49f89070fa225046e083c91f7603644a1891b047a100208bc17702c23a0435286690c521a9c34485950552074436e8117002213042bc82c312121f4c48e894f1b82330c819895083a3111c21e89090fa625444a78fbb1dfe3e2c71b8080822f05dc0b08e810d4a19a435386450d121654154806f03a2072c08b82c312b20eb472741178b5e00b41b58577074a1a0c23181170dc2242470f894e82c33a043538595034601bc3a989310dc22162025c8f10d6223ca017c17711f63a042b686a50cd205dc0178a0f1056012c56b8dc11f762b7452e87f91f16040c7e6827307de18ea025c8c313ea3bb2017c56d151a05dc0b0802f1542111c23787f9104a2adc6398fbb0792293c0258fcd0206118c1f78682805f01fc0568a8d1d02))) (q (q (ReplayFast.packedGroup 6 0x23e412d87b50aa20edc4ce8aaf01450c162d18e810d5e19e4353868910c2096c3da8551076e217212dc25b01590bce3db855104b214b41e58343016a082c5e442858796216a138c1b9042a151c12b86250ea215440358b7918c509663db84a90ded028e22885470145095e310811d98be1daa08dc11b015a047411e8011126606ae1a9854707a20b443478f55029e0d2a08ec0ad023600442a38e810d4e2ec47768539023a06ac4bb825904e20554360825684e33a043528dd704ea3c344b742598a7212d41f989d308ce1e6c11b42578372186413984170ed506ae77685390355047677685390022095c12c804f12ee3bb429c8e810d5e19e435386891252047402c404f837218641f0804e84b3004474086af0cf21a9c3448a2d04b2096e0f3811c84b31ed42a883b7143504761a98585093a161c1b6811d04520aec46f42579dda14e474086a7176223fa051c0a318861ed20f3c585096212cc08e81e705aa27ea11ecae5088a307a11dc23b087210fc471423b9612111446d41bf84b224a20d5ca25111628b4233879b0fe906564e8899f18de271a08dc5a30021045e1e880818f6a2fac2a88e2a80b33a0435386330c5e095c2a881ab1c8d004625a8011060a01640008183037e17145cc85c7096a061c00880810b1e16547408de70d4e1a9435786890ce6375c33c84c1032a0aec1b58fa30476045c176836f1e82046a08bc58f096a020400881bf1d021a9c02c8001030617142ca8de70d4a375c0ca823b0b8e08f42bb81171e8210a452341179d021a943348577022d08ee2e385c511663d0452641bf896a000402c81870306004404081bf1ea208ec46082db0b2a3a0422b8de70d4a37946eb82bb032a0bb4195836e837f12d430e4059896a004418284b50022020402c41178f7e21fc5dc88ae80b3216455188f120520162008c0ad0022141c04085af0002045c0c68f6112ee1d9c13886210efa259208bc0110a0e2a440408aa30a7e2fe2008c117010206fc00081830a7e3a04353868909820aec35786790d4a19a46eb86730b2a004424e81871732065412d844b0e9a3bb438d82ed050a046e08d861e84b73a0435786790d4a19a46eb85950002061c1868fa305da096c1ad8d6705e638121adc3a90d1622a423488ca85e70bcc39e82851f761f0a186cc39021a0bb61868ce085d711a434541bf8a7e020400081831d021a9c34484c105861a946eb85950022045c0ca8e810d5e19e442d874d037d06562a4820b0c4206e438641178a7e020474086af0cf20bac6b38eed05da082c1ad819504de045a0caca91032a217a1adc6a50cd20d6c13787e9132227246e089d086b723546d688cc85db14fc6b38cfc85d702042ca82ed0002060c29f8e810d4e1a2426080810b2a004416182eb17a20ddc22783d118221a946eb88ed0c2e2a6c1398bef0b961bfc3c442eb9d021a9c2c6893109b90436470888911b2102444d408181020c140568407010200040c1835b05d616546f38e81093a1a9c2ca85df0b1a15242e887f9086e04341b78f4114961234523436f9d021a946eb887f1162224413a8e2f08d622ba1b5c8b71e8229421adc2eb010214dc29c87f911721654561825d15661e8441442eb902202042c68e810d520bac2e3857117350bae00081830552068c7a840818b5e0bac2838f6109560d6c2a480810ff204321adc50710ce112c59b853f152230ca175c0ad080e00040c1853f05d6166c2d886a70d1213041ad8f5105861a943348011093a24c42a487f906d6043610581b918a200b467f801d02190dae1b5826d14c21ff452c8dc10ead0dae3e088931f7622f21b4c8c504da297a1adc0ad080e068a175c0ad0a7e00040c1835b1ea20da412e82ea85ef3be47c9820b1aa90bae0c685490a7e060c2ca8e8100221a9c35286891bae130416182f703721c341754369815a060c52085951bca0b0c203898b04de22021adc4070a090c5e6a88c910d0d0afe10b82be8017002c016430785860f9a182c50712950bde2e3871713d10bce442826d13d50bb629f88c90b650bae0c78ea6857f12cc1764271841222b2082c007020906be2a281ae847710e4582421589620afa109c59f07f907fe2c78e4c801f14e4007410580ee04120b4cbbb02d106b628681ac83cf11cc02741af810e3432025c213042900ee0dc8cd700761424003800b19c200b42c38b6f18a100b674b8c5f06b50006000804b015a00b428381af18ce37f40f1c95903a325dc4528964835f05dc2838f3f10ca1d9c040c5490b1a1fe459b861d10ce24a459d896e80ff3c0423c402d80963a0435685ed015a3cfc2ca800102ee02040168551035e319c097807f03fe2c743c7862f103a284c3798a0680ff00042a4804b035e04bc0568c67005a15446ed82730646118c0408f3f09da2f5c0f18067036e01fc0f38c4302ba0a742e681ad03a218bc72541e782ee0dbc31784cc835f00b42a880810002152474086ad0bda3cfc2ca817710ca08ec0ff8201163a06bc7ca81e7001600dc114822b0b0e0a4427a85330aaa0d6c22787a70f1e18bc34241af8aa20c8c2318e810d4e18cc2ca81ab0a5606bc3d3868f04b508ee43285510646118c6ed85491d021a9c31986a502ee078c0d5852b035e08ec347825b04e218bc4fe8eed2046094c44285d5110509c674085510a560c8c231868f0d4a) (ReplayFast.packedGroup 6 0x75c0da86bc80cf019c24a406f88b60854166835103ae0e32031c0710f69016617488171a7d00a622f80690f15008e0b085850235004e2a3845f1e1608d41a881c28007004400185a31bfa008c00040038006141c00884b50fbe2cdc4bb8b6b0d4e1a9434486610cd2004c000861d1296104c0c1802912b2033c25f8bb912c900a616183df192d004e0018507015a004422f86a100262bec06780a3052604ec079860e8027141c0f140038022000c6fe80130002000c0c68187030602b40088cbb15f62eec22e80cf0e5231c415d85951bca16c435386a50d12375c608853f04a5000e00980010022000c011c45902c60ffc2ef8d8d044201cc1234003802612d415480010306004405687691d02127435386a50d5e1a24334867909820aec0118afb019e3c4410d8ce111421dec001845d019e12d42d7800108e202b457d821b114221141548183173201641498713051e04ac2ff852504e2146454c87a51dda35f40e78c1c800700043bd8011019e338422e8845096a1dcc0568afb04360aa40c18b99020a00a402c81571d5a0a4c389812b0f4617fc29387e913ae14943a4800280b3033c22e817f028100a608689b68047004c0008183096a0aa43b4857300523a043538661004612d40e6806300de15d445289408053004c74086af0cf2254c4ac894f05d624fa009c0110b5e004c35a80ad0822117c5dd80cf16c9004e2d184b50022117c0568e810d4e1a9431986730cd2151c350801315f6033c16880a318ce1afc149830f02d2072409d83c70b0a071c1bb80f30aa214cc1a180290646204c7758e4a80530c8c6ed80810c8609d44d04013951a004405a854100b20aac00981550022046c7408029041615040ca839912ee2e0c4b741958a8206544ba81978aa6096a0cac5410b2a19d4671896d1732154c0e54013893a12c4259876900263ea2014c54112b2255c01487090f0a0aec1d28e19032d016605a81950956079c2558e810d4e0a1436e826b0882016448742859246095e452891e83cf242448e826b00b1065605a8541032a095c74086a7096a079c36e826b088225d47a6859683cf15042ca892712462e642a98ce30397072c69941958a82095c484891d1e9a255a05ace810d5e19e405a88f311f202b400884410cea23dc0f3811a816b3a043528dd7050a0ac405a8991114a263205ac2750e8a02d40ca86431b5d0ac64d088a513390a164e0898b13361d1413a8467016a26fa138c4f9065a13c212bc76f1251094e5038acb1572355c1db8c6f04e6154460b8a528433151c1a6839718d5078617e82b08393033469f41bf8e5201f20aacc4302a906ae1a6876a82c30d4c6f441558a8e391c29681bb10a9046e22f83530f6a3dbc55783e481fb151c1a987b501fa310c80140fd88be0d4c07e843081331abc33c86ad0bda0262086c815131104163f7899513a637044e6402f805e1dc2073cd9501ce086413240b59bb607241bc40a3880e06aa040c9910dee263a017c1bd0f5d004600885af096a020439f8507015a168c2ca8b3710ce3d844bb84ab088a38a43538753005e028c12981bf12dd028e255804f016a0d4c1a78bbf1ab606dc01081051885020674086a51bae1a9c33086890022046c2e285a3015a028c040810d04da095c0aa849d0b0e12c425984ab0976060c111822903c202ec42b852102c224843db8ba70aa60da20aac2570236043413680110b8a168c05680a30102151c74086a51bae1a9c33981550db6094c138846704b21e6c1e687fe84e3151c36d825304da3a04357867914ca30d4400415584ae046c086826d002217142d180ad0146020474086a51bae30e4129815512421edc23385530f36201a12bc11b021a09b400885c50b4602b405180811d021a9c3448257093a161c25d81830452148449142578236043413680110b8a168c05680a30102171c2a38e810d4e19cc12b86db04a629bc53c825b0aa209dc1a18b4d0e79096e74086ad0bda15a404e8c6284af168c61c892304a7082c12b410d8022046c2e285a3015a028c0408e810d4a375c35386610d12096c086849d0b0e12c425984ab0976217c0c187b7044608a40f080bb10ae2e9c46385531189043612d8011023617142d180ad014602042a38e810d4a375c3538673021a094c36d827084a716543db846704b215442ec83cd04ee30b41a1842504a62252138ce810d4a375c46d888304e2225c63788ca821b00442a3859510be1edc23385510bb214b43128343021a10942a982531139096e00885a310c1020674086a70d120d4c2288ccf009e0d3c05a87650102161424e89391d1612ea040cd5b010206dc3d440b580d60b5437e40a38022168c08d85c70a8e3a0435786790d4a375c3538673151a028c05a826f04da096c14284ab05be119c12c879b079a1f9216fc7e7186a271a142c0111d02046c2e380a30b462a3405a826f04da096c3528dd711ee1edc233879b0fda154c3f7425b8b4627444d0820b1b5a272205ac0110a8e3a043528dd70d4e19cc43080b50956217c12c83cd10b902d62e385c50d4a375c35386730cc21a24354801110be1edc2338551057a096c24e8587096612ec0c182290176215c5d38285178202d212dc7b70aa20af42a385af04b20bcc1e382df1c45028e54680110b46046c2e38e810d5e19e4353868906a61144182826f04da)) (q (ReplayFast.packedGroup 6 0x36002805716ea0be40314005839633ec002802b01621c2a002c057192635140028d470056313400680530066037479d4033805631340198c93014200146a38d45054e0034185831500b6352c02686e30bf9014e5ba8c931a8a0fec6a5806303962ef467d40338056313464980a1000a351c6a281cb19f600340198d49011e350c1b18bf500a61a540f48bbd1a9503763268e0b01b9023e0198d4906ba072c67d8331054100ce0028d4706be00ca02dc39517bd01464778470800b016c02883711a9200140474051800a33ec0da8005039a33ea002c05117ea00141c8837103cd00160028d4883d301341fd86030ca20df20f3c497078107361c8809316ea0cec1df41618caa0a920a2c0d3007a382208fc00d0f9d02ce08f8202811f026c67d402b811e3524747802a811f38d45ba808f011602cc5fa408f9c6a2dd40498cfa801b003402dcbf500a3014402bc005039900360e58cfb02c204d40988c4d03d22dd40758c9303ce00146a480571a96051402d808f16420a2c0068d4e811f07a40478b7483d300140298d4883cf072c67d8005092e35220b0c0051a92072c67d8eaf1d562dd40028d49039633ec0a28c9301d63134059c2f1011f025469e4057828a3a64059816108e100160028eab005501460458b74800b0014019cd43006a00ae04b8b74800b0014185831b00ae2dd2002c00516ea022c5fa400597ea37dc0028007006634bc3a08d4d096e015c015808f1a7900ae02883650056072c67d82ef05461aec162831d0c8e1e1c3248d4b178e0fec3858c92839b2fdc6a441cb81262dd402b833b036b026c6a441018652018e04b8d4880a30cbc6a2400d8ba63502004c1cd001a0022020c35300a100360068b23015900360318009801a10dc0f38ccf126601040e08023020200241d38f3e80c724cc0f380410382008c0da85af06a6014434f400d836a000c602893303ce01040e08023001a072c49981e7008207040118062839724cc0f38023079e0f92031c5510202002403141b58396073436f893280b33e4c172400980b2002207ec5dd0d31010649981cd0592226411881e900822b8c3bf82491d96060c2ca83191bca0aec0094041926607a40e6889900da153c21b835302021bf469a8ccf036a0e5c3ae82351ab6400c07e81b7008216f20f4c1cd113224cc21b83e706a634d466781b5072e01b437e81010a9e1d7411a8d5b036e03f402083df058e02b207ec54f06a632dc69a806d03d20a5439980fc846b161c2bf84b30a522ccc36b41b586a6153c3da85310b0a06d411a8f5487cf24cc0e6889904620b2457180030efd0f9620a8a5c874f0e9c0b88fda85930b2444c43e1849e144c05642c9839a0b240f343df8f5239f4010410182020f647aa43cf8b42171c13a85d7154e1b1a1e1c72f02ed0eb63d48a42846b117c69a8733085908c6118806100f61c9469a823505a60f0a118c54d031e08c426b839985a602b21c6cf6106410e1e22e80cf0e3d0ac62a681b90561092e2d08275083502f623284390d6e02f433b81571ab9038612585a9015a144c20580e084ef25cc4b0846912fa0e1c43187db1c7a19f433f867b0cc219cc3548dd7084e2d1c66589550aa225ec2a482770686371c4b5844f07190e1e4be897312c20e1c33e867f0cf619cc3548dd7168e332c2a8897b0a9209dc1a18dc712d6114c1c6cfe91baa25fa1c3c97d12e62584234859f070e1a2c4bf8947071a2d1c665855112f62efc1a1835312d60f34332855f16b50e364bf89610bea1b221c3c97d12e6258423486df0d16251a16fc469167a2d1a160c395058109e635c8f9c84231064238409f9ad206f4108827905be027a13cc5ab0e1d052e13c824902950dee74f879e813f092404f437998921b9c23a8f7c86df013c673436d831e05da117cbcb045e2fd21b5c15709590d6e5c78b93083a2d5a1a7cfeb06ed06be3aa80ac80a301440d78e7686970b4c7ff84a51646152c80180510dce0ed410c86ed070d0966234844107922d1c6df86c70d96198433c8ca31a75077e16b8a92807300e40ef819283f71a9c35286731bae09620cdcecd033607ea199c32707110cae3dc84490fa50c3648780d912bd0c166238b6d01d6323217ec7ab18a50bce1cb855885d30cdc638410d8b02043216fcecd1dde098a16cc1650535079614581e485ab145412642cd93fe30f42ae8bb68593114437d42b3930a14f448042b1894a13d2147c2bb19e50a16234825b890234c43d8425382de07ea121c4b10bee1482082c5ab0209090611f8e6b0535089e434826d125508563f0897910d230d44b341f78b1e28f20a5c14b0b5622aa0e5c9790882256a070c20901c238e40e581871d95079e0f38953087625a20f3c4391ab1078e2ce859f12c5075e234859f16e6183473341cf9fb60aa2070c209018a073c1138fd716ee1a5c75b824301060382062c2091d9638e406580c51d622dda0e7cff30397072c777856516ed072e12182411f7e186a0e4c7d105861f4a0e3c9db0fe2056443d40cd88ba033462c8f64832b0d34635417f819a0b647b2416986aa0b2468a41618de20aca02cc2d500d21bf2004c3c50a8e0d4c004806903ee1bf4199858500b2123c5f54155850226ba08dc833087220c2086c5850b123b7a082cb85014e2dda05ac2c7002501be0c3806f101d0206163821506a2) (ReplayFast.packedGroup 6 0x2d409180f703a21f6c056824f07c22bec3ea87dd164e1f4a05ac1d10fb6048c29c80b50b1e1f842838e810d4e07dc32d87d9088e20443e940f781ee0cac05a81d10fb6163c0918539039207fc3ec824f0bba075c3ea41c983a21f6c29c80f7065602d40e487e083ff048c07b832b03c607a43f041e383a21f6c29c80b50393141c77640f780b602b205ac0ad016a016c3e940b5816a07443ed80f70fba13f409140f7816a03dc1f087e081ef07443ed8507024502d60e887db01ee1f842ca8d0701ee1f840e887db000602d43e4826b013e1f3205ac0f70fc207443ed8003015a1b440e487cd04da1ee412480b50385072607b87e103a2044c3ed40f787ba17140e887db0bba03841f0824f0faa1f2c3ee81e30792127c07b87cd04d609b410387c90f7207fc6f581c881ef07443ed849f07923be405d8d2b01ee1f642d187d083a308d40e8836d0f9209bc0a887b8846b02b43ea82350fc2074409182bd0fa214ec39084070fa50af638381d0846b07a40e8c1d1046a0af428a840e857b08d40e882bd1abe103a162c18f0b750af609187d910da08d400481d10faa103c14282df0fba15441c483270f5908d60e8840b015907ee1e281b283a302b43ea87e10fb2016c00481d105a6148c2cc85b10d5e19e43c984691d7107463f0805b0b3207ec15d8bad03a107ee3f087d10fb2166429185b10d5e19e4175812283a31f4c0048e108247048c4c281d1015a24543ef81fb081625620e8c123130a055605682d501c1048e2d781d103961a9c330896502aa25dc7a180bb0dd22564453812283a30744056800312fa06940ef8595046a16c20e8c95902aa0742058cf03016105a61e98168854b111c18342a388ba20b2150c3d705fd0a5625786088507155475d427185b60022131c53b2041078625881e081ef111c07b423389560b3a118c6c1157d048e09187de82ab07a44c2823102c6177c056840712b21f7c4b283c91baa1a943348233004e09247a18f3f02aa2ffc756861b04e603b42f98463055d08ce2ca873b122a000c06c8fbb1b8225f4200892912de05dc23185b9175d08c63ef81e90247261443385950246256405f84490f4208cc5b5896f0d4e19841f482bb046225f43a982c311fe0dbc4a54123930a219c131897d0022072c357867912ca30d4091897684c7261411a8dd512c908d61b688ff02ee062c0c8858d10ce1cec35480dd1296152c16e8311036508ce2ca8867017e11243d08b6b12de1a9c33083e9057608c44be8f43002108c6433844906da148c548856f1fee1352091c98512ca219c09180ac83f71644056824f12ca0f2406c85a5046608c44b78dc1174e19bc05d81fb044a08142be42338792197c334840108d210344bb423192ca177421388670eba08c42a2897c84633edc2a3894a83f707ec24e843b12ca370433586611a761774056824f07c202ec1158225130216242c1849f0b8214544be41fb8d5e373c4c241e9881a02b20f3c0bb2011066635685ed0332027462d41cb804e3a020dac75d09d6040c293826683670b7422d8729126d05be0678282821b3d5c79f82490e5205bc08640dd84de03720cfcd050d121a4c29c85530d0202742b541998aa61404631411f8bf6234a04cca6d101603644f7406b99b6331a02dc05b08161f8202dc05b107216640358099109a06940ef87c508d211145db809b16710266089805b0132047c426409983be026208fc0990237229c001409980b6202441c806b0f8a09b404c884d0022009c74084d90d4e0d1c33982d118ea3cac421409980b620243e2806b1072166437782d7034a16c435386731e56210c0bb818b05d901ae02d84071091016e20387d900d60b5c2ca81b30b621a946eb80990712144408d84a5187a332c2a888270f6a016c420411b880e207c41b80a31a3a1e12035c595036616c435786790132101c035881f0146347408d848301362eda035c1b500d6028c0cc800280d716540d985b10d4a375c73c8273187a15446658469036a02642038471033e047c0358840833f047c410406b8bc212ac22d82bd0a8e000c2d58271033e24640e58339071e01ac4d541cb8b56369c277823305de162c1e38380836b16540d985b10d4a375c35386730132209441a8c3d199615444258bbf01460d0c5a841b3813216542808507034a20944258547014612ac41f8e2903f60f3441a41a585ae148a04cc59508860ea40d280990a0e27dc41a41a58a760ea4384844305ae148c5db84691cb220da0ccc40703960664411853b013e200c01381b48333072c20380271d021abc33c86a51bae069440f8ccb104e06cc0cc81cd85ae39620d2c1a50397101c013883910522124221846907562eda0d9c09f080e009c25a8347039606cc41488090e9a229c3e241cb813e009c4118803036b1d3445387c28367009c74086a51bae069440f8ccb104e047c2d584ab1042082449641a5804e026604c8e808333211c41a882505d6213208fc3b31489044e04f800282033b4c355829c81bb112c2a1863881b70c7406d40b18ed6098a050c00f1425023e216811280c70f2c0fd405b8b320b742918a4516b60e941a18e1a80af3ebc27181990c9d014e5c68b96809b069400240338b9606cc65e400d9a3e3622002c00d00ae2dd40808004801b015c5ba8005039633ec0068d43023e0c6c6a483931d41)))) (q (q (ReplayFast.packedGroup 6 0x19b4365867f046a17620e4c469039207342a98a2515c22bd471041cd9446389c56f41c98aa2075c00941bd802620f4418884310420ea414282df108215440eb40e18026103400980e1049e02d44ae890d032f004c2ee847101b206f40cb41999cf2348c7db40138392073424f8971000606640e586a70d12009c25a8f3f03062e6425e85410576274c124814b00263f020e6c9710392000c25a814b12da03144b881c9000616ac39680270b2a052c4538f431e7e0adc4a886e1128503162d5824901890726056814b12d607240ef8950839325ac4b8814b02a225a4452895c83373edc6918c6e832b0ed40ca41478aa2154c0a34197964a32a20a5c14b07c2065c0a580ad0336093c2ee81230816103400481c90cfa073446c8841160e1e9471e41cd8a72163c2ce84fd058d065e0cb896a837b38944b4414b829625c20cbc14b12e202b46af80ad0816177420684610e21052e0cb814b0379065e0e6823c8297065c04081970336139c0a581cd9022170a0cbc36d032d052e1b6814b032f00444b5414b86da052c2c681cb0d4e065c53888d7059602047a04197804e0db42d7819b0102139c11d80090332092403380198a923b9400c40678a32019a0a5c197029600420dec1970022072c353819b03922ec44e94197824602b44b5836d11ee14f40de896d0a02065a0dec19b039a25442e18b3512b9066e0cd896b037a08044b841bd837a066c17b8249002108060de819b049e0bda0dec85f04da24820cdc19b06da06f443a826d133d06f6135826f112d066e42f8df104de23da040c5371e7e063c0708f43010203242088de10c39020629b80a71e7e061c14080ad1dca3d5c0108081031e1872053c09f1dca3cfc0c382491e863d5c0de824d033608fc14b80a704020b8a126c55b00e106f67a18f57041212ac2d5858b179e0b720adc4b3003606f410b81ff1ab62dba04ec09d02b61212110c5531465087e1e58467051e121a0ffc217199107b6505898b202622020eac1f10a35074e44381ff1442404a0d6c07700f611e20b6c16d0931066629c81990395012e0568249009502ae1d186b2809706b428884a3052a16ac2a287430712012c37280ab044906b62888332828f3e144c141359d5a37ca06fc3510695013612783e1009902362ee8345083e09342bf808d01be0a6c1398135015a10347568f71024602d413b84fd028d04d60f485dd049a2c9406f829b04e60a7c046841f026a06160a380b4826b07b400284df024602d427e900d035a09da06fc08d068a15fc126841f0bba04d414c812304e6037c05a814709fa09dc056854d09a206b419880ec828f244c4b1897501b2179c234857b1add04d620f83451bda076c2bf820103a613d2076c0ed1aee159c6d240ed8abe15846b840df881a0614281408d811a04d406f828b028e35d40b2809d092e368a06fc21f0bba107c12680ed03f2023459282990c02075406f4135843e177404681351f69087e0768b9501163032076ceab17ee30340488da2811b34440768eab011a3032076c24d0bba2c9407680b4835b1b140fe82b11b2105a66d384e11b3103d64a98aab07522b82061c72502c6177c05682ab07721dac3d9829c80a3106402884071615014620c8051080e11c2028c05101ea33ac58c802b04920a4c14383b119de09d451a8a1d141214fc6e4405181ea02d4675826d087e045466681590492101c3ad8a2f079a09d431a402b8e8601441f6802a80a30b5c0618191031631c42e78f1f0e52014410d82490b5a12942c5405183be348416b840719c211c4585818b03221ca41878b8110e2302a015c40700562c2c0158463089e10b41ac82d7019221e2015c0c905ae21e4064802b01a21ae416b8407089e03440b4835905720bec0284169803e113c0d6402b85ae034435c8879039a239c20384710442087c2c589830b5a15140b4819b03c2400c0158d9909c636a42ac8f8d09d10bbe3c689828433151c1a682190a5906de41d816787b61cba08bc5450ff104162b1812280cf11c43d28da6802b005400e86271fad00b62c283d507a20f4c0db802d00ce008202bc003004e08b42ca81170a82070425a82ef1e7e02b47a182491eae08240c18f5903260c2c5cc8de7020a00140b388d111c215dc25083b708d2015c1c042ef8006229c00181c1096a3cfc7a182491eae060c7ac83771ad202ec1048027001215042ca81cb1dda379c5cc86a704d615dc33083e3020a297a08bc1150022045c175c1831e7d045e08a81c1096a0bac008802704de15047a880011d021a9c34484bb093a0024013811704790bae13785410022009c7a88b9913f23a0422285410d4e1a2425d849d001208f44ba8bd1099d0b765fe8d8f1bf10b6e13f8382858f154c16342cf8a1e0c120dbc01f0a9212cc0db405f80be0b3a0dbc1b7059f14bc80e8532859b273c00189ca836b06d4143876c85933f1c2bb82a4836306c42ed9000858f1b0c32d86d2857b0b0c67c82a4846b120c139836a84270f343a341f983f207b414c418589260faa0a2c0a9030a04a40a24019841238e400c8626840f32245b380eb188107fe4c98003132d078e222846904260b320ebc5a706f107465dd83868393163c35140b581ee02d40e486df0fc107260e481e3024507260e487d901ee02d40048439019e1f5c67082d1015907262d180b58fa2) (q (ReplayFast.packedGroup 6 0xc40008257123900c61b68001006209ac47988a511e900c6018836d000211f400484d517f100c62ca836d02ee02b4000847d0012152c16985230b663a0409180410a7a12940318012805b09bc5fc4001815a048c000800312e60db447c853d0b1a257c6ea86a9005a007c591800912ea2fe4809878504d6218423589230046004a016c6a70cc21aa4001897306da23e40bb81910b1a251406e8861006e00244a98bf91a7609ac05d89232012082c0a54001816a02b4001800106da37f443185ef12c1009e00f8954800302b42038123016a000c00080270b46165471486a70d4a1aa43308669006200b402589551222251c1e484271f76370422383e310c602740f380128097009c2c6852302a2151415d81a30ff238440098dc103d900b6001858d12c200b447a4001816a3a0435386a50cc219a40188001041a012c0c5817680971a9c3308123000623ec4b0872312aa109c43185a3128e111c3908d5304d602ec4929009029500c6001803112aa25847ab8003006224442138fbb1b82218c492801302c6032c3b64031832205da000ce810d52000c2c6800112c223d42d1802d82a2250406e885c800300b40c985a3000100b674086a50cd202d40168dc1022e004a016ce810d4e19cc33085df016a1c1c26a802d1212241c1e48427088e1c844298be908b2030c036402d82ee012c7a1809f049200c454482410a8a0c0200bc2490c4d00461e883d30b0a152402f802c8007000c008853f004e072c353868901c200040c184c1057603d46a88017096a16bc4538066802303d400188a7002214e4283800303961a9c34480e10002060c26082bb1732005c07a84b50b5e019e0c3809f0492152412e8ee500320bb403340f799c2004a008c11301ea046c07a80e1002e00440138a53117209741368acb0102136207ac00301ea072c35386610d12009c07b9031059103de07a80e1002e152407b81cb0d4e198434480271e7e3d0c0c180bb1a76043425d8539157104360e586a70cc21c1207bc4370bca002207ac0f501c224fa07ac0f5002e16bc6fe841081eb038407a81cb0d4e1a243548027002e163400081830976354424e809f031a061c07b8f1903ee196c0098953089622fc1508701075903de0708001002e063404f80f5004e072c3538689030612ec24e8d5106d23d0c2d584d281c302b400b85af003e035e35a8410818b02b400f8410802f031400b800303961a9c3448027045a12d42d78f3f1e863d5c12481831eb20ddc375800502da358c28c85ab037a26ac140861a818b005c00181cb0d4e1a2401384b50b5e1d3c175809f134a3cfc7ab82491fae064c1bb8071018a14644f08d51048a073c041827f1bfe0952062c74f1eae3cfc0c98f4313f2031440c810d1fe5015e2168012802f015c00181cb0d4a375c25a80ad1e7e3d5c06b8fd7032609cc140827f002e1cac64a82490d06101c66f40d78bbe3cfc12482991eb23f5c11f8e9f201502f61b9801281631174263863f019e0fc2051c0f710a22e94479409d9252141c492406f86da23f2036c20b0d06058c23183e319a202ec00981b5044901ae60b81b90a9206ac2984069803e02b2021c26f186100de0ef80ac80530274131401f881600dc20380690006010c00f80a300260b4422d859500d60b2c0148e290d4e1a943398dd700da153c0378cb3074a0e141a18dc501c2285a037c92317c228a2036c5951c521a9433486a90d4e0ad4165858d0026268c0e9865b01c208dc66383f480d7007c3c08b230312035c0c5819103f501a62038043003e028c009803705a2116c61080b500562c2c03789030a8e0f340348343070a0e9424087470cfa28e451a888d204627ba034c06b038a05644464043880e077c22d82d1019e0fe41ea83c700b600dc00f80a3002600a4021806d00d204dc03780b1143a28d44f789970b1e09ac05e40b1826e02c45808a6d139e163c135824a816310e4808874707662a02037c923145e098457e406980062dac35386a50d5e19cc334867900d22be46e08a2880d310e46ef8c37090500a6585800313e5007e00f80cf05a2151c22d8f0b1a0600a40ca876b005d00a622d82d107f216242a3802900d234fc1da813f077a011e0dd80b0803f101c2a3845b0366028c0378b0b05a23c2c2388037003e1c7c66983130ef638c402383f70a56075a00fc20b05a2056c00f824302dd075e19483390e920bba0adc45b1e16056c42b41b3805601be22d85d1006e000c22d82d11e16028c0ad81d701be06cc0378fce83af056c009845b059627cc5b586a70ce6082c17b82890c3209940b780f307f20f1c21141cd859a071c28f8b7313b507265ea892280df03241e1403780de00dc1da82d11e8603440648f3f049207243c0833904f107260c98f59002e0b6c6408e9f052d01be168845b0a9e3c2c38f80d11e7e092403741bd84123d5c79f82491d622e1201bcf430a8e0fdc01b8eab08160b4422d838506a23c2c0e483ed068220640de41c986120fb440c41bd819221e428c419788a2004a0a5cdad0025018e479806311f103f60bb85b90e6d03d629c871481c31d14534409d88860272009c0ad01c2004c16a840b029603f4206895d001206f40e4819704b203d416f4197801206f450f8013049e065a0e4c0130aa20724584855303ae2c1a0e4c59f0012004c23481c90cde) (ReplayFast.packedGroup 6 0x1cc09e407d84d21164018834f1f99017622c802d8062040c02e81ff04163c0c016826880f3119c66a825b057604640564077820600dc066845d020601740ff8777195d00fe081803e805f2dfc01881ff00ee00bc09d8fed0e06082c1418ee50b5a01e4063841080f301c4010807d055a0862017cee50ba200bc0428b7f02b607fc01f811504a20a34149826501ce161c2968555074606a40b78ca91b0e33ac6ee80a50c8100be018834d06aa1c0c1468265005e1624066841080ef3b940ad82ab011100fe0e6803f00c201dc03c807b01fa37ec23b403f839a174401f817d03fe01740ce8589039e0994134802103ea057a0cec1cd0916004a0bec1df03ce03f201fc1cd007e079c07e81f707461b3a0adc1bb04d2099c2c38f8e807f073402e81ff02b61d44010807f007d056e7f58fcc824f0574044405d83a6078c0fb403198ba03fc02e820b1a4a00c431041198c2a068a086c21f1b3d03f608181cd03f503c66fe8e9081df02fc38380bf094a1514801815101d200e42ef86050ba211540e490191b1e06541a440e981d202fc25280ef05c103a628e80e881df063c05f40e9858a02fe2d180011ec201ac09181a3015a067c1618407008d012602480fc815f36e409f814b02b609d469b409d815e06746804067816a00e4093810d013a03c403386830586036408c40b7813a019409b40af89361d241df4039815a10344088047015a103401c80b5017e045a01cc0bb0bbe058c22c824703ba093c2ef845902c600e424d80bb048e37f46fd837f1ece3aac31e813b015a0abc37880b500ea02bc7e48000815f02bc05b80e916ce12dc5af40b7968a12dc5a540af817603bc0758207096e320a01cc0bb02c6116409d8dfd048e02dc05a80af1d561e6401c814f9fb20cf412f823902f900e605d816308b204ec12380b71a721c9439c8dfd08b2177c0a88ec10a6a12cc039858700723f1205bcdfd02c6177c14e82030176116409d814f1d4637ec0f8824718f61c943d9865703ae02dc113c57f0a6902de05d813b029e0a74751865703ae02dc63d85350b0e08a42628e010071077614f85d103ba00ca10fcda1083a33a210ac1cb00ad08360678fb8841310e421e811a84030c2c17a410f8832043a088c4190221004e217801283f710c400941f78866004a0f9c435002507b61a9801283cf0d5c0094107820e004a0f1c3590025077e236801283af10ac00941098212004a081c1030025074e1eb8012839f0f6400941cd88a6004a0e5c44f002507262268012802f082400b41c78a7e0af200ac20f002906f66fe847a836f0e4c76841478a923b92015c40b005504be2208b7c81c705341bd4027828e175a005c5490372038c62f812f004e002c7ca41678cba02d2034c0691022045c224804680d3059c0348008836b119c81b405180a2044c0259011009d0006000897e836700040e441478002051a0d5c00103990696000890280a30004028402b800200aa08fc001023d02660008098834700044c141a180020aca0cac00110e1064e0008226832300040e3418b800208520c4c00106c10606000818080ab000402a4177800240aa0b7c0011849059e0008be482b7000456d414b8002287209fc00114d904de0008a08824f00044de411b80022b3208bc00110d1044e00088e4821b000443d40fd8002285207ac00112f103c600089c481c300044ed40dd800228ba065c00114a9028e0008a80813b00044cb409b800228e2037c001113d01b6000892a80d700044a640678002273a031c00112cd017e000890080b7000448b404f8002234a025c0011119011e000895a8083181c078403f9c26004a01bc3d1002500c6038811c805b0d3c5544029810e011a013c7970ed6041c133402394fa09d45194003895607cc0d0855720590006001836d000600c4000847d004e00b401b801300461bd40148e810d4a375c07e403780022dac45486af0cf200da016c00116d61abc33c802d002622a401bc09b19e900b6000802d000605dc0138031006e229442e403790761d0c0b3402d800605dc01886c1005a004c0db80270b2a000423e8aa310ba11a4741809b196500b6018820b015a009c001800108ce00b442d81a51d020c8c354855117920d0c373402d8006000401b893f02460ea445440278002009c2e281230a7a078c47a40298732148a013c0010b2a049c0138003000209bc0568b2300de048c1d98708804f009c13788f116d61a9c3308029022a09bc051402996d61abc33c86ad0bda02b40018001034a02d40148122804f00042228bf8800700040018027128e110c01f8863008223ec154802c8083000c01880010c3209cc6ab8960807f00c40008003007e004c02090330be500fe5b586af0cf2000c01389470002119c3458122804f00040018b6b0d4e1abc33086730cf200fc43185470096004c10f80268097000c01f88630062000423e8022807f000c5b586a7007e00c4000858d1f2223ec056801f12aa19d40278012807f00fc5b54027804e02b201fc6a51bae000c39a80310002048c391804f00d62a540094031809600c41b6803711da02b400f800108fa00dc55181a506da00fa025c03100062494025800310c60004056801f128e110c2ca861d1fa9012e0568003124a016c4b08fbb114e2442018c001000600c44aa88a512c1010623489608063))) (q (q (ReplayFast.packedGroup 6 0x5540004011800e3772005c1e90001001e235846712bd000e01c8be28003009c056802b0002000c00380250346127c1248f4f013e060400f817700d23cfc0c1838c800f009c0018f4301923cfc0c182491e9e3d5c056802b000202042a48019028e08cc12980a703463d8428c8017000a09cc0f08d9b062d000e01380ad003e000c2f185ad000e002c00a80e9002200ec013820b194216b40c381be802b006c00a8027015a00ac00185ad000e002c03485e3005e007477c8021163603dc0b780290c5a00b40798fa100c500b605680030b5a001c005802f0052375c6dc8b2d099100a633d818a8043017401b8e00803b27e4338837500ba00da00ac015000e009c00185ad0bc608a411180d1003606c415f81be8037000c01380ad005602fc0568027000616b4003800b030200ac00f81770002163c05a8047007e012407a4015815a009c00185ad000e002c76b80b5003e082c2038047007e00547bc821d00aa2f2a00ac027015a007c0158007000616b4005820b0bc62ba420380b5008e06040bb80690002163c07b816f0356010c07a400b804e00ac00f802d18ce0a8c57d821b0161001e0138003015a00ac05a80c910361be400a8f610a32001c22e81d1066e05ec03a82931f69001e01380ad003e00ac40d81890002000c0d1849f0df2060c7b084bb0d1a19e428c8407002a032405a8069000e011c19080c304da30d409f40078996152430c81b903ca3ab403a4003804e02b400f84ab00523e8c001800704163a5c0058c5f037231446508187004200c400e9018800f000c0148027005e02b400883d5000d004605a8027003e00ac000858f0312011c0348ed70022006c02080bd01e6042c66e803304da3d0434e867d0c6239c401a4041816a011c03484630e6200cc1368f410d3a19f481a8035829630d406e4033816a026406581b31246028c1d48c8c8037009c76b80b502de08440888051013206cc6474011804e3b5c05a801f0292383479e83c1017a01440b780990196248c61f80a2800f000c0148549004e02b401580c9041e1be400a80071da60a4c05c85d10286043c0e54007804e03240018029015a0044793800680231be410780c9003a152425580ad003e17340e580111cfe3e1c299855520310046080829d00ee02e2003c0290036009c056802b0df200540648007016a00bc00185491f460ba44d68291002236540a980bd00a201b2008c07500660b3a001c0291f46009c056801f08ba319c1518afb019e07440088187043603e419a832700060c0a014c027015a00ac00f80b510362a3476b802908ba00b46338afb019e086c058858102fe08347b28f271d6200d419384f30aaa155c0938075059e05040ec8033875e159c0914029804e02b4015881b1dae2a34017801f016a010402d8491006600a4025804f022603642348bd28053009c0178a8d00b600cc1058029015a007c24880410056206c05a806102b2017c01b80bd042a041c0f3808880bf05bc5f68c0b00be3bda030c02f01e9016e0208027015a00ac00f8177005e02d40c0804701ea009c056802b0002163c05a804982b201a4013869d0d6e375c3098679024a30d4079813f034a052c0308be0808f01bc0894033841600a42558211029201fc78081cb006e310c1cd8f6d0a6a07dc2e580330406053c14e4041804e0104056403f804e02b4015801f02ee00fa020c01f032900fe01380ad003e047c034802b000202d401f80650ea62b0408d403f804e02d4056801f023e02dc06c802b0002163c0708191035630d40908040805f2044013c03f04a2009c017818100f2016c0234039810638b2017c411005e058c2ef80ad0e4a009c1dd81bd01c61cac0ea83b908b20544077802509120272017c027016a177c01c8115007e094401780790d06118c7608151000202fc01280670dba09ac31580af1802012201fc04700da00b40138079007e016e0318167022d00be00485a300f9009e062805b01ae01ac0238063005e0004013803901ea066c0cc888f00d900be0238123035e02940d180f50aa6096405a4027808e0f24062805b0b42035c035812300fa00bc03c82a50cbe199c6eb86b7004e064c0368dfd18de03d2062c0d700d6011c03e802f00f2027c79f8f430306063c05d800100c60f240e382a509f6199c35b80f1032500860f181090041009e30c81b90a9209cc01340c3924609b4089406f8096013c808806e804b009479f40a5835e03a204dc5910792167c2f4407d80d6111c0234079824601e429d806a80f314e400081a1031e035203bc14d021d01ce0e685d080c3118c05e4031841600c202fc1430649017600d821702e605c467f8324807f017c1378116806333fc1928268805f1644023402d805e1514016402f805a37ec018845f005e03fc05682d301be21e2018cdfb007e00c4023843b005a048c07a806b075201e2018c02d005602b2016c05d01ea018c05280c3005a119404f80b500620294061802d013e02d4105863f019e32c403980f3185604dc1d4809a805b1174016403180ba01f422e8031018a016c3a38213078e01dc03081f6818b03cc63f81028187017420840a580ba031203ec031041209c403b4073841609a477b8e31027101766fd854700ba00c4105807301f6030c05f86830956195c69c83a31d4614d412f816a80e701f4018845902c6) (ReplayFast.packedGroup 5 0x16041848056801f000436c800f000613ec19683390246014c64c80eb05fa04c417385530035004600080030016020c0728c9f0bba0a6c16c800f171202d418f81310116300a004c0090016001a004c0010022020c043800b0daa000c6c3801702ae32e42ee80ad164a09ec57d8ca9001202d406c830d036a247a00bc0010006361c0f786d88023020c043800b0daa38ec0018d8703de35cc00780951725003e00087410269000e000800b04e617741f0829b0532055c00a801906860c24001800f002238ec00b81f1009a1e0c00e40178002002c1f085dd04e60a6c0ab801500320d0c001800f0022007471d8309002e013200ec963038a28aa00bc783073a1562008c00100161774139829b0032000c0078015164a0f840fc8010801f00042ee80ad04e60a6c205801700e6073429b801f0b1208142c1820b00260d140a2812b09f6145419c822b0306008400086df00020f84056840b002a007400c83430bba09cc14d81570016008c0078963140a28ac1b38a36801f00042ee8d51001e127c343809b1435008e7a48a311406008c1108044803f000400b85dd00e6073405682730536089405d81290262004c2c083450672007a010c00107c2177400a8b2503f2008200fc537000217741f08015164a07e400f802184e6008200ec0010bba283c0508a10802f00042ee827305320a6c0058cb9040600042ee827305360a6400c801d045618040f68001002a17740568b2507c209cc14d800b045637cc19c80bb1972005c0fc861d003e0086117809102e9007e0008015015a102c2ee800b121e2424097890a803b000400585dd04e60a6c14c81651efe09f40ed8e7f1cc2346c0cb800100161774139829b1c1a0a641f08def0782070400c8309002a2c940fc804d003a09cc73285d3003500766ee8d610f0605b200dc091181d006600085dd04e602b4205829b0016006465c81491efe005c00d81f30b12073c1118225153e0634069401b800217741398019015a002c14d801d02920ce419f8f7f0035007600080ad0bba09cc14d800b1972005c20583451bc60234000401980021774139829b003204b400e81cc803300042ee82730536002c00c8087046200e40ae80ad0816007c0a282250b12083c047401f8016006401c81fb003b002c00c8039015a007419f83390035007600080190bba09cc14c81f103d6089c1a2401b86b6025c086401980021774139829b02ba00542f180ad0532022400c82fb0386080a00cc0010bba09cc14c8203000200542f180ad038600642c1838b066a0d1200cc0010bba09cc14c829b044608940ed81331a35005e00085dd04e60a6405980ac802b)) (q (ReplayFast.packedGroup 4 0x1c00280030309001e1f08000800b02b400484db034e00140038cbf002e006a003c00d0012136c00180070ab202141d183a101ca3ccc6c340078002002c055840b0012136c0d38559010a0e846c880c11df2082c01e80070022145402c400d8002002426d81a7001e102c006855900f602141d08d9101823be4105803d00221ce417280070a2a3e4a008c0011df201ec054814500e21b6408e8ea2800f0004002800b068a02340b4858104061b64003816502660514009400d89b6000c2ac82f3073a0e846c28d831b0200341538335040235fc0b0864a801f32fc00484db034e0014001800b002206b400c8d8b05820e7c06d833f001d006600284df0032006e06d833f0672003e0298093001d0066001800b073e0cb46c440118012136c0d38011002f136c0028003065a06dc19780170032362c26f8d888033001400c84df1a22368c14581051ae900666d58d13051603b4091401782ae005c26f900d0169005e5ca80971b45004600484db034e001400580db0f06257c19f833900a6003c23f8d9709c63692007c0031e5e003c6ce8d091b2e0a2c0828d6c801f138c04b8da48013000400880ad03fa05e40f78009001617741f08b2504f61b6401c8cb9016a003c493891312ea40444b1400f800217740398537039a0f84007834501b6) (ReplayFast.packedGroup 0 0x412780150016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25816 : (runProg 6 (evenMask 217) (s25816,get4 s25816 0) p25816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h20 h28 h63 h64 h76 h84 h90 h94 h96 h107 h108 h117 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25816 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4818 u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u96 Z1210 96),Z5457,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2212 u44 44),Z6990,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3427⟩,⟨⟨(R u71 Z329 71),Z4956,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1585 96),(R Z5584 u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7183,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3762⟩,⟨⟨Z632,(R (R Z5071 u20 20) u84 84),Z632,Z632⟩,⟨(R Z1813 u107 107),(R Z5805 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2671,Z7428,Z2671,Z2671⟩,Z4084⟩,⟨⟨Z859,(R (R (R Z5184 u20 20) u84 84) u120 120),Z859,Z859⟩,⟨Z1968,Z6832,Z1968,Z1968⟩,⟨(R u121 Z2956 121),(R Z7734 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4851 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1328 90),Z5482,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2316 u61 61),Z7038,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3519⟩,⟨⟨(R u1 Z389 1),Z4991,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,(R Z5684 u120 120),Z1659,Z1659⟩,⟨(R u57 Z2515 57),(R Z7249 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3840⟩,⟨⟨Z669,(R (R Z5107 u20 20) u84 84),Z669,Z669⟩,⟨(R Z1839 u44 44),Z6723,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u117 Z2746 117),Z7466,(R u117 Z2746 117),(R u117 Z2746 117)⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),Z5228,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2022 71),Z6860,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7760 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4878 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1389,Z5526,Z1389,Z1389⟩,⟨(R u62 Z2360 62),Z7074,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3611⟩,⟨⟨Z458,Z5014,Z458,Z458⟩,⟨Z1726,Z5727,Z1726,Z1726⟩,⟨Z2586,Z7290,Z2586,Z2586⟩,Z3879⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1867,Z6748,Z1867,Z1867⟩,⟨(R u62 Z2790 62),(R Z7588 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4196⟩,⟨⟨Z1076,Z5270,Z1076,Z1076⟩,⟨(R (R Z2080 u72 72) u120 120),Z6892,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R Z3119 u122 122),Z7852,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4914 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1490,(R Z5548 u120 120),Z1490,Z1490⟩,⟨Z2396,(R Z7135 u28 28),Z2396,Z2396⟩,Z3708⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5037,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1758,(R Z5765 u120 120),Z1758,Z1758⟩,⟨Z2623,Z7337,Z2623,Z2623⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u96 Z794 96),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1928,Z6780,Z1928,Z1928⟩,⟨Z2885,(R Z7649 u28 28),Z2885,Z2885⟩,Z4344⟩,⟨⟨(R Z1123 u94 94),(R Z5304 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2157 u44 44),Z6923,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3321,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4823 u76 76) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5462,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2280 108),(R Z6996 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3441⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4961,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u96 Z1639 96),Z5657,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u108 Z2485 108),Z7194,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3776⟩,⟨⟨Z644,(R (R Z5092 u20 20) u84 84),Z644,Z644⟩,⟨(R Z1817 u107 107),(R Z5820 u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2678,(R Z7446 u28 28),Z2678,Z2678⟩,Z4100⟩,⟨⟨Z897,Z5211,Z897,Z897⟩,⟨Z1973,(R Z6839 u28 28),Z1973,Z1973⟩,⟨(R u121 Z2963 121),(R Z7739 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4856 u76 76) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5488,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2334,Z7047,Z2334,Z2334⟩,Z3572⟩,⟨⟨(R u65 Z418 65),Z4997,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),(R Z5699 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z7254 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3860⟩,⟨⟨Z679,(R (R (R Z5112 u20 20) u84 84) u120 120),Z679,Z679⟩,⟨(R u108 Z1849 108),Z6729,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u117 Z2758 117),Z7472,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R (R (R Z4156 u20 20) u84 84) u107 107)⟩,⟨⟨Z969,(R Z5249 u107 107),Z969,Z969⟩,⟨Z2044,Z6867,Z2044,Z2044⟩,⟨(R u121 Z3048 121),(R Z7767 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4886 u76 76) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5533 u107 107),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u62 Z2367 62),Z7079,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3642⟩,⟨⟨(R u90 Z476 90),Z5019,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1740,Z5733,Z1740,Z1740⟩,⟨Z2598,Z7298,Z2598,Z2598⟩,Z3883⟩,⟨⟨(R u71 Z740 71),(R (R Z5143 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1894 u5 5) u39 39) u53 53),(R Z6754 u28 28),(R (R (R Z1894 u5 5) u39 39) u53 53),(R (R (R Z1894 u5 5) u39 39) u53 53)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7592 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4224⟩,⟨⟨Z1086,(R Z5278 u107 107),Z1086,Z1086⟩,⟨(R u57 Z2086 57),Z6901,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z291,(R (R Z4919 u20 20) u84 84),Z291,Z291⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5553 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u63 Z2407 63),Z7146,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3716⟩,⟨⟨Z547,Z5045,Z547,Z547⟩,⟨Z1762,Z5772,Z1762,Z1762⟩,⟨Z2655,(R Z7357 u28 28),Z2655,Z2655⟩,(R Z4026 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5165 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1948,Z6786,Z1948,Z1948⟩,⟨(R Z2899 u64 64),Z7673,(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R Z4358 u120 120)⟩,⟨⟨(R Z1128 u94 94),Z5421,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2162 u44 44),Z6939,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3327,(R Z4777 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4840 u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1274 121),Z5468,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7001,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3452⟩,⟨⟨(R u8 (R u7 Z338 7) 8),Z4968,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u96 Z1650 96),Z5667,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u108 Z2491 108),Z7200,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3826⟩,⟨⟨Z650,(R (R Z5096 u20 20) u84 84),Z650,Z650⟩,⟨Z1822,(R Z5840 u120 120),Z1822,Z1822⟩,⟨Z2695,(R Z7451 u28 28),Z2695,Z2695⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u90 Z910 90),Z5215,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2007 71),(R Z6843 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7743 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4868 u76 76) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1364 u28 28),Z5494,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u125 125),Z7055,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3589⟩,⟨⟨(R u65 Z427 65),Z5004,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1698 65),Z5712,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7266,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3864⟩,⟨⟨Z689,(R (R (R Z5129 u20 20) u84 84) u107 107),Z689,Z689⟩,⟨(R u108 Z1855 108),Z6737,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7495,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R (R Z4164 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1047 u5 5) u23 23) u53 53),(R Z5255 u120 120),(R (R (R Z1047 u5 5) u23 23) u53 53),(R (R (R Z1047 u5 5) u23 23) u53 53)⟩,⟨(R u8 Z2049 8),Z6875,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7801,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,Z4688⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4904 u20 20) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1447,Z5537,Z1447,Z1447⟩,⟨(R u126 Z2382 126),Z7112,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3651⟩,⟨⟨(R u90 Z486 90),(R Z5024 u107 107),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1749,Z5741,Z1749,Z1749⟩,⟨(R Z2607 u122 122),Z7309,(R Z2607 u122 122),(R Z2607 u122 122)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z5149 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u117 Z1903 117),Z6759,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2825,Z7599,Z2825,Z2825⟩,Z4248⟩,⟨⟨Z1093,Z5285,Z1093,Z1093⟩,⟨(R u121 Z2115 121),Z6912,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R Z4757 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4927,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5560,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7155,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3733⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5062 u20 20) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1768,(R Z5790 u107 107),Z1768,Z1768⟩,⟨Z2661,Z7375,Z2661,Z2661⟩,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5170 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,Z6791,Z1954,Z1954⟩,⟨(R u57 Z2936 57),(R Z7692 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4478 u107 107)⟩,⟨⟨(R u71 Z1165 71),Z5443,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2173 108),Z6953,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3339,(R Z4782 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4844 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1280 121),(R Z5476 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z7022,Z2295,Z2295⟩,Z3500⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z4973,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5674 u107 107),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u108 Z2499 108),(R Z7238 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3830⟩,⟨⟨Z654,(R (R Z5103 u20 20) u84 84),Z654,Z654⟩,⟨Z1830,Z6281,Z1830,Z1830⟩,⟨(R (R Z2714 u84 84) u120 120),Z7461,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4134 u20 20) u84 84)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5223,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u71 Z2016 71),Z6850,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R Z7751 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1374,(R Z5506 u120 120),Z1374,Z1374⟩,⟨(R u62 Z2351 62),Z7070,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3603⟩,⟨⟨Z436,(R Z5009 u120 120),Z436,Z436⟩,⟨Z1706,(R (R Z5722 u107 107) u120 120),Z1706,Z1706⟩,⟨Z2581,Z7276,Z2581,Z2581⟩,Z3874⟩,⟨⟨(R Z699 u94 94),(R (R Z5133 u20 20) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u108 Z1861 108),Z6742,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 Z2783 62),Z7520,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R (R (R Z4178 u20 20) u84 84) u120 120)⟩,⟨⟨(R u117 Z1058 117),Z5262,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2061,Z6886,Z2061,Z2061⟩,⟨(R u108 Z3107 108),Z7824,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4910 u20 20) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1470 u61 61),Z5543,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2390 126),(R Z7128 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3671⟩,⟨⟨Z503,Z5031,Z503,Z503⟩,⟨Z1753,(R (R Z5758 u107 107) u120 120),Z1753,Z1753⟩,⟨(R Z2612 u122 122),Z7326,(R Z2612 u122 122),(R Z2612 u122 122)⟩,(R Z4006 u76 76)⟩,⟨⟨Z771,(R (R (R Z5154 u20 20) u84 84) u120 120),Z771,Z771⟩,⟨(R u117 Z1914 117),Z6773,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7637,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4334 u107 107)⟩,⟨⟨Z1114,(R Z5295 u120 120),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6919,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z4761 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4934 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1580 96),(R Z5569 u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7173,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3756⟩,⟨⟨Z626,(R (R Z5066 u20 20) u84 84),Z626,Z626⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5796 u107 107),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2665,Z7405,Z2665,Z2665⟩,Z4064⟩,⟨⟨(R u65 Z851 65),(R (R Z5176 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1962,Z6813,Z1962,Z1962⟩,⟨(R u57 Z2946 57),Z7699,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4516⟩,⟨⟨(R u71 Z1172 71),(R Z5451 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2187 u122 122),Z6976,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3413,(R Z4814 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4819 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z5458,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R Z2213 u44 44),(R Z6992 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3430⟩,⟨⟨(R u71 Z330 71),Z4958,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1605 u127 127),(R Z5654 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7188,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3763⟩,⟨⟨Z635,(R (R Z5088 u20 20) u84 84),Z635,Z635⟩,⟨Z1814,(R (R Z5808 u107 107) u120 120),Z1814,Z1814⟩,⟨Z2672,Z7436,Z2672,Z2672⟩,(R Z4088 u107 107)⟩,⟨⟨Z864,(R (R Z5185 u20 20) u84 84),Z864,Z864⟩,⟨Z1969,Z6833,Z1969,Z1969⟩,⟨(R u121 Z2957 121),(R Z7735 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4532⟩⟩,⟨⟨⟨Z35,(R Z4852 u76 76),Z35,Z35⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5483,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2318 u61 61),Z7042,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3521⟩,⟨⟨(R u1 Z392 1),Z4994,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),Z5688,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z7250 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩,⟨⟨Z675,(R (R Z5108 u20 20) u84 84),Z675,Z675⟩,⟨(R Z1844 u44 44),Z6724,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u117 Z2748 117),Z7468,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R Z966 u84 84),Z5229,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),Z6861,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z7761 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4624⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4880 u76 76) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1390,(R Z5529 u120 120),Z1390,Z1390⟩,⟨(R u62 Z2362 62),Z7075,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3613⟩,⟨⟨(R Z461 u26 26),Z5015,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1729,(R Z5729 u120 120),Z1729,Z1729⟩,⟨Z2590,Z7294,Z2590,Z2590⟩,Z3880⟩,⟨⟨(R u71 Z733 71),(R (R Z5140 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,Z6749,Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R Z7589 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4212⟩,⟨⟨Z1077,Z5271,Z1077,Z1077⟩,⟨(R (R Z2081 u72 72) u120 120),Z6893,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,(R u62 Z3191 62),(R Z4744 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4915 u20 20) u84 84),Z247,Z247⟩,⟨(R (R Z1495 u94 94) u125 125),Z5549,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2401,(R Z7136 u28 28),Z2401,Z2401⟩,Z3710⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5039 u120 120),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1759,Z5766,Z1759,Z1759⟩,⟨Z2632,(R Z7343 u28 28),Z2632,Z2632⟩,(R Z4018 u76 76)⟩,⟨⟨(R u96 Z800 96),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1931,Z6782,Z1931,Z1931⟩,⟨Z2888,(R Z7650 u28 28),Z2888,Z2888⟩,Z4348⟩,⟨⟨(R Z1124 u94 94),(R Z5310 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2159 u44 44),Z6926,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3323,(R Z4773 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4824 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5465,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 Z2282 108),(R Z6998 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3445⟩,⟨⟨(R u8 (R u7 Z335 7) 8),(R Z4963 u120 120),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u96 Z1640 96),Z5658,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u108 Z2486 108),Z7196,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3778⟩,⟨⟨Z646,(R (R (R Z5093 u20 20) u84 84) u107 107),Z646,Z646⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,⟨Z2680,(R Z7447 u28 28),Z2680,Z2680⟩,Z4102⟩,⟨⟨(R u90 Z899 90),Z5212,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1974,(R Z6840 u28 28),Z1974,Z1974⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7740 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4862 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5489,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2336,Z7048,Z2336,Z2336⟩,Z3574⟩,⟨⟨(R u65 Z421 65),(R Z4999 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),Z5709,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7255 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3861⟩,⟨⟨Z680,(R (R Z5113 u20 20) u84 84),Z680,Z680⟩,⟨Z1851,Z6731,Z1851,Z1851⟩,⟨(R u117 Z2761 117),Z7474,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨Z1023,Z5250,Z1023,Z1023⟩,⟨(R u8 Z2045 8),Z6869,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u121 Z3059 121),(R Z7768 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4652⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4889 u76 76),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1424 90),Z5534,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2368 62),Z7080,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3644⟩,⟨⟨(R u90 Z483 90),(R Z5021 u107 107),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1741,(R Z5735 u120 120),Z1741,Z1741⟩,⟨Z2599,Z7301,Z2599,Z2599⟩,Z3885⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1899,Z6756,Z1899,Z1899⟩,⟨(R u126 Z2815 126),(R Z7594 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4228⟩,⟨⟨Z1087,(R Z5279 u107 107),Z1087,Z1087⟩,⟨(R u57 Z2089 57),(R Z6907 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3201 126),(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z292,Z4922,Z292,Z292⟩,⟨(R u62 Z1509 62),(R (R Z5556 u107 107) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2413 63),Z7147,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3718⟩,⟨⟨Z548,(R (R Z5058 u20 20) u84 84),Z548,Z548⟩,⟨Z1763,(R Z5776 u120 120),Z1763,Z1763⟩,⟨Z2656,(R Z7359 u28 28),Z2656,Z2656⟩,(R Z4030 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5166 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1950,Z6787,Z1950,Z1950⟩,⟨(R Z2900 u64 64),Z7676,(R Z2900 u64 64),(R Z2900 u64 64)⟩,Z4374⟩,⟨⟨(R u71 Z1158 71),Z5424,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2164 108),Z6940,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3333,(R Z4778 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4841 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1276 121),(R Z5470 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z7003,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,Z3456⟩,⟨⟨(R u8 (R u7 Z339 7) 8),Z4969,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u96 Z1651 96),(R Z5669 u120 120),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u108 Z2493 108),(R Z7217 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3827⟩,⟨⟨Z651,(R (R Z5097 u20 20) u84 84),Z651,Z651⟩,⟨Z1824,Z5841,Z1824,Z1824⟩,⟨Z2700,(R Z7452 u28 28),Z2700,Z2700⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),Z5216,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2010 71),(R Z6845 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z7746 u28 28),Z3018,Z3018⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4869 u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1369,(R Z5496 u120 120),Z1369,Z1369⟩,⟨(R Z2346 u125 125),Z7056,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3591⟩,⟨⟨(R u65 Z428 65),Z5005,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),(R Z5714 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7267,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3866⟩,⟨⟨Z691,(R (R Z5130 u20 20) u84 84),Z691,Z691⟩,⟨Z1857,(R Z6738 u28 28),Z1857,Z1857⟩,⟨(R (R u117 Z2770 117) u125 125),Z7506,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1049 u5 5) u23 23) u53 53),(R Z5259 u107 107),(R (R (R Z1049 u5 5) u23 23) u53 53),(R (R (R Z1049 u5 5) u23 23) u53 53)⟩,⟨(R u8 Z2050 8),Z6876,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7809,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4906 u20 20) u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1450,(R Z5539 u120 120),Z1450,Z1450⟩,⟨(R u126 Z2384 126),(R Z7118 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3656⟩,⟨⟨(R Z488 u76 76),(R Z5027 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1750,(R Z5744 u120 120),Z1750,Z1750⟩,⟨(R Z2608 u122 122),Z7314,(R Z2608 u122 122),(R Z2608 u122 122)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5150 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u117 Z1905 117),Z6761,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u63 Z2830 63),Z7615,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4322⟩,⟨⟨Z1103,(R Z5289 u120 120),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6914,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 Z3231 63),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z4928 u107 107),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1553,(R Z5563 u120 120),Z1553,Z1553⟩,⟨(R Z2449 u107 107),Z7158,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3735⟩,⟨⟨Z599,(R (R Z5063 u20 20) u84 84),Z599,Z599⟩,⟨Z1773,(R Z5791 u107 107),Z1773,Z1773⟩,⟨Z2662,Z7377,Z2662,Z2662⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5172 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1955,Z6801,Z1955,Z1955⟩,⟨(R u57 Z2939 57),(R Z7694 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4484⟩,⟨⟨(R u71 Z1167 71),Z5446,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2175 108),Z6957,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3341,(R Z4807 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4846 u76 76) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1316 90),(R (R Z5478 u107 107) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2299,Z7025,Z2299,Z2299⟩,Z3501⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z4974,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R Z5677 u107 107) u120 120),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2504,Z7242,Z2504,Z2504⟩,Z3831⟩,⟨⟨Z655,(R (R Z5104 u20 20) u84 84),Z655,Z655⟩,⟨Z1831,Z6713,Z1831,Z1831⟩,⟨(R (R Z2715 u84 84) u120 120),Z7462,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z954,Z5225,Z954,Z954⟩,⟨(R u71 Z2018 71),Z6856,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R Z7752 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4874 u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1377,Z5521,Z1377,Z1377⟩,⟨(R u62 Z2354 62),Z7071,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3608⟩,⟨⟨Z440,Z5010,Z440,Z440⟩,⟨Z1712,(R Z5723 u107 107),Z1712,Z1712⟩,⟨Z2582,Z7278,Z2582,Z2582⟩,Z3875⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5135 u20 20) u84 84) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u108 Z1862 108),Z6743,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2786 62),Z7572,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R (R Z4180 u20 20) u84 84) u120 120)⟩,⟨⟨(R u117 Z1064 117),(R Z5265 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2067,Z6889,Z2067,Z2067⟩,⟨(R u108 Z3114 108),Z7825,(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4911 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1472 u61 61),Z5544,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2391 126),(R Z7130 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3672⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5033 u120 120),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1754,(R Z5759 u107 107),Z1754,Z1754⟩,⟨Z2613,Z7332,Z2613,Z2613⟩,(R Z4008 u76 76)⟩,⟨⟨(R u8 Z776 8),(R (R Z5155 u20 20) u84 84),(R u8 Z776 8),(R u8 Z776 8)⟩,⟨Z1919,Z6774,Z1919,Z1919⟩,⟨Z2879,Z7641,Z2879,Z2879⟩,(R Z4336 u107 107)⟩,⟨⟨Z1115,Z5296,Z1115,Z1115⟩,⟨(R Z2131 u107 107),Z6920,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3302 126),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4935,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1581 96),Z5570,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7176,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3758⟩,⟨⟨Z628,(R (R Z5067 u20 20) u84 84),Z628,Z628⟩,⟨Z1792,(R Z5797 u107 107),Z1792,Z1792⟩,⟨Z2666,(R Z7413 u28 28),Z2666,Z2666⟩,Z4074⟩,⟨⟨(R u65 Z853 65),(R (R Z5178 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1963,Z6816,Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z7707,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4518 u107 107)⟩,⟨⟨(R u71 Z1174 71),Z5452,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z6980,Z2207,Z2207⟩,Z3422,(R Z4815 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4820 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,Z5459,Z1235,Z1235⟩,⟨(R Z2214 u44 44),(R Z6993 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3437⟩,⟨⟨(R u71 Z331 71),Z4959,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1637 96),Z5655,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7191,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3764⟩,⟨⟨Z638,(R (R Z5090 u20 20) u84 84),Z638,Z638⟩,⟨(R Z1815 u107 107),Z5817,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2674,Z7438,Z2674,Z2674⟩,Z4092⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5190 u20 20) u84 84) u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1971,Z6834,Z1971,Z1971⟩,⟨(R u121 Z2961 121),(R Z7736 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4542 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4853 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5485 u120 120),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2319 u61 61),(R Z7043 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3522⟩,⟨⟨(R u1 Z398 1),Z4995,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R Z5690 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7251 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3858⟩,⟨⟨Z676,(R (R Z5109 u20 20) u84 84),Z676,Z676⟩,⟨Z1845,Z6725,Z1845,Z1845⟩,⟨(R u117 Z2749 117),Z7469,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z5232 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2030,Z6864,Z2030,Z2030⟩,⟨(R u57 Z3034 57),(R Z7762 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4628⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4881 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1391,Z5530,Z1391,Z1391⟩,⟨(R u62 Z2364 62),Z7076,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3620⟩,⟨⟨(R u90 Z472 90),Z5016,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1735,Z5730,Z1735,Z1735⟩,⟨Z2593,Z7295,Z2593,Z2593⟩,Z3881⟩,⟨⟨(R u71 Z736 71),(R (R Z5141 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1876,Z6750,Z1876,Z1876⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7590 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z4216⟩,⟨⟨Z1079,Z5275,Z1079,Z1079⟩,⟨(R (R Z2082 u72 72) u120 120),Z6895,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u62 Z3192 62),(R (R Z4748 u76 76) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z4916 u20 20) u84 84),Z267,Z267⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5551 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2402,Z7139,Z2402,Z2402⟩,Z3712⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5040,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1760,Z5768,Z1760,Z1760⟩,⟨Z2645,Z7347,Z2645,Z2645⟩,(R Z4020 u76 76)⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1937,(R Z6783 u28 28),Z1937,Z1937⟩,⟨Z2890,Z7661,Z2890,Z2890⟩,Z4350⟩,⟨⟨(R Z1126 u94 94),Z5419,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2160 u44 44),Z6934,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3325,(R (R Z4775 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4838 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5466,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2285 108),(R Z6999 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3446⟩,⟨⟨(R u8 (R u7 Z336 7) 8),Z4964,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u96 Z1642 96),(R Z5660 u120 120),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u108 Z2487 108),Z7197,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3782⟩,⟨⟨Z647,(R (R Z5094 u20 20) u84 84),Z647,Z647⟩,⟨Z1819,(R Z5825 u120 120),Z1819,Z1819⟩,⟨Z2683,(R Z7448 u28 28),Z2683,Z2683⟩,(R Z4112 u120 120)⟩,⟨⟨(R u90 Z907 90),(R Z5213 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1975,(R Z6841 u28 28),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7741 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4560⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4865 u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,(R Z5491 u120 120),Z1341,Z1341⟩,⟨(R Z2342 u125 125),Z7050,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3575⟩,⟨⟨(R u65 Z422 65),Z5002,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),Z5710,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z7256 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3862⟩,⟨⟨Z682,(R (R Z5127 u20 20) u84 84),Z682,Z682⟩,⟨(R u108 Z1852 108),Z6733,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7480,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z1028,Z5251,Z1028,Z1028⟩,⟨(R u8 Z2046 8),Z6871,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7798,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4654⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4891 u76 76) u120 120),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u96 Z1427 96),Z5535,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2377 126),(R Z7097 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3647⟩,⟨⟨Z484,(R Z5022 u107 107),Z484,Z484⟩,⟨Z1743,Z5736,Z1743,Z1743⟩,⟨Z2602,Z7304,Z2602,Z2602⟩,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z745 71),(R (R Z5146 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u117 Z1900 117),Z6757,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z2816 126),(R Z7595 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4232⟩,⟨⟨Z1088,(R (R Z5282 u107 107) u120 120),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6909,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3202 126),(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z293,Z4925,Z293,Z293⟩,⟨(R u62 Z1510 62),(R Z5557 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2429,Z7150,Z2429,Z2429⟩,Z3719⟩,⟨⟨Z551,(R (R Z5059 u20 20) u84 84),Z551,Z551⟩,⟨Z1764,Z5777,Z1764,Z1764⟩,⟨Z2659,(R Z7360 u28 28),Z2659,Z2659⟩,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R Z5167 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z6788,Z1951,Z1951⟩,⟨(R Z2904 u64 64),(R Z7690 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩,Z4472⟩,⟨⟨(R u71 Z1161 71),Z5425,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2166 108),Z6943,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3335,(R Z4779 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4842 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1277 121),Z5471,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z7010,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3458⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R Z4970 u107 107),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u96 Z1652 96),(R Z5672 u107 107),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u108 Z2497 108),Z7221,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3828⟩,⟨⟨Z652,(R (R (R Z5099 u20 20) u84 84) u120 120),Z652,Z652⟩,⟨Z1825,(R Z5860 u120 120),Z1825,Z1825⟩,⟨Z2706,Z7455,Z2706,Z2706⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5219 u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2012 71),(R Z6846 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7748 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4870 u76 76) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1370,Z5497,Z1370,Z1370⟩,⟨(R Z2347 u125 125),(R Z7058 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3595⟩,⟨⟨(R u65 Z430 65),Z5006,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1701 65),Z5715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z7270,Z2560,Z2560⟩,Z3868⟩,⟨⟨Z693,(R (R Z5131 u20 20) u84 84),Z693,Z693⟩,⟨(R u108 Z1858 108),Z6740,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7510,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u117 Z1053 117),Z5260,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2057,Z6881,Z2057,Z2057⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7810,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4704⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4907 u20 20) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1461,Z5540,Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z7122,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩,⟨⟨Z493,Z5029,Z493,Z493⟩,⟨Z1751,(R Z5750 u120 120),Z1751,Z1751⟩,⟨(R Z2610 u122 122),Z7320,(R Z2610 u122 122),(R Z2610 u122 122)⟩,(R Z3992 u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R Z5151 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u117 Z1909 117),Z6762,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2863 117),Z7630,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4328⟩,⟨⟨Z1105,Z5292,Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z6915,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩⟩,⟨⟨⟨Z298,Z4929,Z298,Z298⟩,⟨(R u63 Z1566 63),Z5566,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7164,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3737⟩,⟨⟨Z609,(R (R (R Z5064 u20 20) u84 84) u107 107),Z609,Z609⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z5793 u107 107) u120 120),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2663,Z7383,Z2663,Z2663⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5173 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,(R Z6808 u28 28),Z1957,Z1957⟩,⟨(R u57 Z2940 57),(R Z7695 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4494⟩,⟨⟨(R u71 Z1169 71),Z5447,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2177 108),(R Z6961 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3353,(R (R Z4810 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4847 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1317 90),(R Z5479 u107 107),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2310,Z7034,Z2310,Z2310⟩,Z3503⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z4976 u120 120),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5680,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2507,Z7243,Z2507,Z2507⟩,Z3833⟩,⟨⟨Z657,(R (R Z5105 u20 20) u84 84),Z657,Z657⟩,⟨Z1834,Z6714,Z1834,Z1834⟩,⟨(R (R Z2717 u84 84) u120 120),Z7463,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z956,(R Z5226 u107 107),Z956,Z956⟩,⟨(R u71 Z2019 71),Z6857,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7753 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4876 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1378,(R Z5523 u107 107),Z1378,Z1378⟩,⟨(R u62 Z2356 62),(R Z7072 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3609⟩,⟨⟨Z447,(R Z5012 u107 107),Z447,Z447⟩,⟨Z1723,Z5725,Z1723,Z1723⟩,⟨Z2584,Z7284,Z2584,Z2584⟩,Z3876⟩,⟨⟨(R Z702 u94 94),(R (R Z5136 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1863,Z6745,Z1863,Z1863⟩,⟨(R u62 Z2787 62),(R Z7578 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u117 Z1067 117),Z5266,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2078 u72 72),Z6890,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u108 Z3116 108),Z7830,(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1473 u61 61),Z5545,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2393 126),(R Z7131 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3675⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5034,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1755,Z5762,Z1755,Z1755⟩,⟨Z2619,(R Z7333 u28 28),Z2619,Z2619⟩,(R Z4010 u76 76)⟩,⟨⟨(R u96 Z787 96),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1924,Z6777,Z1924,Z1924⟩,⟨Z2881,(R Z7646 u28 28),Z2881,Z2881⟩,Z4340⟩,⟨⟨Z1118,(R Z5300 u120 120),Z1118,Z1118⟩,⟨Z2136,Z6921,Z2136,Z2136⟩,(R u126 (R u96 Z3303 96) 126),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4954,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1582 96),(R Z5574 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2454,(R Z7178 u28 28),Z2454,Z2454⟩,Z3759⟩,⟨⟨Z629,(R (R Z5068 u20 20) u84 84),Z629,Z629⟩,⟨Z1794,(R Z5800 u107 107),Z1794,Z1794⟩,⟨Z2667,Z7417,Z2667,Z2667⟩,Z4076⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1965,Z6823,Z1965,Z1965⟩,⟨(R (R u57 Z2948 57) u61 61),Z7730,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4520 u107 107)⟩,⟨⟨(R u71 Z1175 71),Z5454,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,Z6983,Z2209,Z2209⟩,Z3424,(R Z4816 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4821 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1248 57),(R Z5461 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2279 108),(R Z6995 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3439⟩,⟨⟨(R u71 Z332 71),Z4960,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1638 96),Z5656,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u108 Z2481 108),(R Z7192 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3775⟩,⟨⟨Z641,(R (R Z5091 u20 20) u84 84),Z641,Z641⟩,⟨(R Z1816 u107 107),Z5818,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2677,(R Z7445 u28 28),Z2677,Z2677⟩,Z4096⟩,⟨⟨(R u90 Z895 90),Z5210,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1972,Z6837,Z1972,Z1972⟩,⟨(R u121 Z2962 121),(R Z7738 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4854 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5486,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2320 u61 61),Z7046,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3524⟩,⟨⟨(R u65 Z415 65),Z4996,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1672 1),(R Z5695 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z7252 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨Z677,(R (R Z5110 u20 20) u84 84),Z677,Z677⟩,⟨(R u108 Z1846 108),Z6726,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u117 Z2755 117),Z7471,(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨(R Z968 u84 84),Z5233,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2042,Z6866,Z2042,Z2042⟩,⟨(R u121 Z3046 121),(R Z7766 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4883 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1392,Z5532,Z1392,Z1392⟩,⟨(R u62 Z2365 62),Z7077,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3632⟩,⟨⟨Z473,(R Z5018 u120 120),Z473,Z473⟩,⟨Z1739,Z5732,Z1739,Z1739⟩,⟨Z2596,(R Z7297 u28 28),Z2596,Z2596⟩,Z3882⟩,⟨⟨(R u71 Z739 71),(R (R Z5142 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6753,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7591 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4220 u107 107)⟩,⟨⟨Z1082,(R Z5277 u107 107),Z1082,Z1082⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,(R u62 Z3193 62),(R Z4749 u76 76)⟩⟩,⟨⟨⟨Z290,(R (R (R Z4918 u20 20) u84 84) u120 120),Z290,Z290⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5552 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u63 Z2404 63),Z7145,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3713⟩,⟨⟨(R Z545 u107 107),(R Z5044 u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1761,(R Z5771 u120 120),Z1761,Z1761⟩,⟨Z2651,(R Z7356 u28 28),Z2651,Z2651⟩,(R Z4022 u76 76)⟩,⟨⟨Z811,(R (R (R Z5163 u20 20) u84 84) u107 107),Z811,Z811⟩,⟨Z1945,Z6785,Z1945,Z1945⟩,⟨Z2897,Z7667,Z2897,Z2897⟩,Z4352⟩,⟨⟨(R Z1127 u94 94),Z5420,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2161,Z6937,Z2161,Z2161⟩,Z3326,(R Z4776 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4839 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5467,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z7000 u28 28),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,Z3447⟩,⟨⟨(R u8 (R u7 Z337 7) 8),Z4967,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u96 Z1649 96),Z5666,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2489,Z7199,Z2489,Z2489⟩,Z3823⟩,⟨⟨Z649,(R (R Z5095 u20 20) u84 84),Z649,Z649⟩,⟨Z1821,Z5826,Z1821,Z1821⟩,⟨Z2694,(R Z7450 u28 28),Z2694,Z2694⟩,Z4116⟩,⟨⟨(R u90 Z908 90),Z5214,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1976,(R Z6842 u28 28),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7742 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4866 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨(R Z2344 u125 125),Z7051,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3579⟩,⟨⟨(R u65 Z424 65),(R Z5003 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1695 65),Z5711,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z7265,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3863⟩,⟨⟨Z683,(R (R Z5128 u20 20) u84 84),Z683,Z683⟩,⟨(R u108 Z1853 108),Z6735,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7491 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1046 u5 5) u23 23) u53 53),Z5252,(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,⟨Z2047,Z6873,Z2047,Z2047⟩,⟨Z3071,Z7800,Z3071,Z3071⟩,Z4668⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4892 u76 76),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5536,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u126 Z2380 126),Z7101,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3649⟩,⟨⟨(R u90 Z485 90),(R Z5023 u107 107),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1746,(R Z5740 u120 120),Z1746,Z1746⟩,⟨Z2605,Z7308,Z2605,Z2605⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1902,Z6758,Z1902,Z1902⟩,⟨(R u126 Z2818 126),(R Z7596 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4244 u120 120)⟩,⟨⟨Z1090,(R Z5283 u107 107),Z1090,Z1090⟩,⟨(R u57 Z2097 57),Z6911,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3207 126),(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4926,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u62 Z1520 62),Z5559,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2431,Z7153,Z2431,Z2431⟩,Z3722⟩,⟨⟨Z557,(R (R Z5061 u20 20) u84 84),Z557,Z557⟩,⟨Z1765,(R Z5780 u120 120),Z1765,Z1765⟩,⟨Z2660,Z7367,Z2660,Z2660⟩,(R (R Z4040 u76 76) u120 120)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1953,Z6790,Z1953,Z1953⟩,⟨(R u57 Z2933 57),(R Z7691 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4474⟩,⟨⟨(R u71 Z1163 71),Z5429,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z6950,Z2171,Z2171⟩,Z3337,(R (R Z4781 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4843 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1279 121),(R Z5475 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z7011,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3491⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z4971,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5673 u107 107),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u108 Z2498 108),Z7224,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3829⟩,⟨⟨Z653,(R (R Z5100 u20 20) u84 84),Z653,Z653⟩,⟨Z1828,Z6245,Z1828,Z1828⟩,⟨(R Z2713 u120 120),Z7459,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5220,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2013 71),(R Z6847 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R Z7749 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4871 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1373,(R Z5500 u120 120),Z1373,Z1373⟩,⟨Z2348,Z7059,Z2348,Z2348⟩,Z3596⟩,⟨⟨(R u65 Z431 65),Z5007,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),(R Z5719 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z7275,Z2576,Z2576⟩,Z3873⟩,⟨⟨Z696,(R (R Z5132 u20 20) u84 84),Z696,Z696⟩,⟨(R u108 Z1859 108),Z6741,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2772,Z7513,Z2772,Z2772⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u117 Z1056 117),Z5261,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2058,Z6884,Z2058,Z2058⟩,⟨(R u108 Z3105 108),Z7815,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4909 u20 20) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1469 u61 61),(R Z5542 u107 107),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2388 126),Z7123,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3670⟩,⟨⟨Z497,Z5030,Z497,Z497⟩,⟨Z1752,(R Z5755 u107 107),Z1752,Z1752⟩,⟨(R Z2611 u122 122),(R Z7322 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z4002 u76 76)⟩,⟨⟨Z758,(R (R Z5152 u20 20) u84 84),Z758,Z758⟩,⟨(R u117 Z1911 117),(R Z6769 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2864 117),Z7631,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4332⟩,⟨⟨Z1108,Z5293,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6918,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z4760 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4931,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),Z5567,(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩,⟨(R Z2451 u127 127),Z7165,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3739⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5065 u20 20) u84 84),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5794 u107 107),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2664,Z7386,Z2664,Z2664⟩,Z4056⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1961,Z6812,Z1961,Z1961⟩,⟨(R u57 Z2945 57),(R Z7696 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4504 u120 120)⟩,⟨⟨(R u71 Z1171 71),Z5448,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z6965,Z2180,Z2180⟩,Z3412,(R Z4811 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4850 u76 76) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z1322 90),Z5481,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2313,Z7037,Z2313,Z2313⟩,Z3505⟩,⟨⟨Z387,Z4977,Z387,Z387⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5682,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u57 Z2509 57),(R Z7248 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3835⟩,⟨⟨Z663,(R (R (R Z5106 u20 20) u84 84) u107 107),Z663,Z663⟩,⟨Z1837,Z6720,Z1837,Z1837⟩,⟨(R (R Z2718 u84 84) u120 120),Z7465,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨Z958,Z5227,Z958,Z958⟩,⟨(R u71 Z2021 71),Z6858,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7754 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4610 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4877 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1388,Z5525,Z1388,Z1388⟩,⟨(R u62 Z2358 62),Z7073,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3610⟩,⟨⟨Z453,Z5013,Z453,Z453⟩,⟨Z1724,Z5726,Z1724,Z1724⟩,⟨Z2585,Z7285,Z2585,Z2585⟩,Z3878⟩,⟨⟨(R Z703 u94 94),(R (R Z5138 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u108 Z1864 108),Z6746,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u62 Z2789 62),Z7582,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z1070,Z5269,Z1070,Z1070⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z6891 u28 28),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u108 Z3117 108),Z7831,(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4913 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1487,Z5546,Z1487,Z1487⟩,⟨(R u126 Z2394 126),(R Z7132 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3707⟩,⟨⟨(R Z540 u76 76),Z5036,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1756,Z5763,Z1756,Z1756⟩,⟨Z2620,Z7334,Z2620,Z2620⟩,(R Z4012 u76 76)⟩,⟨⟨Z788,(R (R (R Z5158 u20 20) u84 84) u107 107),Z788,Z788⟩,⟨Z1925,Z6779,Z1925,Z1925⟩,⟨Z2884,(R Z7647 u28 28),Z2884,Z2884⟩,Z4342⟩,⟨⟨Z1121,Z5301,Z1121,Z1121⟩,⟨Z2145,(R Z6922 u28 28),Z2145,Z2145⟩,(R u126 (R u96 Z3306 96) 126),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4955,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1584 96),Z5575,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2463,Z7180,Z2463,Z2463⟩,Z3760⟩,⟨⟨Z631,(R (R (R Z5070 u20 20) u84 84) u120 120),Z631,Z631⟩,⟨Z1803,(R (R Z5804 u107 107) u120 120),Z1803,Z1803⟩,⟨Z2668,Z7421,Z2668,Z2668⟩,Z4080⟩,⟨⟨(R u65 Z856 65),(R (R Z5181 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1966,Z6824,Z1966,Z1966⟩,⟨(R u121 Z2955 121),(R Z7733 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4524⟩,⟨⟨Z1182,Z5456,Z1182,Z1182⟩,⟨(R Z2210 u44 44),Z6986,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3425,(R (R Z4817 u76 76) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25816 ok25816)
