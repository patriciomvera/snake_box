import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s32748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 56628003266595) (lf 9150593952646429409308) (lf 56628003266595) (lf 56628003266595)) (node (lf 1695823) (lf 828747002958528520) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 8781623047872106397734) (lf 1941613) (lf 1941613))) (node (node (lf 221195) (lf 128649974317067) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 8265105209906579554348) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 8781650052977196253192) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161204) (lf 999917870841004112) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (node (lf 4362592311) (lf 1035933474257322048) (lf 4362592311) (lf 4362592311)) (node (lf 6241869853) (lf 7453376395475658784780) (lf 6241869853) (lf 6241869853)) (lf 3195163)) (node (node (lf 990879889489084556) (lf 125358687682646) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 47834058006599) (lf 8634112172065223917654) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772442787) (lf 972859988790345750) (lf 15772442787) (lf 15772442787)) (lf 3342673))) (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 58827026571307) (lf 1117002666804314152) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 7969741112153366380552) (lf 16040845519) (lf 16040845519)) (node (lf 7449927727) (lf 7969903263730184568880) (lf 7449927727) (lf 7449927727))) (node (node (lf 774698310208405636) (lf 900825487650652224) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751766673) (lf 9150611975841031946284) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653068487) (lf 5682272791614206427148) (lf 135804653068487) (lf 135804653068487)) (lf 2105565)) (node (node (lf 14295408787) (lf 15435874344) (lf 14295408787) (lf 14295408787)) (node (lf 1441187618913386528) (lf 8634031099575349706824) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690001951) (lf 7969714097152671875092) (lf 53332690001951) (lf 53332690001951)) (lf 3309863)) (node (node (lf 12819112095) (lf 128658296356966) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489704943750) (lf 9150639026026098540640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 56631493189671) (lf 828753601639006240) (lf 56631493189671) (lf 56631493189671)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 15301927012) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350157) (lf 1117021358502264872) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 8781442887394336833544) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 999910180299456586) (lf 958547) (lf 958547))) (node (node (lf 1433745) (lf 1035937874518523976) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 1008906378532306998) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 7453205258689818394636) (lf 53332287332425) (lf 53332287332425)) (lf 3227907)) (node (node (lf 819742003734659206) (lf 116560447045686) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5570617411) (lf 9150611991234194735176) (lf 5570617411) (lf 5570617411)) (node (lf 1843297) (lf 7969876226739257507860) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 10625756967207516225552) (lf 8633850931400998748188) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 110514274869385) (lf 6493884492663606050824) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 7969876233336327274528) (lf 127008828350631) (lf 127008828350631)) (lf 3408231))) (node (node (node (lf 1122439) (lf 864776894657298443) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 8191237149027105013768) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147495) (lf 8191264203610218119236) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 123151745499147) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220062870) (lf 8633977051981774651456) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9150593986187843240136) (lf 7231916387398939181068) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3162383)) (node (node (lf 18143888187405) (lf 117661166649416) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778593349) (lf 8486529211176512684116) (lf 6778593349) (lf 6778593349)) (node (lf 1013431976714764448) (lf 7969786155846221561878) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162439)) (node (node (lf 1368227) (lf 7822320292945868685340) (lf 1368227) (lf 1368227)) (node (lf 113263322349706) (lf 7305577260705321746440) (lf 113263322349706) (lf 113263322349706)) (node (lf 1925227) (lf 909828290939273254) (lf 1925227) (lf 1925227)) (lf 3375481)))) (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 9150638988642703196188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449747535) (lf 8191047997842755108872) (lf 7449747535) (lf 7449747535)) (node (lf 893029) (lf 7969885246033140170794) (lf 893029) (lf 893029))) (node (node (lf 1269899) (lf 94564040146955) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 9150548925446248644652) (lf 16040583343) (lf 16040583343)) (node (lf 122610110882003) (lf 6124985642184786214924) (lf 122610110882003) (lf 122610110882003)) (lf 16712130777)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (node (lf 12953575599) (lf 8486511185782886891584) (lf 12953575599) (lf 12953575599)) (node (lf 761941) (lf 909804095912099852) (lf 761941) (lf 761941)) (lf 3375389)) (node (node (lf 2214846491) (lf 15033172058) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 1053965465221333082) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603345246266892386) (lf 7969714100451206758426) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3473749))) (node (node (node (lf 1204363) (lf 12885426187) (lf 1204363) (lf 1204363)) (node (lf 10994736874783114616842) (lf 1035945568885194792) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6510223433) (lf 828755799051681800) (lf 6510223433) (lf 6510223433)) (node (lf 16040943791) (lf 891817192172601406) (lf 16040943791) (lf 16040943791))) (node (node (lf 253969) (lf 105559156588555) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 8412580088802280210486) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8191327264458147414166) (lf 7969669056758351577100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 210014640652382)) (node (node (lf 14295408773) (lf 105564659515436) (lf 14295408773) (lf 14295408773)) (node (lf 106115288670369) (lf 8634040106774604464200) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376087583) (lf 8781397857995132813332) (lf 6376087583) (lf 6376087583)) (lf 3457321)) (node (node (lf 14966579355) (lf 900805692213231644) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 666607519493423112) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219110) (lf 828759099197227040) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 15435874315) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 8264961094718503436332) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 101164197216264) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 1071975470918910040) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 1117002667811340360) (lf 1695883) (lf 1695883)) (node (lf 135802505339063) (lf 8412724203990356328502) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691792317210438565960) (lf 7453232280287582666764) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3449251)) (node (node (lf 1269787) (lf 128655075131446) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 8265105231896812109908) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 909808493958610964) (lf 53332287299617) (lf 53332287299617)) (lf 3522871)) (node (node (lf 123708011454621) (lf 819740900128636956) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564270277) (lf 7453115184498247565320) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 8191264183819008819232) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441003))) (node (node (node (lf 40134926016521) (lf 85767946993675) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449485359) (lf 8412616112101741101100) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 7969885227341442498568) (lf 119311307415701) (lf 119311307415701)) (node (lf 974935) (lf 8191327254005001420868) (lf 974935) (lf 974935))) (node (node (lf 5436088337) (lf 1026943867054456843) (lf 5436088337) (lf 5436088337)) (node (lf 16711688377) (lf 8265096213702441074752) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454570696) (lf 7969786150348663422988) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3293455)) (node (node (lf 88521223397525) (lf 126457259802696) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853827) (lf 9150621005030519259220) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 972878684648833046) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 15235080355) (lf 9150485866255372320796) (lf 15235080355) (lf 15235080355)) (node (lf 5436432453) (lf 8191020976244990836744) (lf 5436432453) (lf 5436432453)) (node (lf 13355929156955920744490) (lf 1071957877524906022) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 9060024331) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 100061598367784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 720650712538939400) (lf 6375989319) (lf 6375989319)) (node (lf 15906726117) (lf 891813893100847152) (lf 15906726117) (lf 15906726117))) (node (node (lf 3020038157) (lf 1053936880133685292) (lf 3020038157) (lf 3020038157)) (node (lf 35737416605737) (lf 1053936877918961708) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804653084887) (lf 7010429357724455305228) (lf 135804653084887) (lf 135804653084887)) (lf 17249018041)) (node (node (lf 14161240211) (lf 12214255656) (lf 14161240211) (lf 14161240211)) (node (lf 12819292319) (lf 8634103152771341254720) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 972854491232206860) (lf 15101304989) (lf 15101304989)) (lf 3211553)) (node (node (lf 2080595991) (lf 16643981402) (lf 2080595991) (lf 2080595991)) (node (lf 127008023060679) (lf 1117018059967332442) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789637) (lf 7969759136447480545306) (lf 15369789637) (lf 15369789637)) (lf 3490135))) (node (node (node (lf 1597587) (lf 14227767307) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 126450683035688) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 765686708812726280) (lf 1728595) (lf 1728595)) (node (lf 16040960177) (lf 107764488208452) (lf 16040960177) (lf 16040960177))) (node (node (lf 647179) (lf 1053947873035026443) (lf 647179) (lf 647179)) (node (lf 1507476) (lf 9150485880549023481910) (lf 1507476) (lf 1507476)) (node (lf 9076798001593970114710) (lf 828747003226963980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105593)) (node (node (lf 10256632915856606773254) (lf 11543461932) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 869299194036617376) (lf 1035937872303833160) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025162959) (lf 8781415872393642328084) (lf 123710025162959) (lf 123710025162959)) (lf 3244331)) (node (node (lf 1318945) (lf 1116978477548240924) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 999876090942701580) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007335) (lf 909828290536620064) (lf 15504007335) (lf 15504007335)) (lf 3514795))) (node (node (node (lf 1220741) (lf 15704612970) (lf 1220741) (lf 1220741)) (node (lf 11611234445) (lf 7379562415175108132908) (lf 11611234445) (lf 11611234445)) (node (lf 102762974726248130400632900) (lf 7305766411889671651336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 8191327250706466537534) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 1053958868151468043) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 9150611981338590085174) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 6494019602851450667020) (lf 136903762043093) (lf 136903762043093)) (lf 3178761)) (node (node (lf 10671595675) (lf 117660629778496) (lf 10671595675) (lf 10671595675)) (node (lf 15235342531) (lf 1026937269984641108) (lf 15235342531) (lf 15235342531)) (node (lf 12986944727638820388896) (lf 828750302432985110) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309887)) (node (node (lf 1008911880453079196) (lf 7379562406379015110684) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 972888033719779464) (lf 5534689829625983565832) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2040039) (lf 828755801064947750) (lf 2040039) (lf 2040039)) (lf 3244399))) (node (node (node (lf 9740205152083120300038) (lf 1053928081825431563) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228243495) (lf 7896161321232462676012) (lf 4228243495) (lf 4228243495)) (node (lf 972894631594852500) (lf 7969903241739952013320) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130775) (lf 8781560015069509140550) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879456909) (lf 1053967664244621323) (lf 11879456909) (lf 11879456909)) (node (lf 1556634) (lf 9150539929242110165056) (lf 1556634) (lf 1556634)) (node (lf 12765570287955625000986) (lf 101164465651724) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227925)) (node (node (lf 121506572230805) (lf 14227816532) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377182341) (lf 1035945568885227606) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 7453367393773962166294) (lf 15504023779) (lf 15504023779)) (lf 3375437)) (node (node (lf 1417349) (lf 8634040082585348653084) (lf 1417349) (lf 1417349)) (node (lf 7315529797) (lf 7231799291609604079624) (lf 7315529797) (lf 7315529797)) (node (lf 131407411962059) (lf 882796791798988838) (lf 131407411962059) (lf 131407411962059)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 954873077803057192) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 7231871349203642138632) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 7305793455477668479024) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 100061598367755) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681310224) (lf 8634085127377715462188) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135804250415255) (lf 666609716033650700) (lf 135804250415255) (lf 135804250415255)) (lf 892989)) (node (node (lf 10182981046450943836164) (lf 14362001448) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356162593) (lf 954873078205808712) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 7231817312605183361044) (lf 53332690034775) (lf 53332690034775)) (lf 3162407)) (node (node (lf 6375596055) (lf 136354475212896) (lf 6375596055) (lf 6375596055)) (node (lf 7896134315035445444742) (lf 8486529217773582450784) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941733) (lf 7969876230037792391194) (lf 1941733) (lf 1941733)) (lf 3359067))) (node (node (node (lf 872488965) (lf 1138778) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 1035951066443415592) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 7305703361494888349704) (lf 6107619411) (lf 6107619411)) (node (lf 1941681) (lf 108863999836230) (lf 1941681) (lf 1941681))) (node (node (lf 81605370723245044590002182) (lf 109960223211592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 8412670160794827784246) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 7969687071156861091852) (lf 66526426882133) (lf 66526426882133)) (lf 2105537)) (node (node (lf 84023517546408279781031942) (lf 128654404042796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1153027619828400288) (lf 8634085142770878251080) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123160269340830) (lf 8781442893991406600212) (lf 123160269340830) (lf 123160269340830)) (lf 3440941)) (node (node (lf 53330676293661) (lf 774704903854850076) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460473106039095364) (lf 5460866824533992112136) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781959) (lf 7305766425083811184672) (lf 16577781959) (lf 16577781959)) (lf 3457381))) (node (node (node (lf 73735) (lf 16644137080) (lf 73735) (lf 73735)) (node (lf 15906250925) (lf 8265006130714777223212) (lf 15906250925) (lf 15906250925)) (node (lf 102762974726248130400518164) (lf 7305793433487435923464) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958565) (lf 8191246189211708604484) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 1053959967663112203) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311014) (lf 7822320312737077985344) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123709622493385) (lf 7453250294686092181516) (lf 123709622493385) (lf 123709622493385)) (lf 3293449)) (node (node (lf 18143888236565) (lf 126456722931776) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 8412724220483030745172) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 7305658333195195957270) (lf 123710025179297) (lf 123710025179297)) (lf 3473729)) (node (node (lf 1335331) (lf 8412580074508629049372) (lf 1335331) (lf 1335331)) (node (lf 7181262915) (lf 6493920521460625080328) (lf 7181262915) (lf 7181262915)) (node (lf 1876169) (lf 828759099599880230) (lf 1876169) (lf 1876169)) (lf 3482023))) (node (node (node (lf 109960357789828) (lf 6040125451) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702695) (lf 8486457131592242069548) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 999873890375827464) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577650871) (lf 8191327255104513048646) (lf 16577650871) (lf 16577650871))) (node (node (lf 792721505079361672) (lf 100066027552796) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4362575917) (lf 8634040102376557953088) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 7305793435686459179020) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 121506840682637) (lf 128657088397396) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670170696942895236) (lf 8486511197877514797142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772475619) (lf 7969885235038023893014) (lf 15772475619) (lf 15772475619)) (lf 3178833)) (node (node (lf 1368103) (lf 1053928081825939484) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802479684) (lf 8191029983444245594120) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1071986469458690218) (lf 8781541983078813581350) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3441021))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 8486529180390187106332) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 7305604282303086018568) (lf 5436465227) (lf 5436465227)) (node (lf 7315742821) (lf 7969786166841337839658) (lf 7315742821) (lf 7315742821))) (node (node (lf 352267) (lf 900814492534374444) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 8412679162496524402732) (lf 16040452267) (lf 16040452267)) (node (lf 65426780905495) (lf 5534689831825006821388) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693419988264583256) (lf 1071975465952673872) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3422740499) (lf 10469720092) (lf 3422740499) (lf 3422740499)) (node (lf 4228309023) (lf 1053947873035239488) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 891789697402585100) (lf 6510321749) (lf 6510321749)) (lf 3244315)) (node (node (lf 990878240020267148) (lf 126458199326806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 9150639020528540401750) (lf 56630687899719) (lf 56630687899719)) (node (lf 8634112179769926238370) (lf 999881586957221910) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375445))) (node (node (node (lf 1204359) (lf 12214919222) (lf 1204359) (lf 1204359)) (node (lf 58826892337187) (lf 116554273030184) (lf 58826892337187) (lf 58826892337187)) (node (lf 1071978770998051014) (lf 8191102041038283653128) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13503516619794991923246) (lf 972874282441506864) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774704907479523466) (lf 900825483422728203) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953460909) (lf 8634112148975479734316) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 7231799293808627335180) (lf 122609976533143) (lf 122609976533143)) (lf 1941725)) (node (node (lf 10537312389) (lf 15704342568) (lf 10537312389) (lf 10537312389)) (node (lf 106115691389105) (lf 9150539933640156676168) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338127) (lf 828753600833699860) (lf 6510338127) (lf 6510338127)) (lf 3326247)) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 8634112179761805312100) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 7305658338692754096160) (lf 61029808136231) (lf 61029808136231)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 15301640203) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 7379517379178834346028) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134467) (lf 855785093397463048) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 118759604551760) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 1053952273028038728) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503480342) (lf 1026920777310224438) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769429) (lf 7969714092754625363980) (lf 66526963769429) (lf 66526963769429)) (lf 3260675)) (node (node (lf 963857191810515078) (lf 12214550582) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6644359235) (lf 9150620998433449492552) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 891794095449096212) (lf 53332690018385) (lf 53332690018385)) (lf 3244337)) (node (node (lf 123705863954589) (lf 9150359765465805717532) (lf 123705863954589) (lf 123705863954589)) (node (lf 14564270279) (lf 828739306377019400) (lf 14564270279) (lf 14564270279)) (node (lf 135805726941383) (lf 891800692518862880) (lf 135805726941383) (lf 135805726941383)) (lf 3457383))) (node (node (node (lf 1237127) (lf 954848888546885643) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 7822320301741961707564) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 8781532959386884407304) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 972885277557784644) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 125351037190155) (lf 3288473609) (lf 3288473609)) (node (lf 12953526455) (lf 9150485886046581620800) (lf 12953526455) (lf 12953526455)) (node (lf 1008925627905638600) (lf 7305703363693911605260) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3211535)) (node (node (lf 51129505521677) (lf 13422510152) (lf 51129505521677) (lf 51129505521677)) (node (lf 55531042054213) (lf 8634103163766457532500) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564941984) (lf 855785094336987158) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211591)) (node (node (lf 1400995) (lf 8265042150715703230492) (lf 1400995) (lf 1400995)) (node (lf 128656686538890) (lf 7453151213295266594824) (lf 128656686538890) (lf 128656686538890)) (node (lf 61030076604459) (lf 101166210482214) (lf 61030076604459) (lf 61030076604459)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 900814488306286632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 828750301493461000) (lf 5302214727) (lf 5302214727)) (node (lf 7315693613) (lf 8781623050071129653290) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400971) (lf 1008900880973791243) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 1008900880974168108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748167) (lf 6272559594774731063308) (lf 119311441748167) (lf 119311441748167)) (lf 16712130745)) (node (node (lf 14161191059) (lf 128653330300956) (lf 14161191059) (lf 14161191059)) (node (lf 12953575583) (lf 8634085138372831739968) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 7969903243938975268876) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 2214846487) (lf 15301640282) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 1117015860944044122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603345245797105732) (lf 828753601236353050) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3490133))) (node (node (node (lf 1335435) (lf 13422878792) (lf 1335435) (lf 1335435)) (node (lf 10994736874783047434250) (lf 1117010363385823272) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223377) (lf 7231889363602151653384) (lf 6510223377) (lf 6510223377)) (node (lf 16040911055) (lf 972881985465417790) (lf 16040911055) (lf 16040911055))) (node (node (lf 647185) (lf 1008911878707740736) (lf 647185) (lf 647185)) (node (lf 3691405347) (lf 7822320307239519846454) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 6125012663782550487052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210014640652350)) (node (node (lf 954848892909928580) (lf 109962706092076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197695665) (lf 9150548940839411433544) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376054863) (lf 6494019607249497178132) (lf 6376054863) (lf 6376054863)) (lf 3522857)) (node (node (lf 12819095703) (lf 85767947091996) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 666609718516678668) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400238163494748198) (lf 7305703374689027883040) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 15704342535) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 8412535047308448284716) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 46734814781461) (lf 972878683709308936) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 7305793463174249873470) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 116554273030155) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 8486511180285328752694) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498056) (lf 7969741114352389636108) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3514795)) (node (node (lf 50029859676187) (lf 136351656640566) (lf 50029859676187) (lf 50029859676187)) (node (lf 15235326147) (lf 8412679184486756958292) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 972858889278717972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162431)) (node (node (lf 123708011454609) (lf 8264961085922410414108) (lf 123708011454609) (lf 123708011454609)) (node (lf 119310502109321) (lf 630578719991365640) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892581) (lf 972865486348484640) (lf 1892581) (lf 1892581)) (lf 3457387))) (node (node (node (lf 9740061023700435124228) (lf 1008892087498440732) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 8486403088396713525292) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 8191246156226359771144) (lf 121510330671253) (lf 121510330671253)) (node (lf 974903) (lf 8781623064364780814404) (lf 974903) (lf 974903))) (node (node (lf 5436219409) (lf 1035951068658057312) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 8412670166292385923136) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454554312) (lf 882806691430170636) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326223)) (node (node (lf 88521223397517) (lf 128656283091016) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 9150639019429028773972) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 7305766419586253045782) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 15235113123) (lf 8486457122796149047324) (lf 15235113123) (lf 15235113123)) (node (lf 7315529803) (lf 8781316786604770230280) (lf 7315529803) (lf 7315529803)) (node (lf 13355938164155175485482) (lf 7231979452087373643814) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 100064618266635) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 1008906378532012072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 7969714090555602108424) (lf 7449731143) (lf 7449731143)) (node (lf 15906726061) (lf 101166881570864) (lf 15906726061) (lf 15906726061))) (node (node (lf 3020136461) (lf 864791188308672523) (lf 3020136461) (lf 3020136461)) (node (lf 26941055115281) (lf 1116987273641672748) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610110881943) (lf 7231790286609372577804) (lf 122610110881943) (lf 122610110881943)) (lf 16711884985)) (node (node (lf 945840594210685075) (lf 12885426216) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 864796144030826654) (lf 9150620994035402981440) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 8191327223218675843084) (lf 14832803997) (lf 14832803997)) (lf 3244321)) (node (node (lf 4228112411) (lf 125359358771296) (lf 4228112411) (lf 4228112411)) (node (lf 118211393151171) (lf 1053968763756265562) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 909828290133966874) (lf 1876195) (lf 1876195)) (lf 3178841))) (node (node (node (lf 1597603) (lf 14362402902) (lf 1597603) (lf 1597603)) (node (lf 15772016811) (lf 128649974726696) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 8191120055436793167880) (lf 5839167571) (lf 5839167571)) (node (lf 2105583) (lf 972885284000301124) (lf 2105583) (lf 2105583))) (node (node (lf 385055) (lf 954873077803057159) (lf 385055) (lf 385055)) (node (lf 1499191) (lf 7896161326730020814902) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7231817308207136849932) (lf 1777753) (lf 1777753)) (lf 17249018081)) (node (node (lf 10256777031044682629126) (lf 123156845821996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1153027620231119024) (lf 1053952271081750600) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025162911) (lf 7231916391796985692180) (lf 123710025162911) (lf 123710025162911)) (lf 3309867)) (node (node (lf 35736342749213) (lf 7379472334386467536924) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120437257) (lf 101165808132128) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 101165807829024) (lf 16577847527) (lf 16577847527)) (lf 3375461))) (node (node (node (lf 13221666949) (lf 16643981319) (lf 13221666949) (lf 13221666949)) (node (lf 15906218155) (lf 7822284272944942678060) (lf 15906218155) (lf 15906218155)) (node (lf 102762974726248130400632852) (lf 855758701360300040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 7453376426261984362564) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 1117009264881107028) (lf 1695903) (lf 1695903)) (node (lf 135802505322647) (lf 8634112154473037873206) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509769) (lf 828755799320117260) (lf 123709622509769) (lf 123709622509769)) (lf 3211529)) (node (node (lf 10537361555) (lf 12885639232) (lf 10537361555) (lf 10537361555)) (node (lf 14161633475) (lf 1035944469373599828) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 7305631311597431685142) (lf 123710025212121) (lf 123710025212121)) (lf 3350935)) (node (node (lf 8265006124671624773776) (lf 7822284264148849655836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 5682263782215928414216) (lf 1663051) (lf 1663051)) (node (lf 1892553) (lf 7305676356389798494246) (lf 1892553) (lf 1892553)) (lf 3285391))) (node (node (node (lf 79174032212100) (lf 1116978478555529244) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 954857685043019820) (lf 7449468967) (lf 7449468967)) (node (lf 990909030104334484) (lf 8191264170624869285896) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130743) (lf 972886377069412422) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 1117018060974129252) (lf 10805715081) (lf 10805715081)) (node (lf 12752076954) (lf 963875879414054976) (lf 12752076954) (lf 12752076954)) (node (lf 12765570287955624935450) (lf 972878683977744396) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162391)) (node (node (lf 121506572230797) (lf 123159530176596) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276696404162) (lf 1053959967663145046) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15772459235) (lf 882787995705966614) (lf 15772459235) (lf 15772459235)) (lf 3391821)) (node (node (lf 1876141) (lf 1008892084881145884) (lf 1876141) (lf 1876141)) (node (lf 5436383245) (lf 7305586267904576503816) (lf 5436383245) (lf 5436383245)) (node (lf 131407411962027) (lf 7969876236634862157862) (lf 131407411962027) (lf 131407411962027)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 1105960) (lf 1138821) (lf 1138821)) (node (lf 162730942472230) (lf 963880277192015912) (lf 162730942472230) (lf 162730942472230)) (node (lf 16040714443) (lf 7305658325498614562824) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 882802289357127728) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 1008906381149601846) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 9150593961442522431532) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 7969660049559096819724) (lf 122609976631495) (lf 122609976631495)) (lf 761917)) (node (node (lf 1243039678052057092) (lf 737320) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1441187619047702576) (lf 8265096218100487585864) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338139) (lf 7453178241490100633620) (lf 6510338139) (lf 6510338139)) (lf 3211559)) (node (node (lf 6375858207) (lf 126459138850916) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 8634103170363527299168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876165) (lf 8781541976481743814682) (lf 1876165) (lf 1876165)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 15033491552) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 1117015860944044072) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107586579) (lf 7453277314084833198088) (lf 6107586579) (lf 6107586579)) (node (lf 2105521) (lf 972886383511928902) (lf 2105521) (lf 2105521))) (node (node (lf 1187979) (lf 1008916276754251848) (lf 1187979) (lf 1187979)) (node (lf 65424633159703) (lf 8486457137089800208438) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 828750301761896460) (lf 53332287348809) (lf 53332287348809)) (lf 17248821441)) (node (node (lf 118208171532435) (lf 136350985551916) (lf 118208171532435) (lf 118208171532435)) (node (lf 1597507) (lf 9150593976835685220424) (lf 1597507) (lf 1597507)) (node (lf 123160269275294) (lf 101165002522644) (lf 123160269275294) (lf 123160269275294)) (lf 3457325)) (node (node (lf 53330676293649) (lf 8264916049926136627228) (lf 53330676293649) (lf 53330676293649)) (node (lf 12101460473106039078920) (lf 5682227753418909384712) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577781927) (lf 7969849211738563002400) (lf 16577781927) (lf 16577781927)) (lf 3506533))) (node (node (node (lf 188423) (lf 85764591550475) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 8412580083304722071596) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237843) (lf 7453367386077380771848) (lf 121510599237843) (lf 121510599237843)) (node (lf 958549) (lf 8781541999571487998020) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 1053959969877868630) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974287310998) (lf 900825484630753344) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 136904298930389) (lf 7969759128750899150860) (lf 136904298930389) (lf 136904298930389)) (lf 3326217)) (node (node (lf 18143888236557) (lf 128655746220096) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899512387) (lf 8486511196778003169364) (lf 4899512387) (lf 4899512387)) (node (lf 123709890961569) (lf 7969759134248457289750) (lf 123709890961569) (lf 123709890961569)) (lf 3506497)) (node (node (lf 2886000675) (lf 8486367050803601473564) (lf 2886000675) (lf 2886000675)) (node (lf 7181393995) (lf 828743704423596040) (lf 7181393995) (lf 7181393995)) (node (lf 16711983305) (lf 855785095410728998) (lf 16711983305) (lf 16711983305)) (lf 3359091))) (node (node (node (lf 109960827576452) (lf 123154362794024) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819243183) (lf 8634031084182186917932) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 1071931485487497224) (lf 52232775720983) (lf 52232775720983)) (node (lf 1117028512710705334) (lf 8781623065464292442182) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (node (lf 4362575901) (lf 9150548936441364922432) (lf 4362575901) (lf 4362575901)) (node (lf 6510321755) (lf 7453367388276404027404) (lf 6510321755) (lf 6510321755)) (lf 3293463)) (node (node (lf 121506572181645) (lf 136353669906516) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 9150593984532266614870) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007363) (lf 8781541974282720559126) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 30239724216359) (lf 1116978477548650524) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285802479628) (lf 8781325793804024987656) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1071986469458493610) (lf 7969903258232626429990) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 8634112140179386712092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 7453178234893030866952) (lf 5436465223) (lf 5436465223)) (node (lf 893035) (lf 7305793452179133595690) (lf 893035) (lf 893035))) (node (node (lf 614411) (lf 900814488306286603) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 8486466138791496826924) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 5682263784414951669772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 206716307144792)) (node (node (lf 5570224147) (lf 123155772080156) (lf 5570224147) (lf 5570224147)) (node (lf 11732417495893667069982) (lf 1116998268757950528) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 794717) (lf 8191246158425383026700) (lf 794717) (lf 794717)) (lf 3277083)) (node (node (lf 990879889489035404) (lf 128657222615126) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98530627489893313900199942) (lf 1026943867054456922) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 7231844337501482516506) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 1335431) (lf 12214255627) (lf 1335431) (lf 1335431)) (node (lf 10994466657705893576714) (lf 1008922871206674472) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6510223439) (lf 8781397851398063046664) (lf 6510223439) (lf 6510223439)) (node (lf 16040943847) (lf 8191327243009885143088) (lf 16040943847) (lf 16040943847))) (node (node (lf 774704907278172292) (lf 954868679756480523) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879686289) (lf 9150638997438796218412) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 7453160222693544607756) (lf 135804653068439) (lf 135804653068439)) (lf 17181802716)) (node (node (lf 117108525670533) (lf 16643981352) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691389089) (lf 963880277460566088) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510338079) (lf 7231871355800711905300) (lf 6510338079) (lf 6510338079)) (lf 3408169)) (node (node (lf 10671579287) (lf 136355146301546) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 9150621013826612281444) (lf 44535120453701) (lf 44535120453701)) (node (lf 65427854647335) (lf 747685504442744864) (lf 65427854647335) (lf 65427854647335)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 15301959780) (lf 10000343173) (lf 10000343173)) (node (lf 11068316686594672508940) (lf 7822239236948668891180) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14430134419) (lf 882806691161735176) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 122058139484240) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 1053952271081603083) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 1053942375477100598) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 6272640659568023879692) (lf 66526426865737) (lf 66526426865737)) (lf 3318163)) (node (node (lf 963870386419851398) (lf 123157516910646) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13356277955) (lf 9150639012831959007304) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 7969885233938512265236) (lf 53332690018337) (lf 53332690018337)) (lf 3309873)) (node (node (lf 123708011454623) (lf 7379517370382741323804) (lf 123708011454623) (lf 123708011454623)) (node (lf 119310502125705) (lf 7231754255613330292744) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143297191) (lf 8781541979780278698016) (lf 131407143297191) (lf 131407143297191)) (lf 3359083))) (node (node (node (lf 1368199) (lf 963856091224653852) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 900814489514475564) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 7453376393276635529224) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147447) (lf 999906875724660804) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 128649974726667) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 7896161332227578953792) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570708) (lf 7453277316283856453644) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244303)) (node (node (lf 85837127663781805736280076) (lf 123158724870216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6778691653) (lf 9150611997831264501844) (lf 6778691653) (lf 6778691653)) (node (lf 1153045214564909216) (lf 891813891356016662) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227975)) (node (node (lf 1859747) (lf 8412616103305648078876) (lf 1859747) (lf 1859747)) (node (lf 128656485138570) (lf 666607517010395144) (lf 128656485138570) (lf 128656485138570)) (node (lf 13355938164705535475786) (lf 972878685722574886) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3424633)))) (node (node (node (node (lf 286731) (lf 3539327) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 94564040146984) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 7231844327605877866504) (lf 6375989323) (lf 6375989323)) (node (lf 892973) (lf 855785096081817648) (lf 892973) (lf 892973))) (node (node (lf 1663115) (lf 1026915282369413164) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 1026915279752085548) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 6493920523659648335884) (lf 119311441748119) (lf 119311441748119)) (lf 136905775325369)) (node (node (lf 10403111059) (lf 136349911810076) (lf 10403111059) (lf 10403111059)) (node (lf 106115691372703) (lf 9150593972437638709312) (lf 106115691372703) (lf 106115691372703)) (node (lf 761885) (lf 8191264172823892541452) (lf 761885) (lf 761885)) (lf 3490077)) (node (node (lf 4228128799) (lf 15435874394) (lf 4228128799) (lf 4228128799)) (node (lf 118210990497987) (lf 1035953265466703962) (lf 118210990497987) (lf 118210990497987)) (node (lf 1603345246266892356) (lf 828755800259641370) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3359063))) (node (node (node (lf 1597579) (lf 13422911560) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 123151745499176) (lf 11745468587) (lf 11745468587)) (node (lf 53331750363153) (lf 7305676339897124077576) (lf 53331750363153) (lf 53331750363153)) (node (lf 1076488969238724782) (lf 891820490707484740) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 253963) (lf 1008911876090232843) (lf 253963) (lf 253963)) (node (lf 3691405331) (lf 7896107283534492270646) (lf 3691405331) (lf 3691405331)) (node (lf 9076770979996205891734) (lf 6272586616372495335436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 210014640521278)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (node (lf 141300197695649) (lf 1008916274136957000) (lf 141300197695649) (lf 141300197695649)) (node (lf 6376054815) (lf 7305676346494193844244) (lf 6376054815) (lf 6376054815)) (lf 3162411)) (node (node (lf 14966579351) (lf 1008892084880736284) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 747674511809495052) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911075) (lf 882806692772347936) (lf 16040911075) (lf 16040911075)) (lf 3440993))) (node (node (node (lf 1155205) (lf 15704580202) (lf 1155205) (lf 1155205)) (node (lf 11068532865974057410572) (lf 8486322023603420708908) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 51133264076869) (lf 999900281473581064) (lf 51133264076869) (lf 51133264076869)) (node (lf 13651122103079349665842) (lf 882809985938522174) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433735) (lf 1026937272333533268) (lf 1433735) (lf 1433735)) (node (lf 135802102669479) (lf 9150593966940080570422) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 8191102043237306908684) (lf 123709622509781) (lf 123709622509781)) (lf 3547567)) (node (node (lf 10404098780955983101962) (lf 109964048269376) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624729795) (lf 9150548947436481200212) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 999880487445594132) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244351)) (node (node (lf 864779649745649808) (lf 8412535038512355262492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490495625) (lf 7969624018563054534664) (lf 13490495625) (lf 13490495625)) (node (lf 16711999717) (lf 8191327234213792120864) (lf 16711999717) (lf 16711999717)) (lf 3506539))) (node (node (node (lf 9740205138888510980100) (lf 1008892084880637963) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 8633977040986658373676) (lf 4228243499) (lf 4228243499)) (node (lf 990910679573217476) (lf 8781541966586139164680) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986798647) (lf 909835981749305414) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940489) (lf 1053965465221333003) (lf 9731940489) (lf 9731940489)) (node (lf 12819194011) (lf 8486457142587358347328) (lf 12819194011) (lf 12819194011)) (node (lf 52232909840411) (lf 891813890684928012) (lf 52232909840411) (lf 52232909840411)) (lf 3178773)) (node (node (lf 121506840682651) (lf 136352864600136) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377215173) (lf 1008923970718351446) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 7969849206241004863510) (lf 7181475939) (lf 7181475939)) (lf 3457353)) (node (node (lf 1417379) (lf 9150539909450900865052) (lf 1417379) (lf 1417379)) (node (lf 5436432397) (lf 6272568599774962565128) (lf 5436432397) (lf 5436432397)) (node (lf 130307900334283) (lf 7969849215037097885734) (lf 130307900334283) (lf 130307900334283)) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 117656804573195) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 900825483422728232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 6494001586253917896712) (lf 7449862223) (lf 7449862223)) (node (lf 1941733) (lf 972878686393663536) (lf 1941733) (lf 1941733))) (node (node (lf 80999653353768227677749252) (lf 900819990092513334) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 8412724198492798189612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804250415303) (lf 7305577262904345001996) (lf 135804250415303) (lf 135804250415303)) (lf 1153058410315055288)) (node (node (lf 1220629) (lf 13422362664) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 9150639008433912496192) (lf 1581121) (lf 1581121)) (node (lf 123160135106716) (lf 8781623033578455236620) (lf 123160135106716) (lf 123160135106716)) (lf 3277089)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 1117019159478976602) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789637) (lf 7305793443383040573466) (lf 15369789637) (lf 15369789637)) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 1106010) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15771984035) (lf 136347495645224) (lf 15771984035) (lf 15771984035)) (node (lf 6107603027) (lf 828759097586614280) (lf 6107603027) (lf 6107603027)) (node (lf 1958065) (lf 999906881764573252) (lf 1958065) (lf 1958065))) (node (node (lf 647199) (lf 954873077803057163) (lf 647199) (lf 647199)) (node (lf 34638307680279) (lf 954863182601158710) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348821) (lf 7305604284502109274124) (lf 53332287348821) (lf 53332287348821)) (lf 17249018049)) (node (node (lf 10256777044238822162438) (lf 125355869110316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1153027620231119008) (lf 1117002666804461640) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123160269340878) (lf 7453277320681902964756) (lf 123160269340878) (lf 123160269340878)) (lf 3326251)) (node (node (lf 53330676293663) (lf 7822194192156302082076) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933166948361) (lf 107759991914564) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 972878685319921696) (lf 16040911047) (lf 16040911047)) (lf 3391845))) (node (node (node (lf 1613957) (lf 16644104312) (lf 1613957) (lf 1613957)) (node (lf 130303739125901) (lf 7896071249239915102252) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974708232082422267924) (lf 7969849198544423469064) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16510632146) (lf 891820483728162884) (lf 16510632146) (lf 16510632146))) (node (node (lf 1695919) (lf 1026938369496236043) (lf 1695919) (lf 1695919)) (node (lf 135801968320663) (lf 9150620988537844842550) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 7010528436916257636364) (lf 136904298930391) (lf 136904298930391)) (lf 3227913)) (node (node (lf 711654513434574986) (lf 123158187999296) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 1053958868151517268) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 828753600967917590) (lf 123710025212065) (lf 123710025212065)) (lf 3408193)) (node (node (lf 1008911880453079184) (lf 864776896402423836) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7181295691) (lf 5903624711100845686792) (lf 7181295691) (lf 7181295691)) (node (lf 16711999689) (lf 7453250308979743342630) (lf 16711999689) (lf 16711999689)) (lf 3309935))) (node (node (node (lf 900799099506311300) (lf 109960223064104) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 8265096202707324796972) (lf 7449600047) (lf 7449600047)) (node (lf 990910679573102740) (lf 8781559980984648679432) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16577781975) (lf 999907975236288582) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456905) (lf 10469310492) (lf 11879456905) (lf 11879456905)) (node (lf 1392794) (lf 8265105220901695832128) (lf 1392794) (lf 1392794)) (node (lf 12765561280206010400794) (lf 999900281742016524) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211543)) (node (node (lf 88521223348365) (lf 125358553464916) (lf 88521223348365) (lf 88521223348365)) (node (lf 954873085387358340) (lf 1117010363385856086) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369789635) (lf 7969876227838769135638) (lf 15369789635) (lf 15369789635)) (lf 3457357)) (node (node (lf 1876101) (lf 1026906483659063324) (lf 1876101) (lf 1876101)) (node (lf 6241689613) (lf 675614716265152520) (lf 6241689613) (lf 6241689613)) (node (lf 131407411765419) (lf 7453376409769309945894) (lf 131407411765419) (lf 131407411765419)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 327691) (lf 1204357) (lf 1204357)) (node (lf 162730472685576) (lf 109957203165224) (lf 162730472685576) (lf 162730472685576)) (node (lf 14966972615) (lf 7453232278088559411208) (lf 14966972615) (lf 14966972615)) (node (lf 7449960551) (lf 7969876242132420296752) (lf 7449960551) (lf 7449960551))) (node (node (lf 6346382602072256233604) (lf 1026920777309929483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 8486529189186280128556) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631447) (lf 8191020978444014092300) (lf 122609976631447) (lf 122609976631447)) (lf 1711431637323710524)) (node (node (lf 10537312403) (lf 15033172008) (lf 10537312403) (lf 10537312403)) (node (lf 1441187619047702560) (lf 8412670170690432434248) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690001999) (lf 7969687075554907602964) (lf 53332690001999) (lf 53332690001999)) (lf 3227943)) (node (node (lf 10805829787) (lf 128658162139236) (lf 10805829787) (lf 10805829787)) (node (lf 8486466154191170060422) (lf 9150612004428334268512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 7969903251635556663322) (lf 15906676933) (lf 15906676933)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 15033171979) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 1117018059967332392) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 792708306576998408) (lf 14430150867) (lf 14430150867)) (node (lf 140753462198448) (lf 999907981276201030) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1187975) (lf 1008916274136809483) (lf 1187975) (lf 1187975)) (node (lf 11437260579116744491030) (lf 8634031089679745056822) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769431) (lf 7231844329804901122060) (lf 66526963769431) (lf 66526963769431)) (lf 3187075)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (node (lf 4765294659) (lf 8486529204579442917448) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 7305793440084505690132) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3522861)) (node (node (lf 10625612834976808796176) (lf 8412490002516081475612) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119310502125765) (lf 5903588682303826657288) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 7305793446681575456800) (lf 15503777959) (lf 15503777959)) (lf 3539301))) (node (node (node (lf 319495) (lf 774704900767711243) (lf 319495) (lf 319495)) (node (lf 15906218125) (lf 8486367059599694495788) (lf 15906218125) (lf 15906218125)) (node (lf 119311307530389) (lf 882780299124572168) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 909834882237677636) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1117010364392734806) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675685179542) (lf 8265042170506912530496) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 136903762026697) (lf 8191120057635816423436) (lf 136903762026697) (lf 136903762026697)) (lf 3244301)) (node (node (lf 33537319477275) (lf 136352327729216) (lf 33537319477275) (lf 33537319477275)) (node (lf 6778560579) (lf 8634085149367948017748) (lf 6778560579) (lf 6778560579)) (node (lf 141302345441441) (lf 828759098526138390) (lf 141302345441441) (lf 141302345441441)) (lf 3522881)) (node (node (lf 3422871587) (lf 8633941003393546321948) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385788735498) (lf 7010429355525432049672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040009) (lf 882806693175001126) (lf 2040009) (lf 2040009)) (lf 3424627))) (node (node (node (lf 1138699) (lf 123151745089547) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 9150539918246993887276) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 8191327221019652587528) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 8781650087062056714310) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 109961632350236) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 1008911876090445888) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 882782498147827724) (lf 6241869909) (lf 6241869909)) (lf 3326231)) (node (node (lf 720662262378037388) (lf 14362034262) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026937276696404100) (lf 8634103164865969160278) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15504007331) (lf 909809593470238742) (lf 15504007331) (lf 15504007331)) (lf 3260753)) (node (node (lf 56628003282983) (lf 8412724189696705167388) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124504285399777292) (lf 5903651732698609958920) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1062978719843958954) (lf 972868784883367974) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 9150620974244193681436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 7969687068957837836296) (lf 6376005711) (lf 6376005711)) (node (lf 7315742765) (lf 891806190077001770) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155211) (lf 954857684640038923) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 8634040091381441675308) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 5903624713299868942348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249018103)) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (node (lf 12953575607) (lf 8412724209487914467392) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 8781541968785162420236) (lf 6510321693) (lf 6510321693)) (lf 3326235)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 1035951066443415642) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382426180) (lf 7305631313796454940698) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424597))) (node (node (node (lf 1597575) (lf 12886007872) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 1026937269984591912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 6494019600652427411464) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943823) (lf 8781623053369664536624) (lf 16040943823) (lf 16040943823))) (node (node (lf 139275) (lf 963875879145439243) (lf 139275) (lf 139275)) (node (lf 12953460881) (lf 864791190053584950) (lf 12953460881) (lf 12953460881)) (node (lf 9076798002144061571270) (lf 675616915288408076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7449862207)) (node (node (lf 14295474325) (lf 100067101294636) (lf 14295474325) (lf 14295474325)) (node (lf 106115691323553) (lf 8265105225299742343240) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376087639) (lf 7453232284685629177876) (lf 6376087639) (lf 6376087639)) (lf 3424553)) (node (node (lf 12819095707) (lf 774704900767809564) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 9150639028225121796196) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219142) (lf 7305676353091263610912) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342687))) (node (node (node (lf 1122437) (lf 15436144742) (lf 1122437) (lf 1122437)) (node (lf 11068532865974057410602) (lf 819749696221659180) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 963886882651390098) (lf 891813890416492552) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974899) (lf 999917876880851032) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 1053952273296474184) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 1116992771199811638) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 828753600296828940) (lf 66526963769417) (lf 66526963769417)) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 125356540198966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624713411) (lf 963886874530332756) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 8781541973183208931348) (lf 53332689952801) (lf 53332689952801)) (lf 3359031)) (node (node (lf 123705863938193) (lf 7822239228152575868956) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512009) (lf 7305541231908302716936) (lf 13490512009) (lf 13490512009)) (node (lf 135805189808295) (lf 7969903254934091546656) (lf 135805189808295) (lf 135805189808295)) (lf 3391851))) (node (node (node (lf 1630343) (lf 963856087935844363) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 8265042159511796252716) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237781) (lf 891787498379329544) (lf 121510599237781) (lf 121510599237781)) (node (lf 974951) (lf 1071964470836330564) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 136348502523994) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 954868680159297600) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117012018962530504) (lf 792710505600253964) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3260687)) (node (node (lf 85837127663780156267462668) (lf 125357748158536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6778560517) (lf 8634112170965712289876) (lf 6778560517) (lf 6778560517)) (node (lf 1153045214430691488) (lf 101165136740374) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3260743)) (node (node (lf 11476983971) (lf 8486403079600620503068) (lf 11476983971) (lf 11476983971)) (node (lf 1053955576127045770) (lf 7969660047360073564168) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13355938164705535475754) (lf 999900283486847014) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 1105931) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 1116987273641295912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 7305631303900850290696) (lf 7449731147) (lf 7449731147)) (node (lf 1941739) (lf 882806693846089776) (lf 1941739) (lf 1941739))) (node (node (lf 1155085) (lf 1053936877918584843) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 1035922479141044268) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610110881991) (lf 828743704692031500) (lf 122610110881991) (lf 122610110881991)) (lf 17249018073)) (node (node (lf 14161207443) (lf 11543085096) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 8486529200181396406336) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 8781559983183671934988) (lf 15101305045) (lf 15101305045)) (lf 3178785)) (node (node (lf 6375612447) (lf 15704342618) (lf 6375612447) (lf 6375612447)) (node (lf 118211393167559) (lf 1053967664244621402) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676963) (lf 7231889373497756303386) (lf 15906676963) (lf 15906676963)) (lf 3424599))) (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 125351037190184) (lf 11611234467) (lf 11611234467)) (node (lf 12396644407632502259728) (lf 7453250292487068925960) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958125) (lf 909834889216999492) (lf 1958125) (lf 1958125))) (node (node (lf 385035) (lf 1026926274868150283) (lf 385035) (lf 385035)) (node (lf 1515669) (lf 8265042165009354391606) (lf 1515669) (lf 1515669)) (node (lf 9076798002144061472918) (lf 6493947545257412608012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 210014103650366)) (node (node (lf 47832447049751) (lf 117659287601196) (lf 47832447049751) (lf 47832447049751)) (node (lf 141300197630113) (lf 1026930672914874440) (lf 141300197630113) (lf 141300197630113)) (node (lf 105784551419033653416149022) (lf 7969759133148945661972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195179)) (node (node (lf 14966841503) (lf 1026906483658653724) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 792710508083281932) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007367) (lf 891813892027105312) (lf 15504007367) (lf 15504007367)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 15704342539) (lf 13221601413) (lf 13221601413)) (node (lf 11879686315) (lf 9150404810258172526636) (lf 11879686315) (lf 11879686315)) (node (lf 48933972254741) (lf 7231979435594699227144) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 891817185193279550) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 1026937269984591883) (lf 1695879) (lf 1695879)) (node (lf 135802102669463) (lf 8486529194683838267446) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764553) (lf 8781397853597086302220) (lf 119311441764553) (lf 119311441764553)) (lf 3383707)) (node (node (lf 10404368998033136959498) (lf 116561118134336) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161600707) (lf 1008922871206723668) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738332016672) (lf 8191327227616722354196) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277119)) (node (node (lf 1008894837821505680) (lf 9150404801462079504412) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564270217) (lf 8781280757807751200776) (lf 14564270217) (lf 14564270217)) (node (lf 15504023753) (lf 8781623044573571514400) (lf 15504023753) (lf 15504023753)) (lf 3162479))) (node (node (node (lf 79791760605864921497911300) (lf 1026906483658555403) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 9150485875051465343020) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573217428) (lf 909801896888844296) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130791) (lf 8191264204709729747014) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 1117015861950873696) (lf 10805715085) (lf 10805715085)) (node (lf 1556650) (lf 8634031095177303195712) (lf 1556650) (lf 1556650)) (node (lf 12765570287955625001034) (lf 909828289194442764) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3195157)) (node (node (lf 86322065875085) (lf 117661971955796) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853765) (lf 1026938369496268886) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 7305793441184017317910) (lf 7181492323) (lf 7181492323)) (lf 3342667)) (node (node (lf 1876131) (lf 8412679153700431380508) (lf 1876131) (lf 1876131)) (node (lf 5033730061) (lf 828744803935240200) (lf 5033730061) (lf 5033730061)) (node (lf 130307900137643) (lf 7305793449980110340134) (lf 130307900137643) (lf 130307900137643)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362793995) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 105559156588584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 828753600028393480) (lf 13893198023) (lf 13893198023)) (node (lf 1941677) (lf 7969849220534656024624) (lf 1941677) (lf 1941677))) (node (node (lf 86321394720901) (lf 963870384875814966) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215841098488869093392) (lf 8486511174787770613804) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 7453151215494289850380) (lf 119311441649815) (lf 119311441649815)) (lf 893021)) (node (node (lf 1243008891726479364) (lf 14227767336) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35738356260897) (lf 7896161336625625464904) (lf 35738356260897) (lf 35738356260897)) (node (lf 1826911) (lf 8781650055176219508748) (lf 1826911) (lf 1826911)) (lf 3326241)) (node (node (lf 4228112407) (lf 128657893703776) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 1117021358502264922) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676933) (lf 7453367395972985421850) (lf 15906676933) (lf 15906676933)) (lf 3342681))) (node (node (node (lf 1089541) (lf 737291) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1026943867054456872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933395) (lf 7231916385199915925512) (lf 5704933395) (lf 5704933395)) (node (lf 17248936113) (lf 909835988728627270) (lf 17248936113) (lf 17248936113))) (node (node (lf 647215) (lf 963880280480464968) (lf 647215) (lf 647215)) (node (lf 30239992635415) (lf 8265096208204882935862) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 7453178237092054122508) (lf 48934106603593) (lf 48934106603593)) (lf 2105569)) (node (node (lf 10256777044239291965446) (lf 126455380754476) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1153027620231053472) (lf 8486511190180933402696) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1008928926440472734) (lf 792714903646765076) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391789)) (node (node (lf 35736342732817) (lf 7895981168451274506268) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933703852041) (lf 999910175803162698) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 999900283084193824) (lf 16040911015) (lf 16040911015)) (lf 3424613))) (node (node (node (lf 1105927) (lf 16643981323) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 864785692495446060) (lf 11879686285) (lf 11879686285)) (node (lf 102762974726246480931749908) (lf 8191210127429340741640) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991349) (lf 7969885260326791331908) (lf 991349) (lf 991349))) (node (node (lf 7600842271574581133446) (lf 1035945571099918422) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 855785096552431766) (lf 9150639002936354357302) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 136903762043081) (lf 7231889365801174908940) (lf 136903762043081) (lf 136903762043081)) (lf 3260681)) (node (node (lf 1286173) (lf 125357211287616) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 1117009263874228308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490649) (lf 7231871356900223533078) (lf 141302345490649) (lf 141302345490649)) (lf 3440961)) (node (node (lf 1008911880453062800) (lf 8265006121918684200988) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6107521091) (lf 6124985639985762959368) (lf 6107521091) (lf 6107521091)) (node (lf 2040037) (lf 7969759143044550311974) (lf 2040037) (lf 2040037)) (lf 3342703))) (node (node (node (lf 900799099506311300) (lf 117656804573224) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 8412670155297269645356) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 972852292208951304) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1071965570347958342) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879587985) (lf 94568469331996) (lf 11879587985) (lf 11879587985)) (node (lf 12752076954) (lf 8412679173491640680512) (lf 12752076954) (lf 12752076954)) (node (lf 12765570287405265141786) (lf 7453340366678639755276) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227927)) (node (node (lf 121506840682645) (lf 126458065109076) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026930679425286276) (lf 8412724221582542372950) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369789603) (lf 891795194960723990) (lf 15369789603) (lf 15369789603)) (lf 3490125)) (node (node (lf 125355869618308) (lf 1035913683048022044) (lf 125355869618308) (lf 125355869618308)) (node (lf 7315431437) (lf 7969669054559328321544) (lf 7315431437) (lf 7315431437)) (node (lf 1071986469458690250) (lf 891803991053746214) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 11543830572) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1008916274136809512) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 747672310303211528) (lf 16040714439) (lf 16040714439)) (node (lf 7449960495) (lf 891809488611885104) (lf 7449960495) (lf 7449960495))) (node (node (lf 702640716170477700) (lf 1035927978913873974) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953460911) (lf 8634103141776224976940) (lf 12953460911) (lf 12953460911)) (node (lf 118211661586583) (lf 8781316788803793485836) (lf 118211661586583) (lf 118211661586583)) (lf 2105581)) (node (node (lf 117108525670547) (lf 15301640232) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187619047604256) (lf 8486457146985404858440) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338135) (lf 7231844334202947633172) (lf 6510338135) (lf 6510338135)) (lf 3260711)) (node (node (lf 10805829783) (lf 136354743648356) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489772093574) (lf 9150621011627589025888) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 8191327230915257237530) (lf 1892455) (lf 1892455)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 15033524320) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 1117019159478976552) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916739) (lf 7969786148149640167432) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 111063023091786) (lf 958563) (lf 958563))) (node (node (lf 1302673) (lf 1026930675263766600) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 9150539923744552026166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 7305631306099873546252) (lf 66526426882121) (lf 66526426882121)) (lf 3195139)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033746499) (lf 8634103157169387765832) (lf 5033746499) (lf 5033746499)) (node (lf 122609909481630) (lf 882786896194338836) (lf 122609909481630) (lf 122609909481630)) (lf 3178801)) (node (node (lf 10625756950164884652048) (lf 8486276978811053899804) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490512069) (lf 6272523563778688778248) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526599) (lf 882793493264105504) (lf 131407143526599) (lf 131407143526599)) (lf 3359079))) (node (node (node (lf 581639) (lf 819740897712504843) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 8633941012189639344172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330785989) (lf 7969876220142187741192) (lf 121510330785989) (lf 121510330785989)) (node (lf 991351) (lf 7969903274725300846660) (lf 991351) (lf 991351))) (node (node (lf 5435957261) (lf 123154362794074) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 8412616123096857378880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930377) (lf 8781415867995595816972) (lf 136904298930377) (lf 136904298930377)) (lf 3293453)) (node (node (lf 15944730714125) (lf 116561655005256) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704851525) (lf 9150593983432754987092) (lf 5704851525) (lf 5704851525)) (node (lf 1153045214564942040) (lf 7305703369191469744150) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567)) (node (node (lf 6644097059) (lf 9150449837458353291292) (lf 6644097059) (lf 6644097059)) (node (lf 129206509461699) (lf 7231790284410349322248) (lf 129206509461699) (lf 129206509461699)) (node (lf 136354878750920) (lf 891813892429758502) (lf 136354878750920) (lf 136354878750920)) (lf 3252619))) (node (node (node (lf 106507) (lf 125351036780555) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 963864884297777196) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 8781623031379431981064) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988264583256) (lf 999910174259544138) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3422724115) (lf 116558702215196) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 1026926274868363328) (lf 1564735) (lf 1564735)) (node (lf 761947) (lf 7969876222341210996748) (lf 761947) (lf 761947)) (lf 3162395)) (node (node (lf 990879889489084564) (lf 123159664394326) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 9150611998930776129622) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 8191264178321450680342) (lf 15772442819) (lf 15772442819)) (lf 3293521)) (node (node (lf 56628540153895) (lf 8486511165991677591580) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124504285802430476) (lf 6272586614173472079880) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1071985919098699946) (lf 8191327237512327004198) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p32748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e227fbc7610da11b1e02c80850d8e3f727fac15703993fce23b853e9fe33eb40e04fef865207527f6c6570e913d9e7b380b89e7709ac79d4feb811609dc06b43e3811a0f8a370c05901721b843f786d100de001c79f42a5854a035a7f4c0591fd13da605c8f6902651d9605c86e10dca1fbc3ef86d10eca3fa6036800907090f9e04683e69fcf019413c80d69fc7064c0408fe28f8f1f1c3fb8fe5900a1aa2390c2b90e413f8e0808fe185723e227edcfdb07cd3f762018059067e3f727efc0591fbb0eb41c34fd99fb202e27edc02701ad3f6637286d500dd1bae37580b89faf1f7c3604fd580b204ca7e9c2b3041d3f4637080b89e7f3cfc1034fcf824e11ca7e6c541085d1d0e36a87429e6f3cdc0384fcb81c2086413287209ee70c6414c4f518a8e10ba390c0591ee61e9439082050022001c7a84f7380b21b6437d8f729ecf3d9c104474f8fa61d3a7e4c23905513d6600b80b91eb21afa7e3c10705613f163d287329f870634757c5471d5d3f063bc842e9f7f018c0d6849302851dae3a9876a8dc71b8c05c4eaf880e02e42178eaf0dc13ef67d283209f773e340de4f5f83c23d7a7dcc05901b6025403686d50db93ede27d84390a3213c2798c0651e613ed61ed8b8c844b020c1124fb39f36086c39487e89f37195c7cd4fb185f20a441904faf80b203840c581bd02623eb67b587129f5701840228f2c9f531ccc3d286de9f4f03c412b82a89f07021c07882571f053e963f287568d8b1b143c04fa384f2083a7d0c6811f3f1a743f187f70fe91ca63ec87289f3b02fc0658f6e8d971b2c3c54f3184f23cc27cdc65f0d013e66402879b8fee1e6a3f2c7e70fc91ba637480b89f2f045415847858fee1e127cac1c9066d3e4e334851f0d593cd619c80ef1e691bbe37787f10da53e46210853a9e83018c0d58f408e5b1fbc3964eef808e3bba7c7c1db0b46082a38ec7df0e393e3638986d58fbe1b527c3c05d04323e1a7c5c0ed00e53e2602d80b91ed204e203ac04500e93e1e01d806a9e733ce414b4f8590021ab2752c6571e4e200634e8ea510013d263268f490f653e0e026809c9ef31fc43974f679ece1c727b1c1c906711c6602e8f788d8f1dac362c0b90d8e1baa35ec7190e421af436286d10ed23d8a7c0c6e501713d8e7b1806e9eff0cf405c83870dca3df63ef87649ef71c843d287689ef3076c1034f7782ea07327bac1011ec93dce035800502613dc60b482b09edf01140394f6d9ed202e27b2cf6501713dae3ef86f69ed31bdc7b3c7df0dc93d963738edd02611d1636287449ec700241c34f35810e05d479a46f38fde1bca7b0c06b1e6f02e479b86d09ebf0a1403282c5041d1c163e987049e9b3d3438c4f5d832204c27adc7ef0e311c063f887008ec31fbc3b04f598fe21b8a7abc70f037d3d5605f82a89ea7041c0a046f98df21f4c38f4f51826201ac7a7c6f31e9b1fbc3684711822e1c447a5c7f10ddd3d2640187da9d9302347644f478d8a1c827a2c8051e871fdc3e34f41858e050279fc72101721b143744f3d879601e279dc1db04093ce605c873f1e6f1fbc3704f3580960272799c065050a3cc60f0820e80f3018403c4f2f80ca0a140f082109d27197c3558e930cfd3cb607980729d2b107429f47498cbe3a52366c6cd0e913cae26886949e5307a432a46cb8d961faa367c7e10d9e2004793c65f0d591b263f286c90eae0c6a792c67305ca1a52791c69b06393c8676680349e3f078c02681f69e3b10f42688f189e3719ac3564f19824e11ba3a3c8030e8d3c5e2a587850fee1eaa3eec7dd0c991e1e3f387868f331e6440187089e2b01440fb4f138f063c4640187989e1f1e6440187e09e1b03dc1544f0b8392159a3c6c8030f193c2619b8f07854e0a7c06b4f05805e00c42c14f0384fe08da780c67f0a963bfe3f287e70f590afe3358301057d3bf632d84b70866114277dc01d00620dd277cc1e305e93bde17882f51deb022c0f18281046d3bce251849b02253bc603080f500e53bb6350850f1dd93bbe03083cf00f13bb60e881cf03420cca257c34d095d3bae0468417069a0f9a774c0bf018614ea773c41d035a3b9625185368e971fbc3a54ee38186034c0e74ee180ce0e6c33a839880eb01840798074800300240028001080a0eac23e838502663b7e3b38edd8fa61be276dc067082e3b661cd8ed78b5e16e432a4ed5834614ea769c0c9019e00d2768c6590b1a3b3e34e87b70fce1fe2766c1e50ca93b2e033841707313b2620c83e69d8f19c429a4ec58d2613aa761c42101ad3b0608584469d7f193c32984aa9d7b068c29b4ebb81e63ae603080729d6f03cc03083cb00e93ad6083812a83af02f406581d283a3075c05f81d09d67018407a80769d6301841e680769d5f1fbc3bc44af811a105c1f044a9895e19442544539834607340e786bb0aaa1a9229ac53901a614d2756c443088a3aa2755c69d06361fd43fb87549d5307d40f780349d4f13fc1ed860509de1a743cc8ea590061fca751c6570d021624750c7e30f6b1fdc3da4e9f848e3a7634e873b0fb21fea74dc4ff07b613d274cc4fb09e13a5e32b865f0b92186c74ac6810d563a4e3f08e9190062002747c11102a93a3632b84c70d091a0e32b86650d053a2e21f84410069085e0f3827f042d3a2627d85191d0f10e42774e8583fe086a33fc6570cfd) (ReplayFast.packedGroup 6 0x19fa85fc23105dd42f60f18236a177021404190aca1731f943e450b7810201fc85ac2fb03720592859cfb721631e74857c7e50cfd42b62b685e8a1571aec35250a9886a13d2853c05d0ed23df47a390a59f02003410350a3810e03bc06b50a1868a0ef41cc509f809e027a673c0e501b6038c673509d870e3fdc037509b883a067424d8e8f038e14da84cc26706320c1284bc5790bed425613383190dd21d4418250938a220612687c03d07520e1c680cff700d9159668785a31a0115862b286a10ac1424607a8eb180923ac2837c1a502813fd60cb82b9026139fe83787349cdf011c1e780768c6318c43524e6d8b023fd22e1c5c3080e104473645c39cfe101473745bf8062042c1d085bf0b861952847c5830ca942360438182a117144c3525089859e421e1a8834f0ca942163b583849e9b3d34103432f865e1a92841c43d08d90cae19586a4a10309ec07b8327055141fe21a84eea0fb0f1403b507b883a0e8283cc3bf073541de20387b0a0eb018c0d580d6a0e70edc03690718db641be3c0842ea0db06b40a0506b8c761a9282ac60f20a941a67a0801d1d713d5e3798f56a00b018c802506781a20732832c1930299418e18580d69d8706bc7615061867a0e1282fc62701ad417623b8142a0b7188c3a98722a0b33e3c1bc505785a61952761c2891d8541562b985fca0a73d2c08c50519f1a06fa827c41d073141360d7853ea0970f3403c50498d260baa823c549037d41161df839884bb09743525043868a0dd2820c03306ed40de3d886eb0da21dac81b503f8b2607da81ec3b700e140ee76681f6a0731a4c273503780de00241c24fad8a8a11ec0df8fad026540d609986f30dd940ce24081389fa71ec47ab4c758802101c202840918e6319463a81af00ce3f4a388c711037d40c62498144a05f0d141d0502d847a3aec5e4502b81c63e1c0358039192d0a560718263010608f401c8294a0530c54189502788ee167c1d05025883e408e1a2839aa043011c75c501f867a0e1a805c0dd01d634227f1c75d0d393f7e1a283bf06f13f5676785869fa70a2406b4fd18b360de27e5c34506f13ee634e875d06393e3e1a583490ca93dee026825d01413dce0ca87b09edf01ac7a78f5c9ecf0a241894f51808a3ae236cc6d90e8a0a62397c04b02ea1cba79fc67905b13bb67bd83868dcb01943724edb80ba3cfa76cc05d1ecd200e0338ed88d8f102c36346bd80be1af23ffc34d1db51ff62038f508ff7099c7b947f784e23f8a3fac05f1f1d1fc603f8fb88fdf144c77647e78316402a3efc0671fa51f760c58fd48fb3062c7e547d7880a3f7a037c05900dd01ae02c806a80db0164036407180b201c22c5c6590b150536040814c840b017410242278106089a0a7c081029d0e1e02f8386812b01fc04a438580be0e121c5c05f07150e2602f838884170174105420780ba081a104c05d041104e602d81388267016c099413580b604d209bc05b026d04c602d813088ab196c22a44598cb6116222bc65b08ad114e32d84528457020c11543dd810a0f72340c6570d011a1632b868488a3196c2284229810608a22c6c6590b19161e32c85868b1319642c447d580c63dba3e9c7e70fb91e3e3f3878e8e4f1f9c39347b78fce1eda3e7c7f70fe91dce3fb87728e6f1fdc39b470b8fee1c2a360c7df0d811bc63ef86f08f631fbc7e8475f8fde1f3a3aec75f0eb91cf63af873c8e571d7c39547af8f621eba3d0c7b10f411e463d887908f171ec43c547778f621dda386c7b10e191f2e3ec87ca8f871f643e147758fb21dd23b6c7d90ed91ee63ec87b88c9b200c32647c590061f123dfc8030f7d1d4e3a987d68f4f1d4c3d347978ea61e5a3c0c7530f011e963d287d48f2b1f4c3ca47158fa61c5235fc7f10d7d1a763ff869c8ff31ff434e47f58fea1a723f9c7f30d391f6e3fd869c8d871fe434e464d8fb6193200bc6c3002d1b0636080168d7f1afc00b501d832609b41824fbb80b206240718219007605647dd4f3b80ba3cea7aec10100b63d727d1c0651f453c762898f1c9e5719c47954f0381163c0a1f0c08d07c1029604380a48143021c050420f80ca083a1f2c08d07c9084e032821284230194108421580ca085211bc08b046d0e6e033839a8283018c0a0414580c605120a3c063028d0276043809c8147021c051414380c6050a03bc06100ed3a3e0448e8e82ab02240aa439d80ce0e721cfc067073d0e6603383989d970d347654eb3808e3aca75bc0491d6d085e03282169f773eec035501b833e3d4e0318f529feb15fc01a473b8fb21cea7c3c0e31f0d1cce31986a48e5f03bc04fc087013d1b7e031819f02810a56113872f0e661fc43d287410dbe0a5404a83151fe91bde031819f0ded40662cd8376a02f15743525015834615640e750138ab207421d0c067074140460d1853e8e9b3dac3a6500f8c26097a3a8c7a50ea1403628f8a7e8edf1d4c3b746ff8fde1bfa805c0fd02614026018837aa00f07841438ffb80ca3fea802c19f01ad400e0f081f6a0030e442564fff850618b2373c061008e01da05cc6e701713e2e02180611f153aee0238eba9faf011c7784f2d802e3cb404a4fd3878e01da796cfd70db901ce012801f00e51bde0a0801d1e5901ee024807a8dcb016405c80590dca1f7c37b8fd302613ff62ac84ac9ff716dc1084ff98106)) (q (ReplayFast.packedGroup 6 0x416c1035173a2e61cd611387350ea6188a8b9c2931e5b3cb43115171a18e1a122f8c655083617c41aa83e6a2df1f6c3e585e4a2db1f2c3cf516b82860b828b4c065042200ac06b47998fc61ed42c3416589e21e640b25167887a459633c8654a2b718248ad5163808a01e28b0c43f06ed457e1b188bea2bb14442b1515b86c2161a8acc1a122891f1e3e385e4a23b140c88e51578d4606040bf804b014145563bb87baa2a71f6c3ba83fea2a319e4253514f89f6146c2775009803a40228a3c60b05f20a441265113860230727a6c04f0149383630e85a89abb3d340374ca79aba376415c8e0c89af135c6e94ca3a226329c1f48ca2a2270fb41f78d72a20b451c2a650c989aa374a83cc12b056140b63c584509123186c355488d811a022c3048605111a4154448502b89b211b26fac08701160a8c6fa500b8d46097a800c0870112144c09381829cff021c0448e7e9f5319d48004f9f8a1e13348734f2d8f4a1ba278cc28d0c793a0e2b685889cff14440e481809c431b0c705c7e50d0938261ed84ee9c0f10d42294e038052006c0954e0187b617a26fdc5ad0ca937d630b825e9baf1f2c2f34801a192179a366c8010d550b0633282c10cfe1b343f64dd58a3613c2365c6cb08a5374e33886949ac344142284d5b8cae4302661c15f1985355e13f81e70421351e7a781309a7334dc0f085cb03ed34de13c8d269a6b013c0504d33883a200a698c6070c3a1f3c4028ca883d707ac32a4d2f8caa07ac17a4d2d9d1212f428c8d2b8f361eac2a64d298106098c3744d2783c20842692c5590a7934561a290789a0f03dc19482a89a03103c19f85a30715333e2d18388999304047b44cc5810a10343d84ca98cce1aaa63ac0f718e3068406b4c4181ee068c06b4c3b9c660ecc7214c31883e0e7a617c60f0bed309e2b68ea2984b3a843404c1d85f20c7260ac44309420d4432a4bed80c6453a5e7c511099a10f478c48bf8ada161a3f8c05520b11e5e8a280d701120bd2396c36506be22fa2b2c3ed07d2324a114c22905d5132e32b868305f23e7a114d1130ce206840ea81cd09aa19f42a0847705ea02240a4816902d6054c36f8313019a0354130828504f60a2411484ad095210c43298443087a17242f683e71d7615942658c39184e30546208c3b0b46178c4d044cb8952145c17f847719ce32a4396803b0996389c70185e31c41132e26583af076e387a265c4cb0f2e01b2396cd351a72178c69545658342075428b8313051209ec14282610a8207340ab82ff19522f3c67387f10aca37ec6ea8df51a4e30bc664456584322fb481581db0da21cb47ad82250e3208f42b247f18cfa30742f18c31043230946a38d071cee39ec01d823d076e1fc2612cc711d0634541d68039184931c61d784cb0f2e01c2618ce011a5237e46678c2f875e00ec612c23d0fe130765f68cc51ba6375c01c833f08160ebc5fdcd0107092fb633e8bed1c0e34b470483b717f52fb610c867d17da382c69883af17f734dc7c34bed8b4624825e7cbfb17da2f3c5df83ed18612f3e02d80850bc62f3c6368c2517d6037401f823d067e076c07e8f2c97f730bc6378c75205a31946388c1d20160eac73f913c97db2fb42f18bfa9953263c4a48f1b12f213f4377cf9909e117b61f085fe845319c40ea84d50d661b7c0e685110d4a19f42a0815708ee157c24d86550b5e163c1a8839b07460f1c1df8ecd006a160c01b85e10bda3ea46738d331a4a08a407e81170dde01b2114cd2f195208a46ad4d2f9a6e355a692cd25193608a46974d259a4a34de26587978f2e1b6a699cce71ac234dc69983f31919358603686d30dae3d2c3ca8117099603f46b04fa99f522f0461e83ed18753ea67d48bcb17920fa45e24fa9845230ac1f98c308453037411e80951f5208a2692c0e300d601b410c83b51a49355e01d80e300da3e1c1da8d56a29f019c25442c381de326215ec2bd0c8e0b0a6bac3b7076635d28a6c191020205328a5c27b0551452613d8312a28f1ebc3fc514581160a0406b5143850a083a89fc3b5089e44fc036514181fa0404642513f8dde04627b4c05b1ed144f60ed8224a277015401a51398af644de33b8654a26b03540618211003e01da899c48f226310741cf510d882e44327b6c18b1eda04da897c5e7225b0bfc10f82eea2571334269837484b7096c07880a0a2530c1c17751279d221aa2892c1ff1bb5448e2b58588a2431efc3d9511d8866447288fc54d0f5e202a88ec4b51f26114c3c38806a237143c35251198a1e11b288bc2a3067144560848154a2270684888c2810625443e30786a4a21b0d341cd510b8c2e1a92884c7b70f910df6882845886e70dcc010837ca20f1ac435251058f161fe2881c6b30d4944063ba83fca1ff146c87ec4fb0a9943ee3f18f9aa177180c85d50f98f0a1ed42c3864908a143de284836507f913de29384f6a1eb185435250f38c361aa2878c679096143be21e8470a1db1aec2af50eb8d6e159a874c7db0f9617a2873c43d08dd43963f18684a1c708c417a50e18d6e1a9286fc5730bed437617f82f0a1b71e1428f90d98f56152a86bc51b09e5435685787aca1a71e2c868c7eb0cfd433e3f1867ea19b1ae435250cb86b2161a85bc507216d43263e287f2854b0a7415250a989fa42a2863cfa50639431611885f8a18713e435250c19f3e) (ReplayFast.packedGroup 6 0xe8c033806117ae31a463383b117aa31625ebc06107462f5c63b83a517aa317a5ebc06107460eac1d38c5d17ab1adc4794bd18d9e3e6a479c81711bb471c3524817804e006423583748e93019c0308c4718960eac62445a58c721a922c7c74902060e8c03080270032205c2c78c79074a1694630458f82060d043a48817074615642a985570b1e0e9446e806500c2009c00c85a518312376352840500c6018446e8bf1181a062c4794ba9880a0184479c8f3185609ac31791ad0c72318c62d905b186d23ce06680250c2e183c11b48dd88d246ba466cc6f07de2f2a2c7c74900c20d04624858f099a077a2c7c0610d26155c2a983a309ce1a942488489235e195462e858f0e5a0d8446648178e92205c081487b89fa381a40bc06100ce0abc623474982061d241d9835900ce0abc6c3474982060e8c033802700321d242d291b51c611d2615781028c9b36f41d68dbe8b4b11a41ba45a18cfe449c3f0447f8cf20b82216c2b91c9d0d065fe883a8207040c0338d43236e0aee1d1802700324062081cbfd020620ea0eec21910f5040e1d1810307520eb40ee8d4d03bf033c065853e83bb3e7c69d410380c2040c0ee82df09aa47620eec10300c22fa45fe806123ae11dc03083a317ce122424881dd1f3e154c2ab91d483bb01845ed83a311de2f948db840503be0aec0ee859f0b36177a0eec81703ba23aa15dc0cb017a018407480eb17aa3fbc5ec41df80c601845e880cb017a065c0c58bdd085a2f520eec06100ca2f5c0318bd11752015c15b8dfb17d5040e0308be917fa0e8c08182df11ae13a45f3410380c201945eb806317a22f6c067805723b62f540c591dd17ce2f948db8405074a03a43498103070611fc24181df05760774042918117c50aee030806517ae09cc1328beb0c6a2f620eec18b01721ba438a8f4703b9077e0308be717b61a4c0328bd71752077c08287b30fc2166c2c5867f11e507760c5820b05660bac18a81c0820b077c0ee864c820701840328bd700c62f445d48057102a237415b82bb04e20ae47c08f891efa004c0818105071616942d091de857701845d48748856f168c1398f811efa0e2c009834306823e2415d82b723bf19fc32687e0a3bb11f441951db8ab247665f391d787562f928eacbe5236e46bc35251d38ece3df476e8f81001604ca5fec54117f9474629d84a8a39f15b43018588a39b1a1442a4e458ca6193c2564bfd97fa01842148e4518f1472e31c906aa39315ac2c351c584e21c825fed1c5055e2ff244bc675112d471621480671a8610a41d1802700320ea480c8d3ea32f032c6cac0bd03a934ee6408d3e97fb10a469d842905be2ff442a84c71c852ff621483a305be12cc27588550d0a1fac3d7854b0a0e2ff26c3ce391a030ea47184c81804e00647e84c738b36095c0fb4c5798ae361c0af8cbe98af05840ac8cb49867392c3fb8d94984720443d84c098cbe1aa25fec12710311c6e139826518da18d461c442d864a0752213c42d084e0eac1d68bfd0d7218cc1d1869f0e352fe61898c548e370b7c06780cb00ca018c0308057004e14ec63e8c2317f2320413985a30e36302404081910dd61dac3a986230bc20f9c6398d0108ee13a238dc0cf019614ec16f84e900c201946118c810b46019c031871b18ae30cc25886790cea227a619c06700ca018c32886530b920b8444f471b819601840328c231902168c13980cf019a019c031802705da0c4c61982b30cf2076c8ba84b10e36194c8cb85f907ce31ca5fec3a5075a033c065806117fa14ec63051c18a263f3a8d6c0cf004e47025fec3a317fa47148d64cc9832233228e2c2df09d546b61d591ac97fb0eac8d683a3238e47125e9cbbd17aa2ee40ad8bd2977b47245de815f17f947260b081591775471e01380190b2e0dda8e0c60f07cd46ee4078f6885bf0b7c8dd91c0a38b119435251c3a36a311a8e0c5dd1055427600a8007213946fe305858ca37b0ecc6b751bb885220ea8dbc067236e46e61d683b31a7946de033806117bf2f841d28bdea36b0eb41d98e2ca367175c1bc51b18da21d841c251af804e00642cb83788c33186435251ad9c8a46ae033806118fa0eb473c519b88661142687c67305ca466a3a1c33d1a1d0a5e3a1829685bf391416f4d8385fe0b8246bc83b105612ec419489780ce018c21e84ac85bf0b7c74080631b06019c44b847d1ce9225e03182df00ce12a4419487791ae225c0ff8876a353082c37c81389c8b033c065853a98af018c0308bf90572315a16fc5dd23521a2434984b300ca018c01380191c8a134441d882b105e199c281854b0f523a4435682ff05be208c2eb881b10820de40ff83631bb9391606580cf0a7a1a4c72251a98ba2211a8d3c3011e360c6c8d2c75d1019468e2898374a343093c154519f908e20ac1c18832a33b086440d519b80ca018c16e519980ce018462382191c21465e7bc91958bc608aa8c9ceb9003e083a7f4c6d70ece0eb47f45099831a426235ec6bd040d464619e83a70709463e1398206a2e7010c8b94f3d80923cf28c6c021004e00b40198e8b08e1462e769839aa313107c1cd51878b7a349a8c2c0d3018607528c1c0c3018218b28c0c34707c145fe276814ea2fb016c0cc86e8a2f70c941775179888645de1aa8654a2eb09ac105517381da01da82dc05f0b4602142f181db22e6))) (q (q (ReplayFast.packedGroup 6 0x1d441828315055208e4127835b1b4d113e06680bd00ce0c8c1768da71f920d6e03280671b46076c135807f0746015c0138019044a1cc4360835b203236f2216c09d01fe019c032919d1b4503fe081809d00760e8c033806500c6113c216851d0166062c0c68d651ab235dc6af83b3076e3e1c10c8d6f1af21b4436986931eb63d2c64084490232004407f82050582215228ec09d0206038401d83a300ce019403187491bee35dc70f80fd1f0e086413286d118561bcc2a087dd11ae39cc408851c8e93027408180e100760e8c033806500c60ecc21481bf0e261b5437888151f0e35643a48dee902b019c0318e191abe1d2664080fd0e37112408c471180ce01948cc8dde885b10b4214809d07661c6c227810301c200ec1d1874901fa062c388474980ce018c01380191ade468c8e5442d8e36113c04e810300ce01940318e391bee35dc07e8749062a0c8c2168fae8e931d241d180cd017a0aa430b869320d6144428984ea8e93019c1d18027003239cc31c83b520d6468c72a471b889e206228ec18b01fa038401d80570da21b4c36b86f30f623d2c38a87dd023206fc23b84490a82147416f84e0889f008c0ab80cb02060554227447f88ca0dd2227c15700ce02f400c809f18ad077e33184850f22434204ec06100ce018c5f98103188e077c2278c0f031603f40998f6b0e26319c0748429037e055c0b08bc700c2019c05e8019013a08e438d847f18591c6e030806700c62fcc0c580fd02661bd47bc8065183609ac89e447f817a0064128809c889f019c030844f18d2018c5f980fd0e36319c8cb806100ce018c5f9832518a2065c0328c1b065230e413282b908fe03ac3a48f890fee01fc601816b178d1d260308067019e032c203853b18d51c6e030806700c62fcc07e844f18d211fc28881c90aba15646338c6b0e3620543a485a518711d26030806700c62fcc0cc840700ca306c06680cb04ca03ac7c482b305720c4c628471b80ce01842278c6900c62fcc2ac8c6b0332319c203855d01fa11fc0e4851100ca306c05e84cd0e92300c040871b0b4a30e407587f71f12314415982288e37018403380650e36306a3a4c06100ce319c1d1816b178e1a948d783f318b111fe032806700c2306c0318bf3019602f480a81cd18d60ca4192819918723144633826501d60ae42038f89102611fc40a444f80c2019c1d1802700321d24224844f06ea31623a4c06100ce1d245e380bd0032027c2598115105e20cc28990e68e930184033806317e603f43a48c03032240d45d44749807e0184033806317e603f40328c1b019a032c011815502ae046437686f10de61b747fa813318a202a40c582ed012a303c6168239047a341c61c41df80c2019c0318bf308ee1d24634847b03be31aa5d4c03f02be0462475c0270032143c1ba474980c2019c3a48477188e23ac28786b700c2019c63383a30d4a471c8d68c5907d23192475c3a32071235e23d84bb097e0b7c4774749874611dc033806111ae31a427482df1076146441a4295887a11ca081c2950576019c0308103188e31141d28c4882070aec14a8ba90206019c0308be11a761d245f58c668e930aec14a8c6f0e921a4c1d18be90206145c0338063175213a4275845d096219d469e8be11a7601940308d45074a151c60c8c630b4623aa6a2c06500c2307c63d85a3108d34f606780cd0c5a183c3994d3b80ce0184619cc0d18220e946074be1852a0aec637874901962ea405e81cf0746049c7624ba9852a0aec3a4810300ce01846198d3d175231646078be118ce1cbc1f98bc6975334ec03180611a8a2fc46068199202e2ea462e4d45867a0e942088d3b00c2015c6378cf91822066424090170e5e2f2c31c8c3d1a8a1dac1c585a30c5e31ea6a2c07f04ca03743754c0185da300269ec2950576040c69d81b10a2e2ff269dc0230032143c288812b18dd33e6031806117e22fd61d28bf498df01848db8be498670a5415d806700ca01845f3cc1b18320e9460f4295852a0ecc5f380671c720abc6a14c2ba0a201aa5f4c0230032119c095851109d5115633a84b0852b2f9c15d874902060e8c0338e2d1a7a2fa422a8dbd0ab61574352806700ca37bc31c8e190432019c0328def019a032c05e8019004a18e430786170c5e46b470c82370142396c7298e0519f2076c2f1829488ab019c71686931caa101c69e80631ade145c0d8845508ee139c2338bfd8d6e158a5f4c0671caa1a4c20380e5074613a423b8be90c9a2fae2a3883a97d3019c0328def00c635bc06580bd03aa073c19281691865115641981990966150426a84cd10aa20bc34287e30f0a115421b8435026614bc3d386fc97cf0eb41d482bb1a7e0eb41d482bb055e38c25f1c06700c6194c32784b097bb198c33f47498b1e0abc3a44bdb819a032c35d831297af104402b8199090220545eac0e3043209943d88f690da2001403548f38746235a3a4c0670e9223cc6a283b71a8523ce1d783ad1a951d26033806123b22f822c7c0670e92163c1d78817875a390a2c7ce3b06830edc71c41038746040c2c78bd511e60eb41d483af0682205c731434197aa23cc1a0858f17ad2f660ed8eda97af1adc1d783a9075a0e8c46e8e6291e7040c1a0858f17aa1adc03388f3076e0abc71c48f380ce0e8c73983b311e6395a38cc26b0e312f562c783410206) (ReplayFast.packedGroup 6 0x3f408a841109020774419847f0dfa135441787a710aa14bc12bc2b70d0904161d28c78802f0aec08c809d012a040c1d1801700823b1408a80cb017a01840118019087a11cc28981cf1032055404f8bbc8083095c27440178232027400b869310a9005e15d81190966025408181150746019c032867d002e20cc8cf84e70902120c28784730cfe194432987e10b923a448794017823212cc0818095022a3e7c41786850fc61e1400b83a50aad005e08c84b30d0a1fa43b687e1020604547cf882f0cae203c07e809500ca018402b83bb067a0104225865f183e3a4408280171dba07747fa86ac8b1f172c1bc4557906a153e27e843508a10a5625980fd107613ac2a784490aa20a540ee425784ae0b7a15bc7e309fa10d415b432d865a465a28ec6c90d09113e0c580e71ed108961128fc51a510e0619183128403062c07080fd1f0e086413286d10daa1bcc7ad87dd07060e04852411b82320e8c08d8200856f1e1422842018232027404a83a9075a1a4c0328df10316038427c8103007603f41d180cf00ae009c15b851307c2138472e8477010a102c19f87dd1ed21bd437e86bf0ed608041c542b78232027404a83a9075a1a4c5da80651be2062c07084b3020602f402b8019013e33f403f816110d621cc34287eb0f5e152c208848117aa0adc70d86351ccd109e2ab86a482330e8c213809502320eb41d783a91cc623ac22791cb1c45113e032919d1bf910b60b081591971109e1ad809502320eb41d780cf019620cc24085371d010a5628390530de9046608c829511e60d6e06780cb00ce018c8e84295812a04641d383ab00c23174081847d022a0e8c14a88551066009c00c8f9f23650a5604a8119020611f408a84c510663e7c4174119812a018408c840518ed046603081030232304c0328c21052a0acc15c8c5500c202541d18c77074a10a462f883b11d62f6c2b34295901e062c03080fd00ae109c7b280e918ed046604a81030746018463b83a5080a317c213842d11d60d6c227811901fa018402b81311eca1bd403f80031e960a545e6444f80c203ac8e58c3e82330e8c030809518ee0e9462f842d11d6040c08a80cf019606648d5811921c10d6e030809518ee027408180fd080a0d6c0328c21019a032c15982b917f110b604e809500c231dc08180fd080a0d6c8cb442780ca0184610826504e630fc31a8c7e86b701940308c2100ae0ca41928c3f18aa099407582b9032e203c7b24119a35e439c29f409d812a040c03180610032009404e8bef01fa31241d28405188a109c0cc8481089e30d408c803f18e62f0a08cc061013a0e8c081806317de312404a83a5188a109c240842d0dea3d2c1ad8c8100c2018c5f780fd022a032c05e84490232055c0e7847f9f3e20ca227c06100c62fbc0328c1704ca03ac8dd442786b6027403080951892163c0328063189a156421382df11de113c44d82d705fe2f42227c2df11de01840318bef00ca305c15c8bd0885b0d6c04e8061012a31242c7810300c62fbc07e8065182e3fd40ee8c4d0ab2109c16f8bd111dd0d6e04e806118920254202810300c62fbc07e8065182e033406580571816203c0c580e908520d6c7b58ff50fce310c159842d01721c5481481c0885b01840328c1703f6206a1adc06100c62fbc0c58065182e015c3898f81037e09c4135815918863004614411b804e006423f409d812a0eb408183a300ce019400c8025013a163c6c38de31f0e384c640859b08ca07dc12c906a813b02740818095075a018c6b380fd0da63d2c01d83a30235095e240883283bb066407fc4810265027604a83a9075a38c204ac067013a03fc04a91b51c7102561d1809504ae07742ae855b11b9077604e80ff00ce040c0318d651c7203940328ddf00ae077471e8199080e0d6c708871104ca3e1c61186d086b703fc04e810300c6019c6b280fd0746025412b8e3901ca077471e8199080e0d6c06580bd064e471c0e98157085a04cc23b844f08ca41aa227c02700320de42eb84e0885b027407f80670746040c01d80631aca03f437a8f4b02321124640435b80c6019c6b280651bbe015c16b8e2904e20ae44098f6483bb03fc033809500c6359412b8e39096601946ef851705be10a447781dd06b60bfc15c82d711350d6e0338e11036238a419388ab063e3e9434241dd813a019c07f8e39085201940ee8dde84af095c04e4295817a009c00c809f06ea055c38d411b9902112408d40ff8576025404e8103022a0e8c06580bd00ce03fc349835b1d8a073c274851305290d6e04e8067012a03fc2ad855d0d4a02541ad83250392032c011815505e10d6e04a809d00ce040c07f855b0d260d6c42a80fd096600ec08a80cb017a07340ab86850fc210b43c6882f023211cc7cf86ed086220cc3798663090a066409882b3209110b634287e30c020e8c30a872d1082142487c435b80ce018c8de8d7684af0e8c03380270032406407fc0ff076e0ed472a40ff9cae0ecc7394095813a040c03380ff1b5e10b46d5809504ae02f400c80a0812b019c01d8cbf01b60d6c22786dd012a08e403380631aa601946d180cd017a0aa4171832310460ae46dc444f86b6019c0318d5301fa00ec1d186f1023211246408dbd0766370a1adc067197e018c6a980fd00ca368c01d80cd017a315c2278db9032e09c415c8ff50df6)) (q (ReplayFast.packedGroup 6 0x44a418391bc9fdf0d1c1f24e65887a3fba3c7c78f0f3931e67328e75075231e2834c51b20d148de1808f929fdf13447f7523589fe14145c55233958e0c0458252318cee15f432a522f8a4e146c5bd4a01a45e2e2c2808a00a45f13ec28389faa45b155c177420d8ca6194410651dda3ba042417a522b85ea0bc41408236a45310a42a552279bc60864624522589fe2e12106c20d0b91488e17f82f2a443149c5bb521f86b211ca90ecea10cfd486e1a3921980a60dda90bcbdb233d468e8d18b9e93ff14144ff52158cae3882909c6750ca948461488a36a4171414905520f8a0a14344eb520d8a1a26b2905c50d13f9482628d879d100e32fc903cf27240b052486e520386023aaa900c2911d5547fe27f8b529e8b18748cf8f45195147f633986549b47185c6d14f198c363c62612c603184a22fa8fdc1b1183947ae8cf8f4523d547e630587cea3df13f48f751f7a05a22fa8fac36319f240b681687baa3e7144487451f188662dd28f7c3651d2947b61b28d60a3d7187433386a8a3d310d46b051e786ca43e28f2c4c323c7197c8f0c2f92181477e17c87f8a3bb0bd48708154a3b719c432a51d9812633d28ebc21f202d449e89387baa3ab14243ed47bf8f7e1f828e8c56b0cc23a8a3c8c61b06fe169a242c7af0f221e2c33484330a3e12128e6c67705b9471e07b90670551358632d8d60a37b155c16c51bb85fe0bba8aac3fd22aa161a8dbc6610d01468e30291a2a367013405251af8c0a46b632d91aba33a1b0a8bbc35322ed468e3ed87cb233d2cf62e885dd1679463e06a80c3231d467e2b7861d0bc946763db8872a3330c1c17851978c12183454f518f8552445a8bfce9d0495225600b8894a2eb013404f516f8a1a27b28afc1b91f714576180831ca27b3a8434251278f161162872d0f921c9445e20d863ca1e7182404e50f18a3e4412874c15505e92dbe21a843316dd438618882eea1bf0bbc86cc1a702a9435e2b6860321ab3b3c2c450d18ada180c8b74bb5976a12a2864c1b9132542b633a85c8a14b19a42938f84a13b034c189506f8372242a835d0d50a9941a628f8b6ea0b71f243db88bea0a7005c46448a1802e22826a2c6631a8941463cd90d8a0731f2c80b503582920602815c2ff0d5940a622180349f7b3ef433f50178c0642b2355c66b06021aaa80ac6430cfd3fbe33884a69fd3115c601c78b0f7518fe601863f0c8217a48b684f498071fcc8748f1118053ebe26184c516713eb616d8fa5834a04340aa4bdb8cbe2f6c3e44f8782920bc2787d16d1e1d3dde3e585ea9edb19c48bc4f13897a131c58b4f0f886a453a709c435229e197c709448588a212141d2854a9e0700d4762c4450ca93a5621a90a91ccf3c4c2284e5d8eba0c6a5bcc52716f1394e222813d21e138b687c87e2987730ec6254e139e1e1a02708c0d103a91b3e367867e8bd715bc30e85ea9c0f147c2a64e0586c63bf26ded0d308a136e60dc8daba18e1a0a6d3c19d01ad368e15186c89b131f3c87d4d8780b63db26bcc56d1ac9359e26084c31689359632f8ea29a9b19646a64d5f83fe3eca6acc4c1098612d45954d53898212d44b04d4f897a25ba6a6c6031a99352e6908d4b0a8e353a6a6c56d21d1351625e90c082cb14040b24d3d831e3eb2388c0e50e211afe20d86be9a7703947f44d2581e61b9a683c0e1037d16fe20f85be8d8f039436348738c0621ca67ec19522fd33e6301915e999f104c6674c7584f631d2661c1a31a4913de21c84f6997f13ec86b47fd81d21ff23fdc0e70ff51fd613787f49903143c81546f180aa1bc223fc1a908fd31ce0d48154865b1574196435b9f3e0d6a637c6b9222d31960cf814298c7180c45f4c5786023c6a626c1af1ecd30b6086906e985703d48344c2981ea1f7a611c61121bd07762d881dc98031acc864488d8c1a223212ac5ef04aa30040508c1b803e008411b80d507cd303e2d186bc9807192427a4c018182030c11b803307cd2fe614180d697d7107424790a097d30bb419b4be189b2157a5edc7e50d012f0e0e4915c977b07841074bb5a2a2406a5d4c4cf08d923ce305912291d709e410a4725843a448c3da87248ecb1d94001800f17f523760f0821291af3d3c0364229864a08a235ed09d0d7922ae21081af0a75226e0ed917490e70d9445f486b91fe23f4262890c885b10b46618d889037143c237481592e2140447f481381ee15823f3c6790cee0e723ccc2f5049e3bda3a4c67909460b72396c36516d11c6e24d8e948e230edc2a4842e8de3093c2cd86ed83c607da36ec6551f1e1b4e2be80348b43197c2d046c98d7218f2360c5b523111afe2fa83e68aaf079c7814483833e03bc7bb447f883214ea225c10d1e81109e30b82a8877705b40aa42bb81ee07340ea82a9056f144414ac6b7221508060d5831283bb193c3298f29023709e4108411981ea39ba081c6e700f2030c0108398813b19842b587990d0102563048ea28083168c8c74017802e025415d806319f20ea41d68d72802f025403381190576005c1d483ad0082027432685591cca06640ee409d8082046404a801707520eb415d80651be2040c02b818b0402077470d8e650c72154c21340418232027404a8017075a0aec3498103007612cc08a83a3008213ac8e6843d0fd611cc3d7811b052907762a08103002e02541d481190966) (q (ReplayFast.packedGroup 6 0x179a697cd2f245522fe76788bea2db092c880c73d0f79436e260894ca16703cc0c24dd78fb615b46eb505183fe16a27d7c12703091e3e3c784868a6f106429b4f4b95fe0be45464efda152300e8b685e488af115c60188be95bf140c56f927f1621397e17c89309b7b10a4828478987b60d942a78d350f1205243e591d705e9359e289812708ea358602a8b6d9f1e0dda5aec605232d07ae91582f5005e07aa5a7cf110f652ce608e817124560bd40f5c033088e07aa598c3650a9e2c66601858c96170d948fb4a99850608da473c4ab095a107429d48df86be191e7318e5f07da33fa2bbd1010f3d121686d895e886f145c5e843f9a47e25921ecc4b512a10f5630391de865b198c859411788863aa201fc5d9007d024620c83e2807f00fc4c78091007e0cb408b8b3916ba131434287e30f0a0d7c2a7411789f6146c12b8b21098e1a143f587af2451024601f85d7065a2dac5a28b971742140c28d8f16807f00fc08b83d903ea34b41968091165a2a2c46f8b4f0c0e15dc26286850fc61f843c28f431d2239045c38b4f047e0d7c77e845116da10c49094091865a2a64263823f24a2239c9288a990d7218543528ef702e20ac41718931098e197c33f87eb090a1f8c3c287730cae0d7c214864707f2114404283d50c9210dc048894295332c642618a650c0e197c33f87e30fc23d0c7488e410b962cc21ecc1170bae26421dcc4430ca9045e08b832d1532498c1dc83db242e0f621dcc65f12ca1314857879d07723bda54cc65f1532131c33f87e515e70f6c9044a99865a095c93c851b0b96493208bc5d7065a08fc08b8b3b16be0f6c1af8ef70292356469a41179c6a0cb454c811716452a6671a85cb1dee05246ea879f0f421f2c4058e4124fe2d0a473c5cb0d0a4a0c5a9476da40a375212bc51b0a06197c26190af0f3a201c9038dd4807f175c196823f007e498c12b8b5f14ea2d74574865705f21fcc3e2852507b3172c5ad4257807e498c196823f0bae0f6412b8ba116162ce454c8faf06be36f21ecc65b165a2a2c57e876d1715095e01f832d047e175c1ec865b06be239c262825691cf0f6c54d8b0d05f2172c8d1476d8cbe13148f043d98cb6498c56e8a6705f21fcc77b8f110773052493a403f865a08fc2eb803f24f225c41ec8a7b16422bbc1dc8b6a87b3488c08bc3db022d0ee632b84c723c5045e28d91eb022e131c34287e52411045e2e58b68807f0cb411f85d70cb600fc6b38117172e494458191e31521045e6b3851b25121f8c3428f17168900fe196823f0bae4a1492881f523ca13040ab835f08522bcc47386850fc61fa43f087730f0a3d0c3b68e9107f20ffc22884591c820ee41ec83d5086e00fc1c581171e961d8a473c65b1a5a2a4c4738b0516ea0be42bb87f31ac21f1421885250caa19d45ca5285865a08fc2eb851b1e2e4a12944c79b1baa4a1e0a48ef6a50b146c1ed86051c2647ac2e58b42a4472b645318b2307b60be432b9222a5071f8c3f08f431d2239028f2c65b166a29948f28adaa49b2c849268b1ea5030b9415852738a4e496678884f0a47f12dc4bf50db897625ba579c4c121b63bf253fcaf305f229fa78bc35f0852130478b854ea34f0b14177512fa22202fc0d09156a2230bd488882f0a1832adc91f843515813f9614891a69a631f3c7f2461f83c64962292cd310c3a15bc897423f8a1249ca048c665218219fc3f187eb0ee63d0c3d783ff0a96024411f85250bce187c3538f6905813c260a8816d1e1149fe21a83db09820d7c214845107f21dd43c4527d8cca434a93dc35f23d1434e869854ea4f318343028a7a9f9f3f3c5c58e9b174149de0bf818301de028293ac4351d3549ce28284ff169d49c62b89136a4a318149284dd5886a3752931c6050c1a2a622bbc5770aea498a937c4c3098a25926dec2f923d1191e32586471b793c4e7898ae8a4db0a4418d4fcf971610d45af4f13898e2b6274acab7098a2aba6acc99912da13044bd48c988663582415c0171055230e4648d591e26230a69ac4fd1d2923267e78d3511913f3e5a48b5f097e2c6a69ac4b9098a2c9a696c089005648aa464cb3b096e2dea461cb4d09762c8a2ced199060e05440a182d6865b144c7e7836b06e20cb409382b1211a0ba40f78ef71a6a498c0a88d94865b3f3c1b8836d06d6144c09382b1211a16740f786a51a6a498c0d88017065a230c45d88c91172141487383db1a5a22da828cfb70a324142933c4e908d93f3e7e7851324953f3e2899267087a3f3a935c3db244549a692d82f1034205fa933c5d90a2613a4093847485e7022404582f2a4cb12f42638960a4c700d4930c1532455497e4b284bf12fd497606185369a6b42340c2817f1a6a054c05e8034a11b0224846525b82fe060c07781d4a4b309dc11b5257a45a0b8291fcac1247e1fcc7888e9aa4ab3b4c062853a9eeb016c7ba525388522b6a720c56f0c3a44bc6544e358c0a18345524cf59c8238d41f78cf4a4a31834548524f8a3e2bca926c3db23d5492e30a9106a493149c604524789de149c57a524585fe48ea921c43d09a211b2920c41f0731488e27d87f31e221f6c3e5851b197e453c0a486490c8a17a47c2821f244548fe27f8ac0a47b052427a523b8ce645ae17782f10aae05440a9916aa4731ce43ab831b06420bfc0d882ef030a087c0478248a37b) (ReplayFast.packedGroup 6 0x2e2c2898ba10ada23bc8978d2d0a4a2dec9178669056a12cc23a846f06b201542c38e8b0f66078c748902b05dd0ad65bb81eb174244bc7e78ef70a4a2e2c0a492350569149609385130ada23bc21e847306b201542c387b31d221f147208b9f0cea478215acfcf0a26049c0f58ba10ada2a6c897865916f648bc21c86690a4a1bbc3db84f1161a1e742ce87d3056a2b3286bc6750db93f8e21a8e0b8fc61f843cd8e91240e13c256fcadf1f6d35fe2b686031d451b3e32f86ce9acb44f42c44c279f26382c4034b7796ee3f3c6b282571fc6263a5bbc03f024e144c77b81491afe2ddc61384fb0cbe146c8f2920321ae10f487384cf08e6485e02a8376a407180486650d79dee05241968d791309309e86b865f2406182c613521188e639761ac858c984f263c32f90d71cb92dde6bf81271dee052415881eb007e2ddc32f8513024e309a7f2c2f91fc9479621f847308de0d642598b5d0cfe1f8c3da879b0b0e19242784c2785d64794196892f065a26143058c2696ef35fc093851321ae197c5bb9203a33a2a425bbc65f0cfe1f943058b77160628cc17c829124712dde3058b76a3cb10f4908432d897a0cb286bc4b321ce12f44be4d7f824e0ac40f590d705c647944d2851b16723bdc0a881410292144c01f9203087a35fa901c47306b2015463181f70f66078c7668e9105de19748154d7f83d614d4289894b0a3613ec335856d0cb20f6c90184f306b21e743d08473101610c421f86ad0fa60f9415a8d7ea407318c1ed87b31e2213ca86bd22303d6049c15889a50a3613ec0f5912f1dee05242898659007e15b42c490d70f663c447db84f1240610c490b47b78cb20be41ea86c30f421edc2788c630862487a91fc4cf21cd48b60a18afb0dde0bfc92b5223824e07ac8fb8b9715262c148978513146a0a4491c87b71d05485e175921188e619e4902c0552075480e57d82f9151147de58282f9152547ae32f919d8c0639727f1c60309862dda6b2c9791f9e15b472f8d649ee33dc477b4fcf807e07ac4cf8fe303d647ac5d08ef7029246747e7459d967216728f5c1eb23d626923b6c51b0a063a44788876d1e3547ae7f1850323ca3bdc0a48dd5233b46743ce51e583d626428f1c4430af6484a595d11d1655468e2219138a25f182c3018aa4a0b7140c28d8dd51f323c6a5a4c51b13211676894830705c6155c5a486790b393f8e0f5897a8d971b2c3424fdba0b6468a5bbcb770d09089613182249cbf182c3018a7a9cbb19fc5bbcea11d052d6625c897e969f0bac15847a385f23f8c60e478f969e318a292c78f09e10f66219902d10e507ae53483d9007e07ac3d1852521822d62292c1eb07b200fc5c284ff152a2c1c17c8b9b0c0e196c3f987c50a4a17445cc47a383d60f6401f8a9517362b2472f8b59170a13fc1ed8b0705f2181c7ed8f1d02922ddc31f8439043e3a6c51b82ef0f460a4417f8e5c9cbf07ac1ec803f152a2c1c5cd8b852422397a860c2e521b5397e17c86070cb613f49014b1b86020c6a0f5c1eb07b2265a588c4390a4e13c20f5c1eb07b23c745348b11047e46bc32c823f0c061f6c3dc85dd1cbe2c6a5a4d22d05b107ae53481ea8ddf19a421c85270dde1ab259cc02f24c107ae301865907b207ac27c851312aa24cc1ea89890f422d2433982e516720ac25a4c2f9250e2d220f5c3d903d63f6c093814905620b94860912f1516292454083db0a4e13dc7cc8c56a25f44bc27f82f90c0619641ea87db0f421ee4631835908e610c474d512f85f2180c32c91e3145a0a4491c8eab06361edc3aa8c630e6e0fd48a350c18c062bf457a852707b647ac2e88b0883d70f6401f893303d60f644aa823f0c0619641ea82f90f42441c4c48b49029244bc1784b49847e1fcc74890c124ea46ac5a441eb8ce648ec172831103d60ac40a9805123c9478e1808ac0a357149c62b511f89fe28b27edc513024e49a25dbc08d1fb52c464aa82f912652c3e53a82f915d12b7e0a4817e959f13448734a9fa23e1ab21ecc3d914d31ad41748ef7056205c40b486a50c720ce21ecc03f07b22b3c5348b5d13163c7454f865b12e92a7e935899c94d314145ae8f4b15be0be454f8f1d14ee49fc2ee8a6895bf3c7457585dd15bd2b3e01f8b5d07b214d4587898b20d22c444ce864107b647ac8a78bb70f420f941a98355101619548fe8c570cde2b3a588c03f16ba0f648f18b0f2356262a587cb1115fe0f6c83491eb0ba22c3a8f1c03f07b2255c17c89349cbf0d8463143d98cb200fc5ae83d91cbe47dc78e851b240a0f6c93591eb05f2478a902c4fb12f2177478b896aa3ef196428d91ab05f224e41ed91eb23c7174449b51ab8a3613ec3e7926b100a261462b8f93248a252286dc1270561397e1ec803f16ba397c78e823f131e3c7432c893112e20be48d54e5f87b2196401f8b5d0a0a477c72f91f71285397e180866b1cbe3e121ecc03f0a0a254c1ec8f1d0a36436c57785dd1e2e2b8286dc51b16ba0f6c8f591e30f12177486d51e38ba22bb21ecc95b12a600fc2b683db07b2478c49e91f78ce648ec17283110562014408e91e58286400c16e51e38a3600fc5ae866b129e144c0939269029232fc3cf87a10f96202c2f4912d0d590f661ec87889d33191474c51e182a6022409386dd08e5403628d900ca3bf146c28f897ca3af146c92751a38ada))))) (q (q (q (ReplayFast.packedGroup 6 0x18b26f6c41d0735293e53e8a4f1536416c5494dcf890233226ddc4b30952230a6b6d14f248d29665298a591c26295a62ac2b309d6315472486a71b9d31566f68e1718aa36ec3ec8d6ca35b248430e89229ca32dcc724cdcd1ca20c647124e278a8e387c18c8e4d18a60ea47274e1f987a386c1d48e1e96af38ac72386a71c912d365a691f116ad373e6e78e2706323fb28cbd11707c545ae50c911d143d44f66b48c4b1c2a37943ec8db4a2072aac55784c315611db66b786850fc229241808a5914a61db452b4a499492291412b8a46a1a73aa408e82b0a0db1834126506383163da2789c34523153a0e932925e9ccf0a441224e5f85ba38f608786549c5b047401a4dbd81a60e6a246c499091a19526b9cab51ab135be54d851b1525359e00b88749aa70a1c1084bf192be130c4b24bd580ba2f525e7c50515f710a42a8454ba3ae152c7cd8ae3160a36f457d454b8fc61fac3cd87af197e494c2a54b9f8cf23b125cbc5131d1600d408f846e962f08fc58b8b0c8d5f1abc6548b950a362e7a5bbcb7715c62bc42608b0c96ef3c4c26284c315b92b563338ad4962f2d1c58b4b73a3be2624293897e890b354c2424b15a3ae2c523b2c05f0ec92d1e582851b16192afe5638abf15623c5c5664b398a22440a590c10b0ca92c5e5828af11e2e2b8a588c51b16ae2c4459a4b1595ba2bf45848af50a4e0e0c71e4b1188520d7c2608e6296170c0482d4af986023a4a577c30920c525f64b884b912f92b164bc84b913092a26544897894ff29fc4bd4abd86023fb255ac92d098a24aa559c979098a25aa4b7c4c512dd22fe1b188be954b10d427e913c9513261425b896a94ff25b425b898694f742f41774a699ae62fc41d68d6e919312b483684a69107005c441478f9f560f423c1c4ff132117963c78e9a8b3b030405f831287ab15b42f241eb83d600fc5e781271dee05441ea81c911910f560f581271dee05440a4803f179e14445ae859d07aa23240d88a69103611d4328805522d6400c17f878294d307ac093803f179e3bdc0a8859d119206c41ea8b5d0a221364534803f024e0ac477b8149179e19448b582ff058a1e0e3428d650fc21fb42b6875d0f060c7460e869b15221bbc543478395f2121c581459d83d600fc5ae8511024e3bdc0a88149179e0f5486088c903621e0c40d84750ca20d642c687bd0eba45ac17f8b390b3a307449d478383d6049c1ea803f16ba144426c878314d31edc2394783807e2f3c0938ef702a223248608149167219448b582ff036219642ce8a69154a1e0c5cb48c98a22061402688c894d315b40d885890f7a1d7460e831d15122a4c34d86ee919314440c280a1214a2ff2243c669090d1e0e27f87a28b3b2c1427f922c87ab00fc09382b107aa206c3288d670bba0baa1ecc127169d0f5626d82ea83d71e0c1ec803f03d614442ce920307aa2cc456283650a1238b434143d58b3a197c01f86bb157a2d541ea86831d462f0c32485171c151e26332919c8f0707ac1ec8783232e1e2432f836521a62a423c4c7890cb20be42848e208f13197c1b290d316051e0e32c8e5f15de29ec17c83d51c41191e28b8c5687b347ac0f543d589fe2d520f5c1eb16ba0f643238783154a2e5c21a83d520562c523c1c6470f1207ac1ec89908eef072428884d321d5191e0f5897b07b32d7401f85110d6613542ee83730ace157c0e485311dee0f8c0b583d90eee0d94323477795de2c845aa8a7b09fe0be41b08ed087b30f6401f84d50a221acc338855f0a62159c0e385d10bba30045ae8b391e4a08a436f82ef1d06078c3dd81f70f1600841cd84ad086211461b2850908a10f6601f85110d6613542b381c7180207240d88b5d1e4a08a41778e83043e1ecc3de87c50eba405c1ed8ae714e6444c55a43d5972e10d427e803f0d7607242888bc30ace145c244849109a634bc5a281491ccd08f628b856083d707ac11e89a520561e241b283d916e908f64bd81eb94d208f477b814916ba17741ea897909fa0d942a787831e222c440f58a8687ab2c0c5b98a9116aa0d9428488c8847b3bdc0a8814916ba2ce40a191e114fe177458587890cb22b945388b17156613fc1ed82f907aa0d84180863f1d561ddc11e83fc961719643c484ff0872149c27887a11016253c62b8b77148929fe5858b4714fe14248d64b0b92e214242198b0aa3c319cc91d830f05ca0b742e88d26a27b49643f95101a2020932897c03f16531adc570c5110d4907ae21a865903d60d8c8f4845105f21e0c9398af883d72b840f58b289ccf0d8c73384f083d70be40f550a5818614fa815c4ff0a122d5a7e7c361237d2c565b58b1505f247b25bbc4f10f420f544a748c985f223225a6c43508722d3215ac51308dd07ae2938b76807f00fc15a89930a0a3f3c28981eb056a00fc09387d3205640e625e89808fa7049c28987d2a057197c834867f0fc21fac74887af0d5a153417f81b105de3c7c0c24fcf807e0ad40f5898b04ae25d26c1c4c312e9351632b8d4483d70ad40f5803f133d34b63cf83db20711b4e33a86550af715ec3694b7788721fe485287a105fe3e1c278478da46200d2243c78d1d2210e429384870d5a04b46c142b596ee265c15a8ba18cbe35fa5bdc5271c1523be3328d7e8fa710f48738473099e1ede02a83770a4b00cc0fb42b596ee07ac7e781271dee) (ReplayFast.packedGroup 6 0x5e40c2818315c206741b881ef21a63aa47458b97021a0bac27491850cf20e6c29d84b08a970dac23984411d510dae1b5843f08e50f7e31285f8858319d47624027807e009c82985cb14ea05e457082cf058213ac0fa8afd0c2a1a942a587330c7618cc6118b17221a0f7c4418a49162239a47408e251cf20a441d28a2094eb022404582f48e670dd41a386331845152e0fa85730c2a00d411a87330bf10b0653e8a9b0a062b32013c03f0b96009a100c08d1a81009e2b98615059e1a9431985f915c205e42cd84eb1846009c57e8233184644341e98d5701161a143f6875d0fc23a442b98ea907be0d4c32a82c11492080433d854b05fe0bb41648f27030247ec58a454b847e195c17881490a96296617c860d1b1108062b981170401292629d847f0edb06bc1784201895208045ab82af0dbe0612160cc23221a0f4c34287e30f0a1f9416085350eda352c9048a6706be29d23b6ce571cd239ac5748df30b462a3a160ca59047e1a143f08e910fc61e6c2b9811714921db462b8517095204b410082c105e22af4325923c95fb054c08e818295d3153c28d8a748a9708fc2a58ae914b1289605d80c70551237e06a8d668d5f09dc13e85f8859f144c28886af15c20b3c5bb81b11ab23e6c3f6875d1ae649bc7d88a25098e2862357c8df059e05b457085110a2613e43508afd036218542e5863d0c362c5c4418acd21ba1abc8d28c1c91bf172c57086a10a22237c57e8615059e461431e91831c2218b257ec511059e2b8407b8d1303a92afe0ff8b0091bf0b3c0b68ae10d42185417882f505fe08cc78690570c79234e0248078859f2bf457085110a261a840bc803f1ade2afc0fa82b100f204540b884eb05e20bd411982cf062214ec04582ff1ade185431e80f90b36186c2fa914520ea019c5f68dbb1d262cac46f88d2859f13ac30a859b0c7a186c6798b77059e35626cfc2ff1fd936660d28142957f1a8457e8511007e35bc0bc8d9903ea01e41578abf02fa0bbc0448151046620ac07c80d69b332b841754abd94922a3c5068d4b03fe37aa167cabd059d344e0688f5495fb2b842888179007e15cc57e827b055202ec05e859d022e2afc8698d990a22144c46184eb02f20d1c679ce331c860fcc6794abf8ae60abc164817d0caa0bb455f4afd8a22144c570803f0ae605e4177808b03c609dc15480bd017e030c29d8d9f05e2054c0b8803505620bac08b8afd1b312c3e4b6896512be095c4b14afd918613ac1a38b731a252ba632b860d1c420be45878afd15d234d23b6ca5914921db462b4d9f80420f846ccc6351845359e06182a895c3185435c8ae10d72185484586b90c2a1a946b3816d02ee2cec1584d6f8c2a189c88b8c2296770c941784b2b96762cac5914d6d8a7645426b3c1f31acd344e6898e6907e63a025bacb7507b62e0a6b3c03f0d7205e46b390551846189c6b682af0c6a0ce26b6c08b0d7205f4176882b1e11359e27585730d72172c6b382af023a0cd419c830906160a9c6b68027804e033c1f04d6d811a3aa41ef87969acf12bc0be82b102a2054c23f82e3028212a433d865506a6111a6a5ca7306be29926a0c34700692e2e099800b0f6105fe07e813282f305fc18a91730c2a433459481f50a2605ec0bc817305620bc40f983231ebe0bfc18580a101861b2429d859b0c3613ac7f68d5918aa35046a58b11171535065af835f167531566e08df318be38746a08fbb1b31170e20685c29717389463e8d9f1b9a3eec6ff4afba3061b22566ca9314fa35bc78b42278bc6089a55fc6530c2a17e482a8627149f0d4c1f0417f8c2a166c0bf8513024e11cc23a843d165213a2450c2dd05b206ac0a1488395360be455f417f83e61854594803f0ae605fc46181f5010e028405e80bf022e44440b78b4e859f3a542639102822f045c8b2417f83e61854594859b0b96021c01f857302fe05240a9817302d605bc352863b0c6617e4611821f1aae0bb41e9910d08fe0b3c8298ea906a645cc0478b171106228452782f9157e2b343aa880524da307456a8e2714412b3617c87370f36091465f829114692afe11f8b3b16be2e2c306927a91432c5c11f923306022b3428d8abe910713ac8b28e50859f00fc611910d07a60ac42b98087011e1a143f1873711063aa41a9823f0d0a1fb43ae87eb0f5e1f8c3b987e522e6023c1678d6718aa2f4445092091ada29947138afa9adb0be49368c1d1c4e2872450c23f0d0a1f8c3cd88a1151642a453a48a18cae22826b3c23f14b218341fe83fb15d248249294ae995ba0d7c5744c55847e195c1808a4911430be43068e20859f195411f86850fc61e6c8b282cf18aa152c57e8ae9086a35b2441c8831ace228417c8e6682ff1854594817f02ea05e4934417f8c2a2ca401f857305ea0bc41408fa70b96355c17f81f522e6021c852905302fe186c31980a10d4a167427c817b05620b2432a81170d5e469489e4117973e045a89ecb17227a47dc17c922f153629f478bcf1714dd44f649d926d1249429630a8b29007e0bd417882811f4e172c6ab82ff22e61a143f6875d214a05fc82bc61b1fd905fe2b981f50c2a2ca40438c230142167431e82b30d4213ac0bf811d055e3aa489e835320ad42964418d671142416e17c926c95ab1ab478d8ad49c2b312c70a82191bc9392605f90a49c2f0a141084e138512)) (q (ReplayFast.packedGroup 6 0x3576001800d1ab934861e080768e431c846414bab880a2eac3e88f7d070e0cf49268c929757061c13480eb080a188c2f08bab070e3df43bd842f0a823b2423f8031190a064c0c88c9119060b440a04bab86763b2211dc229191d089619f8c97067a324c007826901d6101402f86eb0f021d4c21782250c46167c2d18c890476493464e43439aae322a11dc6a71e5e3242112c505067e0cf41a1801501d6101402f8bab0c0a0ff43b887750f8a1f6c2f4823b0449340e18c8c90985706ac0a2849319360eac64c47f5a53a384a114c1870fea321c36f810d028a32140c98c91064a167411447f5831230b464246f79d660e8c8488c93078e325468185a3067a3bb48488c9301ea020c139805d0b461fd4209833d05661bdc6438c8f1856324437383a3070e348464c526f8732128c7fec6a71939398e7fe84b09bf716cc6fd4d59877e1b0262fcd5918be0eb47314d59874a0ea463b4bf19ab22fc493792c1898e25ca95fc2b1257b014409552bb8c1a24d295cc4950916195295bc49b09423ca295ad1d712754ace33c84aa9a934acc6a483ef19314ace1f992b187d2325a719c41f1c66171401983a0a55f17242ef52ad831611f409b52ab880a15241d5842ea55303f471352a7881241ca952c05506f54a8e15987f4a0e7039483952a19ed237ac0098384a53f0bd40d382eea53b17cc17a529b923a244c0dc88f484971834125514782c6451a94cc2f905f626ca45cc51b1171484e21e921284931cec124511b886612e42294d1d8d6e446a216c42d1a394a5e26c90eaa52b0db45d4529389b2206a601c0870116403a277c3db0c0a300c27750d18cb24342948c43909e14a3e0f98a24a51b11a41bc528b9efa0e1a690c76b1a414a2630b9106a50f181428687ce97d32fa412f528588360f8282ac08b011a4152941c2b100a2499293fc2fd0a0e1f3a93ecfd706713a86750858aa4f70c946264ff79fee341a93cc23122513d267a48586a4eb15ac7ea527381ca2fea6a0c6651a8149b62618994a4d719dc1705265846208d40fb50518cda4142931c35307cd498616c82dd0356397c8b38142a1f343e48675041803e4102079c0f3039d38761d98e1ca4bf2e7c01a4cf3884233ca3b6c1a90ed9496607180e701d63042604c51b1811474e2888154959b144c8e9404380862b3290ec4c324f933e667c84c52439495e7cf850f099a014c2364e09887238221efc57907bd494e2898472975310f45d452518c4a425a74cc65105b1303e2098c0e9b0b036c0374d21831a03a437546a98a363a447888e990d5132f632d850b0f9d057e0d6853e82b334840af81591979348665981611b09347e01080769a3b326c68e815b1a41346668c815b1a3d231e2f188c6a49f0404099524d88324602923c18d0d9d06f60c581bca48b079c7fd523d8b62195291dc03900d92ab63328663155948e6049893aa45f00749175235806200743088376a46700c40aa4d038812104c681522f80620dda7f8c18b1fe204c2916cddf057238a2911c6b30acd411e0749046a43f079c13f820e9f3b041c7ce81409b3304346cc5207882e0d341d05203a00647ee1718051056147e6853838723e3003c00a8edaa0a7184482951ed850e085214bc0e3052e01ba87ec51921f947a62839104984f12f461351e58a1e1adc5f046cb886612e436551e18cc2187435451df88320f828aec2fb22b9475e49984c31259474e745846ca22f445c31385f683f30bfc0fc82d8a3231f0c40451518c36368a89fc445095944f617182b0a20707cc46a50d785461ae419b4e218cae143417d8e20a18f01541004dd78cb2375a862c6172199429603182f1021a00d2119c609174d08b6119822d007d42560b781549fb301647ec508d8b7a345283ac40508fa4642683c40b067e0e122a2c545031e341a82bc03b227d40ce0cc9032a0a715cc2fc4fbb9bca0ae47154f6581c601ba7aac5791c853a0674082de9e2f14143e74f0d87a617da45bc017116d3bee2b580949d8b43cc42041bd81c206f47c6806c9d2b20ec740c51f106539e628184c320d539ae28d8fe29cd3019c0328ddf0902379a733c06500c6193c16e45aba24216aa728c0e301c20c7a721c613218938ce2e28d529a77101469d45c38a2e170a1efc60f07bd0f5630183d497871aec5e14c65820e3192713c05b1ec938460c690949bd7016c8e9417f831605fa5fdc3b3007a01b238fc71f0dae01ac00382068fbb34ec1d68edd0fba004c0028bfa999302046644dcd808e3c826ddc65923f10a8632c87ce85370a8414d80d69b2b13fc3614d7380a63bec0954d6f808a01da6b3c7b50b19352e02983749a8b0fa46e54d41a18e1a02679c27d188130760dc85070a992d5e28d8f1a965744a4183824f066d2c5e21190ad0a692c5609e8b11895a37b42554ae985921952570c65102252b3607680a0957b0724849402783e6009a54dc5051a8929660608e10917706840be4883806a054c178435788860d5a1dcc67907710dc628d8e0a859f0bc40d09110804f172c01384b3059e1854441812721ce2ca41b89053002e22ec25e88b69107009c30a888316523562441c6151652009c5708b77047e195c52c8d728e6718a4357863c8a9710f486b4027804e05e630a8b28804f009c57082cf02f2049c0c18185033a36542e58371859e049c846854b06d6) (q (ReplayFast.packedGroup 6 0xf1464d48d79932347c0348c8926220204001800b190a06940d38c831922235c7fa531d8f021ff2988c06919124c7464f932104ca4c42990d31d193e326468f807300d232240c386e104324c4298ecc991a3e03fc64a8069191201740c382731f021b545fd806d192600dc1a283bf20314c6624b8c82a5a7326468f80691912061c0cf819d03424b4c64152e5991a3d7631a8c9e9a3f03940748f5c80e7167c07f8c9500e62ee41e38d1e9edf078c7a7c24f046d347e07f8c9501a602fc68f839a80e73dbc0348c8904e2080c0fe8c911e9e01ca7b7c59f01fe32540698f6f20eb34546494f6f993201a4644805d030e00f45fd90750da207fc37987b10102002c6428131034a320a07fcc9900d2322402e818701fe320c0d581a5035a067c6488c85193a321c138808101d23dbc5dc83ad1d5d3dbe7b79192a0c30e948304f6f993203fc64181a5190a02040c38069191201740cf8c8701d206ac6488271035a32741d18eae81ff326420280691912061c7b78c8701d203fc2408c9d035e06a4969cc91190a450413882b926454ab69568bb881ff32647b78c87080a03a43ee8bb901fe326c956c0bf1cdd3dbe64c840500d2322475d819d034606845dc8c85193a324407284810fed03fe64c840500d2322423e80ff190e3aec0ce81a11772321464880e50fed03fe64c80e9263201a464492ad01fe3dba206c411081a32528c9c0bf0dcd103620a840d193e325c1a686c09e9f3d3c038507580d2322402e81871ec2020464281a5034e1c846484f6f85723242071c0e701c63d766438ebb177103fe0c381ab034e06bc641914101fe3272039c1ab034e3d74641406980d21484993406980e601a275cd2d1192101ce99382b300e6327c64180bf01a23ae464a92d30b3e084400f803320ea01da75cc0d1230d1b962de821080d3320c03486e480e74ccc05f801f1d7201cc0348c828dcb321c0d08c91034632740399333262901ce64381a1033a079c17b406980d2327c0f0933280d32ee40708187265a4ca40348003000a389c13486e5263a3232034c069265203840c3807300d6002c6a3407380b201a40c380e126523dbc7b08c8504ea069c6484069817e0344034919325ca4c840398068a6430344107801f017e3ae4034407380e6167c2db85bd193e3254969c0bf1d62324c1598ebb190e3264209833d01d20e94990838719221d9c0d381af1dba45048198c9c80e702fc0688073042144d62098c9ea0eb3aec64383cf1d6244d464d8c93192a32649568edf20e901a60688d270b6e327c99885b7193e16f464a841317724c9c0348c9d035e068c3728c8680d332542408c9f0b3e061c15981370dfa1dac995838b00d2003c0098e2704ea09bc9698c90a66703447fd5331990606ac64881ad1ff94cbe2878472a65b102464c532b89020e22994c2b3264f03445de5325875a3262990c18704ea104c9908481193a06a464291412647020471353219bd6361c041800f19160e2c2cf8d568dcb2ee40708c9101a207848c38d27192a16dc64f827508261b949904f5d9eba3212990cc8503523ff2372c1010102061c06886e4a63f0acc107531d86223cc298dc41f07414b4e9698c8aa6334aac3c086fca00b03dc80253179ffa327a98ac6a7193d4c4e3538c90a62318d4646530f85121b0420f802d01ad4c361438c9f01aa0344353930b8a7e32721cacc9f081203ac2cf826101aa11dc1c883951906016c0cb9307191209fc6458d290f4a188c2f19309895e325a983c19700b60ae48d48f811f121c74008820aa353002c00691a8a4df0a143bf8c88872b0e5493753058cea0354256839510054c0e03b8bb8a6031ba43a882b321314bfe0c5818d19060b4464852fd9e9e04da7e6c7811f9a14f297dc32318994be60a08c82a5ef11dc2408146a5eb128c64e52f39ebe323a5c5c77b0ef23dac5c552f1878e1b9a89ac3c70b7a44d41cd52ef8036023405d8c9700ee32641e392e319294bb603080f501ad4bae041826d1f014ba664782cb191144ee7c7913aa5cb323c1658c82a5c74b84074805f080602149728c8d248a4b8c3bd8f81031e062c0c48c9d1906321408692ab1f7e326a973c1ad02854b968488564a5c73df4683847725c6062c0c48c831b323212971d24500be021420180e90f621de477780e92556326a922c26104c609941348c8b1912491464f52e1874a324c02483a300f14b7e1918c8e828f051c64152dd8812327a96dc2ed19154b660d082baa5af0ca464746f780c23f9c7f58c890dee322a96accc319393ade072806e8fa303ac217475f875a0eac1d28bb919363adc64942258efe32240f080eb0ebe1de43e88f7d0f4a104c02f83ad085e08942cf8d571a4e322c1428d291922065c64182130a430b2c6474225875a104c3eb8fdd0712089464b85211756327239ac26f0e69468613b91a0a4c7106493152d3a43e4b461628c8e97b3020c5ec52cf99164b361768c849d9332643bfc2730b46104c07592c917723bbc75d8c9b190e4aac1d5877b0efe3df43d283870712188c19d833f08f2178464b8ec919394b2e2d184131efa1c741c3801500814b26075827304320eb460752c7880a3262962c5e10c453ce6132805d1db61ba479c81d903b61e9411c8c8b0c460bb42f0922aa587188c2f083e68897112c6474eed990e03e40c68ec31921) (ReplayFast.packedGroup 6 0x327c8028c8d0812450406c876f192202dc644810d190a02043a08f388e0b0b4c64f932d0e091d0605c8c951e9e167c68a86c48e0b04346428189010202cc014802300d23d3c06b80d9016e322402e86eb0f0202e464a8741192e00c4382859f240e0e6c77983a3193a1ff464c4705816e322402e810d190a02040598029004601a47a780d701b21ba43d28741192e0b4c64f8031258502e61698c9f228200a401180691e9e035c06c876f192202dc644805d021a321404080b301f6168c20990dd190e062405c8c2b214e3b6c3828c9d002a0e2c293814ea1bb036475d82c30ebe303c5dc474185a6327c2078029004601a47a780d701b202dc644805d021a321404080b301f61d0464a91931de6437464e519385a6327c2078029004601a47a780d701b202dc644810d190a02cc07d919326151d061698c9f016e32242d191f885a70434087923d05a64a7432a42d39e9e01a4086876f192248f49208c97228200a401180d701b2321405980fb05a60c4c18a8f07191a0a643a0870119fa3274252904ca48317d417a523d9e9e1dbc648810f1bf6384a8fcd1410052008c0348f4f01ae03643b78c91016e32240868c85016603ec2059193193a30ac0c48c871d760b0c3af86bd177130ae0408ed923f20acc615519380ba020486e51418052008c0348f4f01ae1dbc64880b71912043c0189141192a200c1e38bb90432464a8a0c029004601a47a780d70ede324405b8c892282327c7649193991a323c16383230b39450605b8c891e9e043c6fd9141191618b431a85f5191a326464b821917723aec9718c86a283043410f82f49e9f04343d38f4f05e943760ca80b90e0a33f27fdc419192d3d3e3b78c911e9e323c114c2c704513d3e20080b7191201740868c85010202cc05c86e90e0a1e947fa8c9f1ff6105c64a85a31d923234962802f1e9d3fee0868c85010202cc20080b71912017405c87051fea327c7c08f7d018603ec00e8c9719fa327420e8c951932168c19f8fdd070e2ee41d180769feb03ec210841b04ea327275cd2c7192935262038c988f4f347c64c476f821a437205bc521016d171e2e085c70ca91c1e03481450e0719d491e452f805e084205bc02f041d02ce0598261005e02dc107427599fa325a05bc0b3016e327c13a8eb887bb0eb49708bb8816f02cc130802f1ff502ce1308023005200bc0348c8904ca09ac6468c8b1a9202cc1528236816732241358c8b04e2324417680310052008c00e8d4904e6327c01785f30166327482684451e06129408940b3991209ac6458273193e17d464b85e104e232441768c8504ca3234034802904c235249768bb9004631d46438c99016e02cc07d80310a8e13b467e87030e0e1b543b787a707ba14bc004833f08ee325492083a3071135266448273193e106c64b841f192a0cfc2108c9d04d6322c1328c8d04e2324405b80fb05da32142768cfd0e0e1dbc1ee85e10f312cce0cd8229058e3242225c199032a066c6418c8508963242137c069028507a67fa92b7193a07a495c8c9b03ce007c137908d0d8b324c2578d4884df327c645826f0106347c0618417071e325c2ff85e3260614a62a1840900b20edc599842f0a521b127fac033240e0e747fa8c969d5f063c7574ff5877e1592719c5e31915083610692308687065c02d8d1f1fea450436886d50ec21bcc09b813108ee002c0098f7f193e38cc64a84050fae4bac2cf8342a283347c5fd8c931f1e01b41d183ad076e325464d81dd0b7a4ae41ce4ff5832e016c68f80030012001409886fd1ed634dc3b5859f0fae32542e28c9f1eff102413a8f809ecb08647b24deb992a37ac64a833d080a0e8c1c38f7d0ef61ff2776cc93192a0cf4202805f011a0e8c68f8069083218d464f8eed190e3dfc03080f525da3f9c7f5827b1912322c64885a3031a4a2c9754f7f8c6a327c64a8c9317723dfc6f5c59f1bd53dfe2028d1f0e853bb60348ebb01ee0f442ac92d703a9340e68f8d0325563252681c3a31a061ff464e4d03992615241e38d031772327c01e92a69a0715240d88d1f083e019c14683c70b6a34545dc80f919262fec36b87151a9202347768ec31a060702614c41f00d209f4976801b1851332603483808713038403642bb8712066c0c78c91190e4b7c13d806905750e26209826f010633241c48deb8b4634dc6444389810609bc2098cc900be347c3748f470dd61dac1d6806926560e2464184771a6e322495181449993017c68f86e91e8e1bac3b583ad00d2167c3eb932b071200546418477028a0acc10592e891af0e947bf422784de089a0d2cdeb0709061e0c3834d068a35246494187883a03fe1cc80738936200a034c069177201cc1d1919280d301cc1d18c991a3e03fc64a80691912034c1db83b31936324c68a90a117d6167c2da8477092e327464f8c83081a09cc9838cc91922069c64240af97f6324a039cc9900e603fc64a8403261101ce64c818725a6321c0398c910356069c0d78c83228232740578c9b08f604cc98e86fc815f235c95640739932347c03988d7177202bc9698c8700d2322402e818704e2069464181ad1d5e32720d2c0691912017464c8d1f015e061c1388f810e3a0ae410580111c4d02be64c8d1f01fe32540348c8901a6021404080af192e32141a681a5034e06a46418c91193a4c1c23b847b0732)))) (q (q (ReplayFast.packedGroup 6 0xae46488195193a00a401180d701c60644059808100b6061c371870101f6460c2fa8274832b00a40118031003a00bc3fa8f032099061e64680af016e327c0a480a9192a008c01480690802102c06b8c972482460a08dc0a9192a4b1c646811b1922038c05b8c9f0082320c0c880810152325405980fb1f1211dc2408c9d0842413208dc0af01c602dc64f80ab191201046418191010202a464a805b0166008c014806902361b8c3fb870108ee120464e8ff5029b392406b411b81523ae2057c0e3016e327c0558c890082320c0548c9505120a0c6488c8b05724b1c05740b7815632240548c95029a02dc0558c890082320c13d8c9105721e9c08d40b78f4e02a464a80ab191202dc0a6cec9191902de0208c830156322408d8c8f0572324405b8cc8823702a464a84130082320c0c880b3010203ec71340b78152325420980411906064404080b301f60acc3d38e26815700bc05580b701c6046c64640b7829202ac0a6802f030e09fc14282791916324464680b7015d061e055852e829b02a464a8041004600a403484010826104464f8c9d050e035c0a2c113088a3922055c02f01560a14968820e81571e9c2cf85b10b6e02ac0548c95193e104c020814915c2320c0c8808100b602cc07d801d004600a401786eb1f121dac23b848108fa327464d8145191a3e8c08c8c99226e0b6c5dc8e8b0d263f742738c9707923bb20a2c59f192216dc64f85b1015602a464a8413015232540208c830102064407d80b31f1211f464d8481193a016c37487510dc61c047088305029a321c18a8157202502be0548c950082320c040819101f602cc7c4847d1936120464e805b0dd21d44371870120ca40740ab8e11062a404c64340ab8152325464f84130082320c0c8808100b602cc07d8031005e01a41598145191a038c107921f0dc61bac06a87010ed617b41f38c97067e33f41c58ff3193902a61de8bb9015e167c0558041190602cc018802300520f1464482b91922061c05481990316064464e8c87190a107408882ed18ea322c64681db0432081c7ad86d1032a01c20c3c041190602ac1e28c89191e0ae464883bd1772061c057859f056602cc03482810b8e1b161c08c8c8b8f010464183bd1772061c057859f016603ec01880e30432171c20f871f1dba04cc23b83990746357437045c78166038c0c380af0b3e0ef45dc821917b2322c0208c8301560ae46488c9f1e720204966428184f60a046468c8b01c608645ec43c58b7a02ba1dec3c7003a01e2169cc99080e32720c3c0af193210242da8c9e815f00c4057839b02bf0efc362413587d24c22057c041190602cc07d8401083a105c64e8c97193206640428d1f1ed2326468f80411906016c200841d193a06640598417192e02143d886d1006211dc23d839d19360ef41e28c9317f62ee2055c0ab083a32740208c830802066464c8d1f01f602cc20b8c97010a389a055cc99015602bc0c38c9c815f347c01880ab0736167c1cc844508ee010464180b301f606642038f892352171c64440ab826a3b7436b82d3177202ac64480af191a3264087c0e317f6423464940af805e043c13c815e81570b4c5dc81351dba1b5c37d8f47074602cc10480af191a02ac08742d3826a1bf43c08ebb07820f146438c991936340c646810f18524b72057c3bf015e32620c9c19300dd082610c8f650327001c10241358746010464182d319221be405480b50332062c0878c9d190e323475d8bb90326322410c81350412326209ac041190603ec23b8134841302cc01880690742167c1048fcd0e45064e14281928df3010464180fb02610b4e0208c8301f6065c098410f8082320c02d80b301f600c4169827904f609dc6448c911916065c041810f0f4e3e0217bc6f911350b4e0208c83016603ec0188023005201a406b92ed01b203dc5dc8c87031604c47138edd0102000c36b8c8500da04440ca41938052008c03480d70082320c01781990316064464e8c87190a426c2e3821082bf4cb464f85c50421051613c802f263d04e620e841f262d043e7b5871d0272409c44d410d883a105c64e84ed192d02e67c480b78566084a020c0b70082327c141810d05120bda020c0b700823234086827b04ee0bda020c0411912323c087802f05961c1c1094041816e030400e804104323b245dc87df1929010607180b9016e03540868c85010202cc018815f193a10540208bb91d9232540a2859f078e0e6a0a2cebb190e017407186e90e8a2f6464582810ff63242020c0b900ba0434642808101663e047be86e91e8e01a40c98c950b46010476c801505660e2c23b8144832702e40868c85010202cc05b80d5021e00c40c981958746200a0c9c6e11fb2167c01e907482bf4cb402e80e3017202dc0868c850102043c05980310dd21d147a3815f1922064c5dc8ebb0ff6321a0c9c0b900ba0434642808101663e0405b80d5006201a40c98c950b464b2c76c83af056640c464d419389460e841cc859f07461b820afc0d50502322c0ed804105a6325205cc0b701aa03040868c85021e02cc0188023005202a40ca8189032632746438c911d863aec63a8285193e2ee46468c8904320b4c64a8c0f075e326c249815e816f0434642810f00623d3c05c8c95016e065464e82d389463b5c1d040b78052008c0348f4f01ae1c1464382c305a6) (ReplayFast.packedGroup 6 0x64a136c3c726123264469856483d33aec64392ef04da07a464f426d99323aec6438069185209d464a92e3192d07a675990911926326475d8c87078e32546f592e3193a3bb464b41a599323aec6438069034a323407a92ef04da09d40f48c9f193a106437b426d9d76321c64b92e304da32520f4c1a5191a3aec64392ef00d209d464f81e9034a32348488c9301ea3aec6438deb0dcd09d620d827d25d909be020826e84db069464681e981ea4bc20d2c1a5192a0f1c373810300f2030c24f8021100506960d28c930093012482541a5867a0e942028c8f1d76321c0208069028605047a08477056632441c287670e9e42620c9c18b08fa06920c3c405074a407a08cc3cf1d76321c9718c97080a04643738079030e323406080c3003e00843b4826904221e942cf92c2830f10143738f3d00f20304649801f074a0cf4108859f070d02ae64a8c8904ca017c68f840101860104034877f193e106c2108c97193a021419f83dd01561ba43d88f811e8e1b447be838525ee11e41598c9b032639bc5dc40ab808201a40c78199190e320c75d80ab1772341c3b4876b1e8e1b6c0c38192826f07a4372410f85ee1074646826d074211dc25192b71906043c36886f3026d084e68f828504fe0a1c6488c8b193e065c0418f7e826f084c10882b3050a04dc0cb8c9084db0d141a692b1192508066478201191a09d464c420184da020c97f80e10566019402c8041260207842008343070201b41828c9300aa08021c0c40100ca010401b803d19260806100908d192e102c64a43438da21d2c84c430587460ea41da840d192a326c64e85bd22650bde4758c990503323c13ac2b305960b141668c83068632420cac21901c61b540384187856605020a6cd15026b04d4649411b9906065c39040b999360ebc7af88dd19220b2c641847d032e4a8205bc48d028502ce14385b722d102be1a28d5881570104034905c8153063c6624041815232549638c990156010464340ab81661e9c0548c951d761d7c5dc80ab0ed61b6c03840ab815232543af80b7193e02bc64e80ab084200c468383e1192d02ce05b8c9f017232240578c9d004600a40208c871d7633cc5dc82191919010605b8c9f02361e9c0558041190602cc07d9062816f1e9c05580a9192a0104641801d029a323464c80b7190e1f747788bb8816f02dc0578c9d004605346468c990156010464180b919121e9c05980a9192a168c9838c9100523104193875f0832237c6678c970ed21e941278e330c4505360548c95017205167648c88816f02ac05c8c89015232540208c8301661e9c05b8c9f0b464c1c648827b191a49bc64c40b7815602e46448041190602cc07d828905063244645819705723fe2055c7a7015232540208c8308fa326c23b80b9191202bc64e8023005202ac0c58197190e324475d8559016e2ee464f814519324b246468c41064e46120a2c0d5198502ae05c8c89015232540c38c91015609ec1448c8d1d92327a055c477029a010464180b91912051464782b3030e32440548c9508fa326c02d80b300d23e0436a827501561b1410c8194815702e464480ab190a02cc5ec92da84eb07fc1c18071032905160208c8308ee02cc07d8144830f010464184770172322405980fb057205160a28c9f0236389a0a2c145017232240548c950082320c02d80b30b4605347c08f7d0e3a3b241058c8d002a0e1c64c83ad1fae2ee20a6c0af193a008c0148069010a325c20c814c828b02bc64e806901aa14fa05cc0b9028a0a1464880ab190a0444381930c817302bc64e814504fe322c04180b304f23234071804119060a14648819701aa03ec01780691fe602e20a2c0ab190a0444017820f042216c489b40b78842330a057c02f015e322405b8285263e02dc0208c83033202a464a84810156321405980fb0f4e3e2404192da816f1e9c64880a9192a03ec0208c83016e066424080b31f12046c98a40b7815e322415980410152145c0558c85022200bc109820f08aa4c32057c041190602dc15c80af192102de0548c95016e327c2d180411906066424080b301f61e9c8d48f88815f02bc64680a9192a02dc64f85a3028a01a41598381191d05160548c950082320c07d827704f6322c64882b905ee40ca05bc0b7023700c408d40b78f4e02da057c041190606640548c95090202cc07d80e3015e2ee475d8c871ed2020c64580ab190a02a464a8041190603ec1768c91057240cc3a69098815f038c0208c83033202a464a8481016600c410c80af0b46327c05b811b8106021464586bf192d02de0208c83016606640548c95090203ec7b440afa14e47c41c540ab815232540208c8300b602cc04081910156322405b8c8d0236038c2cf80af193a120420886eb0ed64cac1c583a3002a0cf476d8c930432234c5dc40af805202dc64680af004601a4071818701ae01040a48144832b3bbc5dc40b7816e327c0558c890082320c0c880810152325405980fb0f4e32642028c8f1b9e389c64e82b305724bec6484187816e327c0208c83032202040548c9500b602cc200841b08421bac64b8c9d19321dac0ca411b816e327c0208c83032202040548c9500b602cc64680e3030e1bac3b5811b0836108464b8c9d1932065619f848107ba0e1208dc14905ea0104641806902922b8405b8c9f191a02bc08d80ab1912)) (q (ReplayFast.packedGroup 6 0x3d6c3688119092e40f464d411980d202ac64a8067021a0e440068c83032206646428c9d0112126c247930501ad043664c80ab029a325205cc00d015632540cb819b0231003664c80b90156325403380b3016e3224132800f17720864071804100d2064c645810d192600f41d981471fb21b44042800d1eb6325c10284170566451413a410d8326322c0458c99017202ac64a8067016602dc6448265001e2ee410c80e300b201a41a2810d1f02021464b8417228a035c64882830272167c1ca8d5d07463b2a09cc0ab192a021464b84171a2904360c98c8b011632640558c9500ce02cc034815f021a0e6c8a280d7073232441418394821b1c740078bb900b202cc07180b9016e322413280ab192a105c64b80850dc61c0410c841d193a331439f8299062a03540c98c8b00d204e4648831305660bb41028c85002204340a74139815604e464a4193993202e40558c95016602dc6448265001e2ee410c80e300b2020c0ed8bd91a523e042cf8fc50daa051c649834502be44348c48c97232a327a0afc00f177202cc05b8c89074606520a3c03d07663ada05ccc991a92327405980b719120994071800f1772086405c811b192202ac64a80670812100c64f8c97011a3b0a09bc5b5186102e60558c95008201a40a184a305a502ae64c837f016602dc6448265001e2ee410c80e300d24b2405583ad080a327c05c8c8b01160a0c06b80631906051c4088136817302dc644800f177202cc10c8265080a038c1d686bd0b3e4b2464f837f0156076c05c8c911c2606542f087310455051e02080690322062c6428c870c6618bc1dd86a4826f016479b40b9816e32240ed8083080a003c5dc83ad0166099410c80e300b2010403480b91f0240dc38e8477028e081205cc405001e2ee41d680b3016e32241328219008201a40cb8c83017208143918f5b0da23d94004814308ee421205cc19703a502de05980e3001e2ee402c804100ca04dc0638261050e09fc1428c9f191632440418c990812057c64a83ad03c2089405b859f0b76188c35385e3193a325c89d8bab11ae324a05bc00f177202cc071813704c20a1c64f827f19160a146488c9902be325414680b70812020c03488dd0402321c64780b90d26177c30a86c90c7a15740ea415f816e326409b80d5211a16f4649910d256102de09b81e1018e0194020815f192a02dc0c985bb227502de649800f1772323c09b8287193e09fc645828519220e8c64c840901aa01641bf833d07a202dc46e82010596321c64182131efa0e1423b848125a902de0078bb900b20104034859f0b621f5c05b8f7d0426320a0c9c0650082323c0f088dd059a44ea09bcc990166003c5dc8069026e32542028d270b3e16dc64f8269191e08947af8bbd0596188c6488c830bc21a9c0cb8c9d0d8e325c20c8bb6826f16f409b85bd00d2107c8b440b3801e2ee464680b3032632242de82f68327326464680b300ce01a411381930812100c64f8c9704fa023406b4193991a3d74646819303ba322c1358c991a3e003c5dc80590476020c7c0871d11360acc11380b300ce010403481e9192e023406b827b04eb324415c92f883d332340c981dd191609ac64c8d1f001e2ee402c81e90477089c0ee8c8b03b6323c64680b300ce064c03480b505de09ec19180d70c6a0aa40468c9f0472325c2f18734844f0774645826b001e2ee46478c991a3e3234059819300b2100420e8417083e327464b8c9f03d22ccc0cc8c8283d3178c0418f2c83bb003c5dc8c8f1932347c64680b300ce01640348feb23421bc420e8417083e0ca41918c93193a325c64f8c8719220ecc04282731f8502ce64c81e9192e02cc64586f10ac902ce13a80b283a70acc11d8c828167087c0f48c97192a003c5dc8c99075a074c03482271912077413c916901663f9c2ff85d3118e327a113c21f0326003c5dc8fdd0ec63de40ed8635193e0bbc113827b1f91051e15982b9028d09d610f8c8f06460bba0f4c1d300d202347f38c89192a064c64781e905463c1c19180250032018c64881f719060ae42e582e3113d07a631a8c9f1932003c5dc91a119160aec64e84051a3e064c92687431925074e64a8193001e2ee420091cb04ea0c1431a8c9f193207a46448d370ba6172c0e98c970832327415d91a11915074e0078bb9075a347c0348fdd1efa1dec21783e90a82324c1b984650a26326c0e992ab190d07a611c8401001e2ee41278c8b0576076c0f44305854609d60c98635193e326446f827504da322213ac00f177209cc64783290646321c648818d0d8e325c20c8ffc84db34dc79885cb240507a639a8c9d0bc63fea0d2c3ad1d6d064e64c81a52342347c0d28635193e064c64485a3192a167c0af910d192e103c0428273001e2ee464581db0bc60fa464983451a2a0e746f680d511be327421382390bf6089c2948fc5193645f498c41a5832632242cf8635053e327c2d18c9502be01a40d2841d193a4b7c98941a580ce035c016839a8327167c69b41459e52084208cd2f51905016e1348f80801f016c64f800f192a0f1c360802100f1003e0f48c8d248a326468f8ebb190e0694641800f1dde326a007c40503160eac23e8193001e4a8202dc1e9191a491464c8d1f1d76321c0d28c830316016c204826d192a046464d92ab08fa2e2a08ccc95193204640a241938756) (q (ReplayFast.packedGroup 6 0x34ac27841e989f6146c35487a90a99079e30b915683bb00bc00e81f683b7011c03c41d9a20216220e9c35507c9066e3018dd6832b18947aa41938c52417a0c6c3650b15061e171913d06660b640288d3882bf134c254414da4da25da09ccb710a3e2e1a098c131133225ec25a8986826b06a429b413182622d644b941318986353a097c0d10421046e15183328233317c1d98c68821f06740e7410d85fa1834049850d22fd03de21c8b7a81c7054c17a825102f902e6180905a816f144c93340b388661142055c2f91b7502a630982310bf901ae32d8aa480d30a24638405b82124252020c0e700b50056022907c80231a840c2400f834e22ea006c0e920ed001e003800d1912099413992e4801b001c0078bb925e632441338c8d19320a047984007802a003406c800f1772001c034801101520b0c20384090082327464f8c890236323c93d8c90802301ac646800f177208640088c888153003c03580f900190046008800680d7001c9968f5c80d3001c9638c95016a0054641800d01b2030c0078bb9056632642048403193e325c1a685b51ab20e84649847725fa2fea020d2c7192a003c5dc84070812327464f85c5021d00460f0800d018208448c385b7226a3252003c011000e4bcc644400780d2003406c80ab191a010418a86d900d2003406c800f177201ac0598003000d01060558c8d00d2004400a8c83001a003c5dc80a9000e06440cc818b190a327464382c301661b447ad8041192a4b2464f8c4d05663cec96d4041801a0054641818b190e0b0c0cc8c9d0322321403480c3017a02ec020909b026a01541a2803503b23b3410384a10b3e40ba059c00d002a320c0c58c870586066464e80d9001e2ee45fd807119261d7c1db8c9517d6326a003c0ab191a01a400a8c83001a0364061800f177201643d88f811ec22f54368871d000e11dc038820707460e0c2cf839f192902ae034801101520054641800d01ee321c0c58c9901b2030c0078bb900b21ec47b086d1000a00f4038903d1ed2324c1d68c9b08ee428464a406980220054641800d01b2030c0078bb900b2086464680f71932321c0c580a90f623e043688f7d17f601a46498009000a389c7b481ff08ee1f5c64a8345208902a60418081259d01a600680d9018602f405d800f177201045fd806d19260edc1d6859b00aa326c64a8fdf1a2a152c8504011802a320c00680d90186003c5dc80591922065c0348c8d193202ac64482b9002101a6034800f177202cc10c80a903c23222059c00d01b2003c5dc8015190632440cb80ab238a3222055c06903c20034060820e81530034060800f177208641078c8880d332440348c89015202ac64980410106322c0f38085192e003405e90c6815702a40058003056600546418197001a03640078bb919320ecc6a3806c815300546418197001a0364060800f177201647c08f7d193202a464991871a4e32542cf81868153003405e80bb0082323c16680b680d30acc00a8c831922065c00680d90186003c5dc8059238a08646468c99002301a43d88f811c4e1b4438e800500222fec036820b19260eb42cf8d15192901a60068c99002a320c06c800f1772020c0058c8b02621bc476e8c930dae2fea00ac0b3191202a405c80ab001a005407b8c8701b2003c5dc8059191e0b1c648818d04e21ec40418069191502e664c826f080a101c97a8c9480d3003c5dc800d002a03dc6438c9901b21bc46498bfb0c6a1b6c64f8781265a01a43888c9a815302a405c8c888153003400a80f7190e09bc0718c95094632740c78c99080e125c64d8549001e2ee41db88130156036402c80a902320e4450f8aaf117a043208cca3915962124086c1fb0f6102a6006801501ee321c64c826f01c6325424b8c9b0a92128c4098c9d015603640078bb900b212bc64b80a903fa080c50940e381561d8400a8c9904de11dc0078bb9075a333c7ae40b99e620052055c26f001a003c5dc80150156322417b86750da2326406c80bd017601045fd8c93016f078489d40ab8f261de4368800d002a03dc6438c9904de11dc06c800f1772323c0348c9b076e15241c48bfb099200dc64984490de2166c6458fdf04d63254202876504520bba034c00d002a03dc6438c9904de003c5dc84970926325464e83ad0ff900561378015192a125c64d800f177201a41db8c9880d309bc00a8c950946327424b8c9b001e2ee464680b31912003406c81950ef632642038543085d0056137847700d21b443b080ab191a02cc6448265001e2ee400682191eb6010464c80f9080a0e1400a820505661b7a055c00f264a2ee2034c04100d205040078bb9191a02cc644821904de11dc00680d9017a02ec02082b30cf202ac64e849d0926326c1d7806f007a3b3489d8c92815709940078bb90432003420880ab031e321c161875f034a082400490850e4502ae00680d9001e2ee402c8c99075a02aa059c04100d214840a040aba06e000c0d2400d8156325400680b3083a112c64e40b3815632540078bb9016602dc6448219001a04346418197192201a40339145191602e407186d11eb63cec0978918821b02e413740e3817232640558c95001e2ee405980b719120864071814700e2324c1d18345073102e664c80ab192a019c0078bb9016602dc644821901c601a405c8c91228a322c086859f0e32) (ReplayFast.packedGroup 6 0x443c01f409f80ae1aec21b910b00ae174c6d182a3019e033405e80190a22027c3b4862c886f176400c802503ed0e9e330875e86b7197c286875e863f43d40fb42738752370a0ebc6b721e9015e41585dd00ae20ac033806510aa0bac7cd87e11d22075c793851704e620cc33c8bed17c6134c74b883b106a1ab442341d780ae21540eb88411f361f8474887e31e861ed417f88eb108e0bbc479881f0462213415fc6031c8109ce42a8f9b0fc23a4479385271069075e2ec882a8377049c45f41b58c1212d2031c60924e9015e415806700ae20bc0da84d90a1e018c3c687f680c721d442a882b00ae20bc1ac836d108243cc423882b10ea215402b882f036a06ec41984d900ca018c44a91cd104506ee28784d90e3a225c94a83591d8a211a0dac057105e20ac413806700c620ec0da84cf087a0d6c5f68e4522ca049c28b8823080220620dac057105e436c43a8855107620cc16187eb0f5e12f43318827103206e40dd8c1c80af21d442a882b104e019403181b500ae0bfc16b83011045015e2248023003241e441d82bf106612e45ee87ed0eba1f8474881d7101e0194031805702ae0c7c7938e93149214b42958e511fa609cc550431f8a2e1b3a15fc4d3086d075e7cb84b917ba1f8c3f687850eba3c8c88d41b5836a018c03282d705fe399c1d39165184e20ca0ddc06703ae36bc0318d510902209c033806500c601840eb88651aa236bc6d08c0b05f62f5c7de41b5836a2a942618541104e032c05e806700ca018c030880f03aa208c6a88daf1b42302c3328683057239e43f6841103321d745ea831e836b2a942618827037606d441186830fc61f843c28e910e8e3e5c411850310560e8c41380cd0196019c03084530c960c4c62b86ab0a460c0415f8c4304e61d947144aa58986140c5ee84330fc61e147cb8452954339a46aa4a7f831e06fa524c06700c601845f78481188d225641380cd01960acc1808313112923067dd8d68912b018c5248d6308fa38aa21bc43717d921d66878827019a032c2ee8313112a1744180801700ca230489288749493019c0328063149122562ee8894949f008c00c8b39025529269168d6a943f3e5c43d4a138a1e2f824bbc50f0abd25be26f82de91d70194031926b05d5235e2879296918f141c6ad48bf8a2611d245ec0c301410f5688483d4917702246d3489f8d6e18f244dc07f010a32da448c0811ee9204672283b88ff7196432d8b648fef13643fac50f08e91f7e745847287730ee492f426f994609bc65283f31af91f7618082fb1f711eb62028409080639c23d5c4210a7d1ea6204842e8f4f159c0d1855e8f1f1acc26a855e8f1b1e3c875477f8152106c721476f9d1e19523b5c505241901be03786e30076001a3b4c231201d1d8e8f985628ebf195c7d0475181023dca3a7c47b0a6d1c7e38f8ebe8e9b143428489e08e9714248b747459dbe14da3a1c08304c63e023a0ce8312d9076617c860b0522076239fc50906ca449c0c647358c12183455047338ad6456a356c6670a361ab2398c3451bd91c8e01a858122cd1c8609e81128e3f37b4722471d887a44622a8c50722bd09d665e87ab0cb60d7c21484c104ea15440b091528e333a446544711837247a2383c9930c06265a290c521132d1c1630786e1263617da225c60908950fe633383f8845300f4114470381d24aaa37ec4ff1c111bee307911683d716140f546f98a0e42d237bc40520c11ba61288f1e8dcb036c91d46e380723612103c169040d1b8630792508db310f492b46c78d723c22362c67922f11af60308dcc8c6f106452446339e4e2b52318c60922a9178e3048b308b8f183c399438b871629fa2e2c6031fb516ee27e8dd48b6f0d141a784728acb2c9428f8b2c8abb17dc2fe841f17f1152e0288f208a6f0644927452f835204240b881548a530a0c2fa90bc874f194416e41198232317c1d783ab074e317208cc1190a520ed41d88c668a5339541db8c588233046472b4285a38638e210ac28504291486837895a896b14141b284c321f10aee26382bb0f561eb43da87e5202a456a17bc4d105ed121630b908a88cb144c5d444579f6e057487e44018372100222ac6bb0a22159a228c5111e15112e28491e6884f0e4433a843d094d103e32b8d88881b15ac828440b8cb215ac3048ecf22b5100662b91a522b9046608c8e7282371ae408d43f98ade38321eec18f248d0f3e17e80930a1a3a7412643c58ce20ef652786548777183493f43958bb2009a1c5c38b097e25ba1c5c95f097225821c4c48507f225ca1c3c05325190e06256810711910df616d82dd050a05121aad21f05de0bd414281a706250d0e34886a4867f1a3c35243058ad6063217bc43d21ce11b4029837700620d2c1a284a7095a06b48b3814085a71ad417484d6859b15a432188910bf10b0e25e8bdc8577141491442998d72443a143c4050fb90a060c581be84ff18dc318427d8c0622fa13cc5b723d909d632d837c84e331741f68c5a84df328c6b8426ba10e0e62130c01f005e04aa11dc0c120cd08ae25783d084530ed4113c5451f1a0e220d2c1a5080a46c20c1c051009a060a112c36508ad042e0859028842714c42b042119ffe384c177420ba2721e32104c6b11e55081e084819d02a9012e025809e840b421c1ce42038d6e443a100c60d0c122a320fdc4fb0a36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bae53b82f915d535764ee8a5f91f60bf449449dd85f20bec47b49d394a60bf44e949c19382297c17e89dc93830be417d89c09ab312fc4c24d518c2e34726a7c50524493526029837a96db07c45b64d479a1e320244aca750562048444a4d45855e484269cc501126134ae280875e9a5312cc2b381309a3f143427f89f89a1f0dbc1b48b7b0a464a4a681c46d08ea10fc5bd4cfd9d7649f2679c69b1cd527f64fe82fd15290e46287839099e340e44c94c598a2631625accb5912e9326e1b6812724a607d464d4af98c3a2be2213c4cf084d32662868c9899df143427f89aa94bb142452e49af8a1a26ba675c9470602255a667c4cf21dd0a5e1328296834f069c7b34cc986de014423a431385de4a7c1894b85a0d22e12662c67d05d508b617882ef02a208b406b4c978c2e317a5bcc2a5049e4a7a5a8c50909fe2d4209cc1390a362de2228c6b709b211441ec4c59824e48fa52ec50d13d5276e62c8c9713b126fe52e89bf05f2276a52ec2fb05fa29721c8c6750722133c21e8381247d330e02b82b0835f06bc0d584a8939714344e54cb79282142c47c4ca98562077495e4ca586160bba4e5c5051395328e28689d8993f06e47d84a038a1a280a4ffc50d13fd2a8e306860515453276077825e993707bc291436b8a26049c1b5846f088214b2536c60d0c0a29b264cc4ff13e9325e17e8a5a992b0c04649c4c71b713246068830b14f5323e2628974991b041c9734c8b88e2005c28784e8991321342b04c8781e2012a642cb210255320e026805103092c562228b1498eb148c2364c719f56159a634c64f05c12c5633c8b14936718344d94c678c1a26fa62fd17504bd31762968575022d316e28f8c1c8e3f15d438f4b7196e2260262cc2f905f626f2626c907012624d25d1cfb517452e7e7828b9e9887360c4c9480f86d2203a620c6091e2d30ae11891ba985313ec07b4c0f806600840fb4b85a4422e125fdcc6505ad2fe6171920305b12f665ec82dc97df02fc92e4bed9dee00fc7474045808a11ca5f5c523226d2f8e17d928697c30774223430f861e0c4406b4bd9858e3f1c0a14b7b82522dea240c48105e12f5e02b818497ab194c2e084b08e3b1b6426683770e392ee647f928712f11c4617d8710976f182c8784bab860e3eb48cc4b9785c6436a5c5c13d10210f3e30683ce96f7048401a4b71897225d25acc50b09fa27d2599c2f1166336641704b2d8c363a4a593c10705b92c963558f1916352bbe17d8cbc95c3110c3694ad58a362992566c10902552b2e17f82cc955f279c17e8a6a954b20641774aa18c36367a54dc2f9081d293e0f890e302a6114a524c51713a3143c4e849e3899a1c724e8c4cd0abd25be17e8dba91d7182420745658aca146c2938b26919b1aec7ca44558392115221bc437212d22ee7d282e0917319647ea4803a10e200a420c841096902f624280bc916f13e488740bd8a2602f244bc7df1ded225621e86d29107148c23748778a1a14144f1487588e6110421f886583e221560f68034909b030c06981cc84b70614027825a908f37046a28dc687df0fbc42383ed07d233aa423ce2f07e633ba00cc019119a0fa41f98bc887df33c471f83ef1c612106259881b824e22fc40d883b80aa4582011c02305c11f7e0ee8154814703c40514017802e1f7a41ac0171175204600b88108773005c1dc4723802e1c8a2a5c0170a95157600b855c8217005c085457b802e15ea369c0170da5082e00b820a8327005c0c94833802e4c3a417c017227520ae00b90c680d3005c0344827802e2b3214dc0170535208e00b8882903f005c8694117802e045a40cc01715dd203e00b8b968d8f005c36346dd802e1b723cbc01722b11d9600b8fea8d07005c3cb42a5802e0a92325c0172145175600b8ec28b17005c783452d802e3aa2295c0171d59035e00b80d6806b005c01a4523802e3a2a281cf430f8112d628882b7040607aa240cd9905b5114e0658e4288974a644e882fd14a110de76585c8836b14241b281b50c861914816858a8857112c86743eb8dc2177a18fc6650ebd059e049816685bf08d417742c396460d945a0427181961952067c1b912c9032e00b8e6c80cb0d9456c4061864e4b6202bc017024638b2012c1070285008e71e8142803309c45e2401780ae018417480610032008c00b8c01116d005e00b806105be20ec45c802380c2343c00c8061019e008c26f896f00ae018435a84d71d29008e02b80610d6a135c2ea806510ee379200cc01908ee018401184db0049008e23b806100460096740883a8047015c03086b50d2a19440128019803220ec030851f05bd006602b80230032032c0e4907884b30ea46f840cf819e12cc03082df0a2e2fb474a40cf80ae018417484b300ae018435a802300321a5432880cb03920ac409580258a1e44642cd80248197015c03086b505620964351850f149d027e28784e680cf1aec7b140619056027c41d842b09f2032c42a84bd0cc60b0c3f187eb0f361ebc0308513103220d428c832d1d1243f4780815d07d62a6a030c8550196027c41d82c30fc61e1425e8477085613e40338061105e139418f919a8197215404f883b019e032c41988350a762fb42678257105d10ae2ec802580ae1ae400c8025221607da18fc35907a1096602b8019004a1a9419c8259063d03362158f58817b) (ReplayFast.packedGroup 6 0x2ee41748bc70c563bdc648913d18161dbe2ef867b0b261dba605c5cb0fbd2f9e70e8e228c571ae419b81f30bbe0c2435c83370616368c3158dfb0d063a3c07c8bd984a20bd25e3cb5906460a7c7b782ee978b25ac47e892b12da113617e844c97730abc5accc6f099632a259fcb3f1841286e0288ecd0caa152c2ba81f68d97286c50c86cb14412cfe6f983b31bf914962cd8524935f38544d7425984b22f9a4bcc979133a178c4c745258a4a0de2592c031004204aa58cc42d18aa23f41af88fe84d716e4135461f818203440e7424f849e187a52fc67705b20c3433b8bd893e716d408c43d587aa473a12cc25907660eb46f7425984b237da4eccbc517960e945e349afa2d6286a4d3cc37074a30e20e0c0e1038125d61d983a91aed24f620e90ec850b0a1449e8d01189112ee4cc84bb130d0d061a08c490756311a1a0c3af0681256e5bd82b092830f6c51a493da36a0e94622427d8cb209f2477c2b100a23ad2425c5c105b91efe1b18b191c091e3628784df087a48fc3389243077e0e023c4c7bf0d011c6e28284ff0a1a27ca270c50f08ea446435b91e50f1a1e9c38d44bf897e2602219c4c7179e3bfc7464225886608921aec4e11bc903361ae80cc8c8f0d7c59f44b9897210aa226c607242901961b0806486b703dc7a5431f81ca01b2117c22f047b0bd494f9114834b1fdc0b3c1ed1a1d058e0b3894902ce058c259866512b61a043f087ed1d221d740d289790986265c18f890b22ba315c0d8823c863f059c0b181a512f2130c332895b0d021fb43ae87e11d22212c427815706021aac62b8415063e2c6c6a080e704d2063c7e9431f82ce058c0d289790986265c4ad82f9056e24e20d2c1a50cca059c4ad86810fc23a4433e83d90c8e256c48586650d021fb43ae852122b90696332816712b61a043f08e91130a46ac4c7417985f606920b3c16302ce0c7c5d08947128213140bc431f82ce24f43028d8311f20bec1ad41798bb224fa0b3c1630cae19940b388ef02f21e244ee86810fc60c7c22686070ebe2ee4285c50b09fa240a226c6650d021fb43ae87e11d2227744ec91d6863f199434087e313ba195c18f86070ebe2d64612844d17710c7e47b8935125a180c65e417982ce00fc0bc816302ce1e2433286810fc61ed44ba89a705f2181c18f844d09fa318c4c549a790e624d24bac8ef0cca1a043f187b5239e25d23c4c8ef02c6358c0b389290c0e3e6c3f187e11e863a4472089590b9e1e22480c67d0bb20e2a477c16711de269c33286810fc61f944ee8657135e181c48049af8cca1a043f189dd0cae4a1c47b49a791de059c332892911f6297c3038d2b12a523be4778163128b12cc1b548ef82ce360c6ae866511de181c34087e50fc6195c480d2871b2a240a477c8f7126a180c69c831e90f7253c261895482cf07cc33287890d021f8c32b8be302ce19946bf89068f1323bc4ab4277920a12f448041a5860235020b3c2b70cca19f40b183d903e635fc621416382c625240b1867d05d6199433f87ed0eba256c491816712720a4482d82ff15f229ec17782f104ee30b4653416782c619f417586650cfe1f8c3c281a51aa219f4175816302ce199433f87e30f0a436c0d2c9790562045443d898e82cf0bac29081d10349058e0b3893d12221a143f187ed0e6e1d744a2892705f2181c1488fb1242a1e2447c8163049925160b3893d0f1223e417d894503e6251a4a2c8f90c2e180c90a8d71196e34744a2478982ce19f48f58395128d1b9e2b89212867b1b9c8b991632165059e332867f0fda1d743f08e9102ce0cf43c489af134e0bec4ecc6b70c2a2c924d3c6b703e6199433f87ed0eba27644d382f90c0e0c7c27c90f4935f1e244d786650cfe1f8c32b8be2935f0cf43c4816703e6199433f87ed0eba26bc4ecc0b911ed26be332867f0fda1d7494d9113134d1e2633e82eb02ce0cf40f984cb02ce0cf40f98789118f185468e43f983fe0fe2265c1ef0562132c91547898cca23ec52f89290c0e231a265c1f515990cf60b3867d004e17640b3c67d05d61e24265833d13b6199433f87ed0eba1f8c38582b11dee014408a860502921bb417782ff02ce0c7c49a905b135d059e4ed89d914b6328c0b3433d8cca19f43c4867f0fc61e141758617067a347415881151b0a25d219ec789099619f417581d119f206966da861704720ac40f88eef18162be46d08d7d09ca13ac095847707920f0c0848dad1b5e36cc3cc803d067a069410c8da89afb119c23486a51b5a18ec6d9803d1b520ecc14bc219052d2be6799921f05dd132e33e878905d635f457c90db0cca19fc3f18785056244bc08a860116a2132c53b887b15192be63c48d7d1b062be26c2c87b13152be60f8867d05d629d40f68cc30562047408a86650cfe1f8c3c28d8508861b4c6c4887b15f22e326c4caf916c13616158811512ea2d4488d89809b0719f41ec4d7d8f12255a6b8c5072429191e35b864713a1231e4638954936b0bec17c89b49ad7181c93f471f8ae21c7a527ca75149d2f563278bd4836b130c0da47a981d61ea2136c2a304d90a1e070828686d740041b5489b8102226a3fdc6570ff50bde33882f6844b182411246c794ea1b1a0d2c3ad034900360c7800c89df13fc27742f385e642926b4c5210c0633e648390c912ad191667c864523e9358e4a784c51299)) (q (ReplayFast.packedGroup 6 0x29d440b922f208220ba40bc225087a0ba435c85df055e11cc3518dfb0c7907a60f482e9044a0ef43088515219916e61608ae100690ef62ef86750dc215e435c86fb077912668869189184507a6112843d0b7215cc32a865d03e607d405282e30b4a0abc17484770b361ae487a86fb21de13e425992b9092212640f44309a37234fc1d48d4283d3237418481b1064a187c5568b3b22f620d430d8149033a055429480d901f607a44b2896312da146c83541e9929209640f488170432387c41dc3b3075a386240bc10513b2170c0cc807f102e269c1328f89057224f462748179c3e314c1338fe08d072f7c5f241e9923a07a448d43098d720cdc184830b01f21a0a315ca0b0c1a28822dcc2250b4a0ba42ef45a58af2484a230c925098e2472112c1db0449117e6c08d7517ed09862db85a506e50896112845f08c2175c112826108be11841b982e921b5118613084e9004e0adc3db445f844a0984230845e8b6f144c1b9446185d2175c158812706e5117e112826108be009c23085a5824e20ec237446184c2009c1b9822488bf08941308513004e0dca112c261044a117c23085a505d2174486d91311786138a2d2c26109ce13a480081270b6e072443a8abd190622f41cc446188be1ae4112826108c20ba486d84e30b4a019a230c6b904c2139c27480272002049c92981c910ea19443298c830d4a400c534445f8d72089488782612216115401f422584c2144c28884e3044a098421bc5d7004d089621b82b1086e098428984f90d461ae408a811d024605dc19c8c6f0c6a303c37681f7088e24dc76682250b720e72112c119044910de130851305d2177c21b81190b5e16e42da8655210e368c5f0443785d20b8c13085131531083e315861f041d09862308a7505d20984157843703de166c0fa8816886f118435c82e904c210dc22f910b0f6e10da22fc5df08be2bec3db443788c20ba42ef82af0d72098421b84e90a1e0a548878b0f08e510de23082af14ea0b8c130918d08e2110421b8865161f3bdc6488e8e886f194c32883df243e10da57dcdfb1b452a266a884e89443282c51089a90a1a297e17e840e927b31441d28c52902f148c645446183b611823f7d199060e1bc66cc82d686830d0440b44378c1e189421b44618de2098435c910f08c211ac158446184c21bc435c910f15120ac4094812108c21fbc49e8a751436297c2e5867a94bf177c37683de927b183c68e84e9056204a425d8a5f0b9624f4552cecb1862308a52fd00314bd1fbe35c87ef221d2a2613086f10d72183c68e910f0ba2175c3f78c0f073a2bec158869502322a94763856515112bee887846705611fbe1518c6f0fde03bc3b44279a43e09e48294a899256476447e4a698c5e4aba3a0ca89182d1bc63a086f104c2231c4bacc91112d252653489751291297e52f85de954b3e0c79a494997ea2fca3a0c74109d212ec4a4859b0d7243d437884f918762f1249ec535023224f24a4c7410bbe1bc460782610d720ac41f28129200607dc37689490672081c77b494983ca00ac15386390c6a43342308ecd0b722c5c55247418ba21ae437882610e821a542eb8c0f05620e740948377014a3b1c1f281190aca33d23a0c6f104c21a243a085d703ee04a415847419d9a117415844bb89761d02378c2611aa21bc43b7c2a30c2e31bc08d81a115f6073a378c1f103da09841518df50a46185c2dfcdfb0d9112ee74184ba848309046ad426d84da307c1da8df084db0edc1d88c1884c3076c13686f104c20b8c1748329155a189459d819d0edd098615886f10d7209b4307811504c20144095802900622c3c19982ff03421b243128d530b7e064c0e584e312923f4408c4b0f85462f1a378c6b904da302c17484e70de20cdc17f8b0f0c36189c312839f0bbe166c08c8fed12d92c3e13686f1155b183c36446f184da302c174838b09ce0b8c35c910f09f20a8c31a8323184a1bc41788149161e308c1e98ecb0232258c4b6895f086a13d455690b0961f0bc427385df03ba1b846398ecb0ac204645874c2587be414c2ef4c0b98de0ac45e3c26100a207dc09585d70b96164c0848b21233219ea5dcc60f0c4a1b2240bce3b102e312a544cddf075a378a4d7c9a91432282c32d83ce92930e244d7410598c20414635493d8aca391a49bc5f90bf6023406546b585d21ad419c46cb853e0c8c11b82ee8c573e8c8a183368b6724dc0ff892686f3014c1bc426d83b618ac4a485b315121b2c171826d0d4618546078373127a046454cc38b12da259c4af8aad085524f61cc893d1dc509b636585b3151209b431586c91772177c0f78a9922f52ee613686c90b66172c6fd81dd181e111a112c22512d51b2e2d986cb0c2a32a2365c9490b662a2435c826d0666433436484f90d960ac25acc59b02311b2e1c5811500a20984095852503ee16fc08c85cb1e5e38543654a8985d22d622d9c62b03e607c454485df1b4616cc2d68c8505620c946fd82f1033a3a3a544c61703e207cc4a4826d0d720ba42e883331e5e433415884f9022a04ac018839d06f204645dc8a89044b259c4b0822512bd2ee670a8914929318ac27384e305d2156c8628bb89183259c4af85e312c509b631582a306520c9c31c826d11de0b5c5dc8b590716230486684f9089b252c4a488f9089a249a5dcc4e716b3175c654462b96b2) (ReplayFast.packedGroup 6 0x18e42fc803e812f035c35d8017044a025c89e91fb014a0ce40c3867903e6084c95f88ef088a398c12d837c84272db44f1418781ae1aec00b80a50666089404b867923f644f40c382dd03c2084c70b8571242632120c3c2250cf247ec477843d13c6459c766859503ed029611280970cf2035c35d801704fe0c9c0e280a5030e278c0f98b6c84ff025c06b86bb002e089419a830d04fe029633c91fb227a4afc64288ef00520b7469b857117aa32a4298829a812f035c35d8017044a300405283330672072c0e2832b053e084c30b8096853f43d430a855b0aaa18f441984a88427035c00b82250f6e278c65440a581ae1aec00b822505460a9c53a8213038a162c195853113a232a487a855b095212bc052421381ae1aec20c90f509f207d47988225002e0a8c53a829f051a300423b88ef056216fc0958d73006212442c58213099612cc24c8285135e133428a8ddf1bc6355460b82871b41145640b860d03fe2d0c5579214899b271455888bd0d09124600b80d70d760c2c19a44198546035c112801719520a7e35d827f899a143c2b3425b990a23bc42540d781ae005c11285d70d723cac12d82a31951096e00b82b1002e035c2e882250ce21ad430f86b906660684771864b0bae3cac35c8333195201443b786171b46097c64282ed2539035e00b822504b60a8c06b913d23f619e413f84eb11de32a438f8c8484ff19e421e91671d9a40fa052cca9014a132a06bc25b01ae14542be40d784b608941518a750d72005c21e80d701a60ac402881211ea6225450d864f04fe0e4c4ad91151df109fe14f8419084612a4233827e8833034c2109115185e1e6214fc419092212a206bc25b002e0a7c1538a7501ae1ae42d98335033a0bc22d9c25b054e29d440c457d8c724332248c467092109b61368b3e84b7005c35c822504b613ac158805108ce2254248d0f50bbd096e35c801706660ce40d081cf01763b8c30f822504b644f48fd867909223ad409e82d1087a49842a583511ad9124633c82dd03c2461c408432ba0360ac212dc6b9002e0ccc19c81a1039e02ec771861f0c9608941588f5304b614ac2cd832b07dd0d5e194826d043231241d88c4486571ffc76a84a884b7005c12d432986520cac1da83b71c350cae61e83b1186d0ca65f38c3e84b71ae419983390342025c30b860f112d025e1588051044a1b242ef85ad0cea22546424017802e0ba401380970652005c1ab85b706e60cac093825a86af025c00b8a75044a0d5c22ac6cb17850d5e04b82e305d2089400b820f09d60a8c0ee829f177a29d415383230bbe18d433a86df0ca60d5c2e44097802e025c1748026812f005c04b8373044a098426681e98d7202f204bc01703d20ba4112820f09d6233435d81c90a22158c24484910a62080c15b801714ea0ba411288191a5e03e40a980970da6177a107c43d238107a600b82e908aa177c5dc86b903d2083c19b4357872e08b2107c2f1007e05b488541e985d2177c5dc801708aa07a42da8da3007d07a617486b90bbe2ee4112801708aa00fc8858da3041e16ca00bc01705d2089453a835703de07d40f48599065613e42c9859b03e60b8c7988323051a15f425992b9091a20d4315892713ce27146af89e8924f22f4342896c917b1f8c3f487370e52086c40b886585fa024c836483584b211344a482b9124e252c47c860d14bd205e53581ff148515f600b822514ea0ca42be85610d9714cc298858a8afb0abc11283570b3643bc00b85990a2a0caa1abc01705c60abc17482250c72433415181dd0c6a177c33a8f3106521edc1ab83bd0b9215f42bc86ca86af43bc36f865306ae42b236fc6750caa16bc4644539928229021dec5af25710d5e28a849b0ac1083e45584451e8212a2052c5730c22157200bc20f0b32166c2c981ef03ea005c05281cb044a0c940e286bb14ea07a485585390ab61b240c9919706ae1b0420f80311ffe47ca1abc4a906ae0bca107c2e90bbe29d41128865044a005c05282e90bbe0ef417181dd0dbe2be4107444d889a24f41d483b31c9d11367268c4f075a392a1dec6750d7616d42d7863d25721954351849b21d9083e11282e90bbe19d40e58e630ca629a485585390ab612a2052c22514ea0ef40fa81ef03e602940f482e3002e1aec19b8f3305fe0abc7cf82e90b36166485584f9102e3bd48cb80f90d92186c2ea8e130ac2107c25982f50292083c536896b12c625a44af83db0ade3bf2107c259041e113400c48178b261aec37d80f910311d8e1da8bd2877b089453a82e90bbe0ef40f681f10c2e20d436443bd844a005c17483bd0d760cdc53a81dd23663bd407c881901a614c43b145bf83de07a62b885b8802f07a453a8225002e187c771881703ea07bc2c985990b7216fa40bca7505d208942ef881710cb07b40f88da3106b16b42dc4817a17a45ea2dfc62d0d9116ce35185be802f205c00b86b90a2a43d2226c44d0b6607fc484420f917a249200bc81703e607d42cc859b0b2607bc0f482af14ea0ba41718225002e43bc35084f909664ae419b820f24260bfc5e286c904b2186c7498865106916ce10c85b310ca195c1e748bda35a3fb2432c9a303fe113241aca411c6a28fc4a08f44902f0abc17482e3062a1ae419b881709d62fc441a8515221520d61b98f3303ba46cc86c8b18902f089417485df0cea))) (q (q (ReplayFast.packedGroup 6 0x19cc01245759aae385c1774105820a31e21d6c6530aea19e44f08034820b04141d683b31cb128ae64e8c5e941f344c46f853e93a728ac51a89d3148122862b784ee8bcf18743038d308a07140c2f342758c1a09d23a5c74b1da209fc2b5872c9033078440c476f86164a6c32c8a3b1142283c3b78bb7145510ae33c842a866b4594246849f07a10b5e16b8c650669274632c8c40914328ec28389b08a7b0c1c197c53d0cee2eaa097c60f0a1e136446b832f13a1009606882b103da0092068c1dd11423cbc69382db01a2050a012c0251c2e2c9c450402585b60b6409780248d070d9448b4491a37a19e4248430986121a0a4efd17707c9272e092836f24a5018e32c850900c526d609e8722934f0ddc2384721888a1c824bcc08b010e097a413c443006920666a98d370c79203e20f83d0899b0344069862c88570c1c16c43bb901e209a0a6c0170cfa019435c814d0a2207242288777221e197c694867f0fc61ed48e78978829b01940f483bb002e18248e885d302990eee03281e9002e0eec30785d30cbe19fc3f187e10f6a1e6c74886090b12448c2b48649103213342158b528777182400b865f233a3e6c3f187b522460eea4bcc58512f1208e1c783d085bf0b7c41148b38c1609fa3b5c2310625133660489df229d0a7e6d1861b18563fb20bbc1b31d4501962c28177099a01940bb860923a23e6c3f187ed0f6a1d742c68361053e190c4df85d308950a7e282850d241e1dac14f905b137506ce30990bf04622b2a0bbc1770366005c304865f23a202542b683bb8ba626820bbc975053213e400b860900ca195c32f8f9b081e474404a87e30c921ed42c6835906ca05dc2e9884b25060abc66781391c162e1c4fb83bb151d05de00b85d302ed1d361b189a6854f07144e54065854e0194266c1630367197c04a85690b8d019615381630c1e3474153860923a201942e98a5d137e23aa032c60923a2058c2f08f9b0fc61ed42c6836506c2019426688b3136a22d43a681b31555138626c84e0940f0a341e745c78462438c054929f24650a9e5408665002e18248e880950d0215a42b687e30f6a16341b285c712ea07b46fa81f1054e174c5b345c7a3a2005c35d860f0406174c2e38d1d09f2190c0bb82a3140e1da211ec2b1250608f254cd1230e331c643d94a81802e174c32f8a810c1202548e8856d15a52a0632f860f1a3a18248e8868115761f8c53ec3651acd286e4ed840e93a7149c50d44b98cc612e236fc9e30dbe459a3eec50f040506de28686428367195c3ee83011d5606cc0db89d31d4a09a420a8f2c94db183454a45ab8ad616aa535c031162929a627e8fe294c319647a442758a1209d252ac0e91d5d28861518c9690370dac40d406184f60182448c1911121286e21c84ee815302a43bf83e09417265c25e8984940f368c30d86271fda0bfc86b81c50c95190e321875e93d746ec5e849e7877e12a24f2c6092575204e724881293c304f41be49df8c363c324dbca55136e2a048068c1c8a7b44a48cc8d570a79124618391290aae124229ecfa505ad108629e84210c79274e32b865f0d99274635d86c90ace1e9c4e5c1cb0325271628683fc917722ec17849c38cfa0e524d7cd57234d269e262854e8e0b174c00b422b84561c141e8495b89660f421d3c3a7242925067c7883a8a3b0a4428e493d8b5e39121d3c3a702991ffe3ff893a925f3e2c7eb825e925b3e3c952492787b62642477d10d231217ea466ce8f1f4a12aa3b7c76f1249154617d8550917b2e441ed8ba6912b3a14393879c90ab48ac2db8e8e90970bd494f87de90773b348474835830649da419d001024e21d41b7836910a9205e40b8ac8903310ac5ad481788562ada336c505223d114622880168467181411945ab8cda07fc2d588f2853b185c14e863c902b176400b406386ca018a408c1ed12b51ffe49984bd125d1dbe48e84bd12311db670f883b134d0cc6118823c85870cc4161415982b23464003471f8e5e159a378c5f90bf615fc1f046df8ad2432a248c6f105e104a60908129006a3e3c24846d3a3a22972365c50923fd190e321827e8d6b10d45a546759266141c47b464d8c121a7230fc60d1b290ce657882f914f90c2e185833914c117fe91585b722290ce618583388b7f2b8c55887dd13d109ce619864d076609ca2dbc0d1046e4a7a0c6c3651fd206320afc38d02bd16ce5758f4b04ae2a5417c8b068b1730b488881ab05e115f68e889be8a5f1db4297911086f311a41bc4515a21a40942fb429b85362432285cdc11b960ecc609429f853e483a266c9e106ca27921bccb2506f1132e2599083097512460948c7488ab035484e44378886476a20ccb6b0c3a2da21d0c3a107560edc63643a198f60ebc73b433985f6270a195c60906550cc61b0835f16c90cae3068a76864f26d44e9430d925a24cc88e892e86170bf417c89de854f148c6a3429f8602272a14dc99903722572067c0cf129909fe32c90d484b70e841e84225883e105c2ff42138a1620520c3cbfb066105de4f582fd14f1035e0868a06814b0c2c178409789560f0c258401783b6005a033d0870959005e04b8225014a005c73f845500cd029604b8017014a1ae48858c6f02ee0ac2052c097086e029400b86b9012e0ce4158803f02ee443a052ca75181e025c00b82b100ae079409186ed0c6a) (ReplayFast.packedGroup 6 0x1004211c59b06e5100608c81370d82374c3388031088612ac0cf90890281044e3298112874f1c4c7b5853708ee14d219cc03f066b44a411a8a75067215d4171833525050ce62bc867724f229d418382e317f219542958480865f0c1c171832e866b15cc17181170fdd0cae78e90c108ea436a161c2e508e90ae64d78b32856b1444101428d8c0a467a137c9b3081d096e11890e884af005c175422d81de45d2115cb430c3a2d120e1c107037b3e3c2a541af9dd212a20c1ca950372296a0bec2f9240102f605e80ff0cee035e05e858501ae00fc2e9884081af049c80081ed155607c42918359056a12cc32a856901ad043653a820a81ff05340b140d79d421a1205ec3df04620062023c14d1b0500de2ec85dd0ff6006401b821f120e043449a40378032087c2c286ed00aa01442e9804709c2333c2ee871b017a47ec01b80d70c16190c3b7860b0cb23a7c148895c81af1c6c32c858513ca1ffc36187f90fca1ebc4db8bdd127502f638d858500ca1cd449d80650cb2243417e809322fd011e00c85850ba61bb402380550cb2087c05e85dd00ca1cd43a5893b01ae0bf44e789fb13da26c42d585e306fe256a05ec0190b0a174c2ee86ed23f600dc05e86090da6190a05ec58500e71cd43a540378d3215f4185401981fe00fc30781c300e617742e986ed009a01449418019030605f417886a109f2144c0d882ff064a1fec05e861b035e3fb439a893b05721e8c3d98b05161a2c4c74886ac8033070c03980ff007e4a0c2ee85d31aae1bb40268051008e015401b8021003a055c0a482ed02a208b435084f90a2605b4115913d066e1b1c0a0828d0c6a06f400c825b0cbe1a143f1879b04de3ecc12b81ff17322e342dd8b6084af2b0c40b8257157109be5178a3704ae289a12dcb65172228f45d28b9d15a222542dd4019837a0c540a6873500320ae20dec4b3104604c200cc3a304b612bc1e1801904de06f442342b9a2461cb42c6425b8f661ef47488f110e56096c1e982c3146a0ae410d42c3a3de32fc5af42b9972a2b1c0ff8a3484b7108c4928517043618cc13782b9129508ae0a492830bba174c6ab822b05d619e40d782e1066a15a412d87350b1209fc3d991f706723c4421a84f1168e0be495a85e284b7197c4f28ea28457177427282eb1b3231a4115422d8c1e17742e98051008e015401090cd190608b412d92530ca22cc4175425b8bba174c272918504b508b691f82eb0cf206c417582e1066a15a40d7822d256a182c2c487bd0f721d743f48f9b124a3ec44ae422d847e08b439a827f23ee178c19c422d8c1235920d7c99f047e06bc2d983a6835f0cac1008257035d03fe0e180730ba6355c2ee86ed009a014402380550042078c10f85110fee2af48498203030603fc85e85831ee2052406a82eb045a19e419a82e0845b144410186b720222ccc2af865d096612d45a88b5d05862bac11684011e9508b63ce879f215e08b2200cb6f215213c45d188bd215e1f2440385271c822df2161cb510ff61d7c3ed822d917a2e9c7bb8ba48387176403940bda10218f2039c0bd004e1bb402680bd00e600fc01386ed00a2177c60785790dc2005c1f088df0df646140084073817a009c28881e301161bb4010804d17ae1444376805101fe022c0e381c300e60a0c0c990bc81ff0bb441a40738dda0144023805500420b0c28b85590fea01cc594860f045a42f408c80d501fd08b605e860f03d62c745a08b2f14d21a12039c6ed00aa014416185590fea070c0e3804d157a011c01086b70a2202f41c585310eca18f43078183029201cc08c87fb045a1002161c6b70a22443c376804d00a22af402a8511017a155c60d81830292230425981eb05864cbc36c8651166628ea161c4b305862d445ae92150d0a2bac7a587e3086a1e143cd854f09ea0f6c32342c3858622f45c88d3516c928ee82483ee91831adc2f2c5110abd100659a8b2305862d045a284350bc908b65ae8f9b15662ad46b187e305f21ed43e791cf16a106be3048a6c817b175c3768051004200749408401035e030405f80c3217a4a0c2e880bd0736050446041af80a2005c010808b23424a04358803f0562183c2e880bd0c7a1a4c3139189032606bc11644018dda01449408017008e015401086b10a22443c85e82b101aa1744349839b0abe046420048c19dd21a4c254468d87a613ca1fac65b23a9093632c860d0f6a1cdc3e791bf07ea09322b2c49d094a3b3212ec04d04ba07da070c03d00da49cc0708da488eb005c17585d10179100628b8a3e840b14bc2b08207059d02f653a801705d628ec35882af0802081424285130f6e11d426d80bc840b100451d801705d60814346856509c5081600b82eb14760dcc0ed8205002e0bac2008a3b0d1615941c488c08acb2ce415b860f03ba303c223883a8803005c1758693002e0bac51d8ab1055e2ab400b82eb03b61fd410280170aca259447e893f08022532556ca3b002e0bac55680550d164162556c1db002e0bac1028017147623f44a682fb15592ac691790410d1620ba557d13119120e7a556c96712be018c4b44aab8a2621d2540d17707c12976177827b062528fe48a892b127e3f944a6420582321a2c1024a3b802e175c175404580ee3ac402243ad856201440f783ad022d274e51f8a410ade274a4f0c9e914de0f3e14883ce804b)) (q (ReplayFast.packedGroup 6 0x3be2348ddd1bc600241f98cc7024e012a076c0091ea103861d78ff70dc903667d58da08183005c24140bb86920d2c8b240b58d8a0cca057c08d0a95016698e8716809f0f2c8b1404188fa0a1a01ec48f009e377a004cde300b202d40048409080a100c6f48ddf1bc2126c25085f08013036466380411bca030460b80ef1b42378c2a49073016a11dc01e8ddd01b2331c0778da10182305c02c8de3017600ec69180091bd202bc6ef82871aaa129424e81c2815f00f40574009800a002400180b508ee01046f280d9198e03bc6d08de30a9203c46ec805902fe09a43d4844f0ef635547be84a3070a377a05ace4900b100f60208de50182305c06c8cc701de36846f1854901e2376402c817f007a038436b86db0e2a1e043d483e91bd237841a68375016a070418a83191bb616743a485b520f5036606c8058818303b466380591bc603040768cc7026b0fcc6f140418082016466380d99bc60fcc060cddd00bf0fb49268de08083030402c817f01b203b460b803d1bba0104036803b1a460f2423484228083378c02c80c11bbe00f46ee840502fe036436886db0f020104217404f88ee124c1438d54808315043b0804f079205fc1418de117de11dc683403d81da305c6ef817f01b200f403686d10db61b543c08de30ec21bdc23b80ef1b4203c46ec840500be05fc06c83e9085e37842a081351b1602040c480410e8637a414b8dd081830164061848f078609ac89840598182016207ac3c3092a122c40140c1817e03040618de31bce151c6d0864b198e098c07a8de084c7378c2a38da1017e0304061864b048f0fb466340599bc60164663833301eb378c06183f32302377202cc0591bbe379c07a8de11bc6379c1f48ddd1bc202140778da101e2376402f8de302fe091c6e8826314a9091e12880191e9903d66f1840702fe036421780ef1b4203b460b8de302fe03643bd8f7d001a03c46ec80ed182e378c061826904c637a46e885f507ce0cec3eb859f042101666f38059048e37841a680f5198e03c46ec826904c637a435f8dd081eb379c02c82471bc20c2c60b80f51bb209a41318de91ba217d4775430b9bc6101c0bf80d920e20c2a0adc15b1b150c2e0bf86e4848f378c203817f06161dec36a838b1bb203c407a8247198d0e2e6f182691bd20fa4057430b82fe378c1f68cc701e21f446ec40599bc6379c203830b198e03b40778375182e36846f1817f01b2003602c877b0ef21b54006800300d90dd60bf8de301b210ba057c0af1bb90cce1f68de082ff378c0bf8de5076e0eac60b8ddf01da331c185cde305a70fb4153c4af1bc105fe15380c305a6377468a83bd214105860b08f5702fd0b4e6f183b31dde305a153c3a31bc61d046ef83a511a6377214bc5f524c637ec8c14283868e4062123c6e5182d090e4b981b911fd090617f82ef043e091a116c513024e21d210ec8ab0c6e17ea102c15317b22bf20e5c6bb0a22443a0c3c51909f61fe488287a103622b7a0afc335060e44a40af8679227a0b8c6ab824f030d057e894830705c6355c16c41478ed642fc1448a4e80e700641ef406f887a26d4959406985a6005a01cc6b70abe01a401c8f25002e14442b08205059e0ac47d2819d08ea3a3c33884aa8073006c01c896d00d318d435b855f0d46158428880690bba176401c8977133e08ec42685d30bba18b42ec806f046228aa037c30b00e501a635b8561038a01a453a81cb032617642ee82e30ba615f44bb806f07a2107c108406f925a4024952867b0282057a034c57d0d6e157c28889770ac218d42ec82b100a201bc0e583330256380c0349009101d01be15882070ba6176417a9283109a084200dc6b712ee15841d1801b1a4a0e8c1b9840100dd006e1d186b70abe25dc2b08d2503e607d425a801b0a4a164c08c8137022e0e8c08c86c10062005c175851120f100e601c85610d6e157c28886a312ee186c31a8147002e17642e9821d00ca29d45b882a71fda0bfc1168037109508b65158fff05e2107c7d284a8843b1adc17183070665051e35b855f0d4618d42888561028e087451582ef253e0bd48ee884b1d1e0ac42c98ae8843b1adc2af851103c60a0c04580390cfa25dc2b0821d046e07c442682110ba616b42dc838a843b022c31285f3046200dc2ef81170715051e33e82eb040a0ac201cc6350d6e157c288867d12ee158401c83a31a4a006c03785930b36046409b86c1022e095c59282b080df0e8c1b989f30bbd00e635b855f0a22401c2b0822d09f225dc30d8541043a17641f8865f0b4215f40378d111bfa388c63b8039052e090c120406f880e0dd4673842f0ef61b54371806f028e33fc028900902550fc6803857d07ee0fc22becebb0ac10fde35b855f0a22401c2b0822d0a820dd467383f70ac21adc2af8511045a15041ba8ce70af90dd661f8bcd18fa16cc610421d8d6e157c28890070ac208b44bb8541002e349434287e30fd21e14394837507e2160c61f821d179a31f42d9c0dd04ca017403f8407085e1de43a887b1180e06647d28bf68b07158435b855f0a2234941f8822d0a82339c2c183f7843233a41fb8e248b07158435b855f0a2208b46738d2507e215042becdff19960fde203842f0ef61b5437243f19bfa388c10c8c7686eb28644d48a1d142a38842a783f107ee344200dc01b005a0dd43608118896b) (q (ReplayFast.packedGroup 6 0xa0423e80130e1d00360298d20800b037c6f140019bc600f46f2802b1bba014c0028de7000215246d081a3001a041c80d8c650cf215947c780159da614ea006cd551bc600f46f2802b1bba00540228ddf08fa0f340208c16800300146f3802b1bba378c00a800d00b235540008405077e377a02cc1072036319441f8679093a06f2000c0051bce003401e8de5000211dc23e82831bbd000600680451bbe00040c88296808b00ac6ee83bf0029000601e8de51bc600541d1800100261b44022831f182d01167d5800d8056377401e8de51bc600541d180091b4200341e087d51bbe355423e84050316004c3bc870280271d843798385002604ca006cda100563774029800d008a01c466340458012012a006cde31b4200146f3802b1bba00f46f2815700be331c0b78d8b0312411c00683a71aa900360ab8c17000a379c01e8de51bc605bc6c58189208e1c547738ddf1a7611dc1314005807a37946f18015001200340ab80051aaa1f5460b804500b23682022c045000a3554083803d1bca378c2a1802b1bba014c80d8c65107e02ec62e837a80b30e8c02c8544800b00340ab8de3007a379400a83a3033211ec0608c1700ea1bcc03b81331b42001411340c1807a379423d812d1bc6150c28b802b1bba030400a400d9bc600f46f285430a2e00ac6ee8053002a01140068da11d6a355423d807700ea305c060c3c1095225fa03ac3a300e901de379874f052d01d607284070a863f02006cde3007a37942a185170056377400a800d1aaa11ec4f3897e80e30114566815b120900366f1803d1bca150c00a83a300121f5460b87fd031e03a43bd877d001a1b5438a86e500e20704663828f1f063762015c03d1bca378c00480e11bce00ac6d080771aaa1f5460b8075045101de07480771b16040403a8d3c80ef02bc0b780c08057002403b80e11bce00f46f28de30056355423d80150e9e033c76e8ddf0dae49cc1e38c16805700240cf802a81c300240708da10346378c015c02b039d03861ac803d002a00240708d55035a1f541e8841d1dc9038607080ed182d03866f1803d1bca152407492730dae1c54140807582ae02ba01ecde3001201d401e817e819f1d1437b403d819e377401e80af80120fcc0258cc6807b033c6ee92730dae1c546d080e9008a00240ab83f3198e05bc0bd8d8b031206fc2a38de7007a02bc27240cf8792005203acde3002a01d4052c3c91bb901d6004802b03a2073c0ce80a4805705d40604015808a00240158ddd00ea35bc60b80151b42138c23b8de324e61b443b086f30dee377c24b8d550a6e01de6c58169021d005603a802b1bba01dc00a8de280ef01dc00b80b5819e23f203bc077005637746f180b501830fcc66340b5836200240b7817b015f079c883407780ea011427540759bca01145f880750d62374a03acde5008a0e22015c075008a00ac1c48de480eb0114271802b808a00ac1b985d709d500ae23b8de500ea305c0158ddf075e01140048d4b068e37840708d07198e1d9c397909f02de1c546d081571b1606248238de280eb014c00480768057014c0228fcb00ea362c01580af01f6041c6aa80b50ae20b04590866f11860d7205ac191068a44341ce8ded1bc211dc6f3853709da1bd4380814e815f380c02980af1f9500ae0228053068a3f2c05a802b0052172c8c540b5808a014c7e58345103d01d60228074815f0d14296407580a63f2c0448109068a207c029812a808b378c0778de501e602bc4b280751bbe03041a284631bc602d460b80ef1bca03cc0228d55015e00242a485431b42379c20e81a31bda0e64770847701e2362c29b8edd0dae1b946638175039d03c6029808902121b72060c0b5182e378c0778de501e601d46ef80451aaa02bc2248ddd24e61b4437980c10a920a1c6d08477054d030693986d70f2a13241f4847701e102d607980091add02be00483b1076e377460b805300ed011607980ef1bca378c00480af07620edc6ee8c1708c611ac02240af81de37946f180f300ea377c7738de70a86259203ac0f301de37946f1811f08ee10f4185810704d615242a18da11bce01d4060901b094a305c66380e1016a02bc6f0430b823e11dc0778de51bc603cc0048d55008235bc60b40419a76010476e8da1054f14dc14bc2071b1509ae0778de51bc60eac0798964823f03bc6f28de3075603cc131896081e703bc6f28de3023e09ac6ee82971bbe098c1f980f3198d0a5e1f482a681e703bc1358ddd023e0e8c6f28de3089203cc6ef83c7182e49cc36b879509920a1e2a485431b42379c141c41d1d7903ce1358ddd074603bc6f28de308920dfc37b83d10ece1e5426485490a8636846f381a302ea03ca135c11f074603bc6f28de308920da41e683bf182e377c0e18cc70e5e36842a4826312fd070e0e184791bce0fb48ef8de083871b9436b879501c213246f0854323be379a08fc3a301de37946f18449001211dc1358ddf0506049408f84651d620da460b8d3b0f2a13242a48da10e5e331c0708de1011a070a141c0ef04d6377c23b83a31bca378c22480090096331c1f98ddd079a305c69d8795099215242a18da11bce068c0e7426b80120efc23284af00960fba131c47908fa379c6468d5483870f841f291df01a61c8c7a984a882ff3d4460b40f19d96378200ac009074a0ecc6ef8015182d) (ReplayFast.packedGroup 6 0x24ec305818705f207a44ae40bb80f6137406780d11276182c05d40d1819e137403d81f30c12267a067c07b09ba1364500890d099e261c4cc851f0cd212cc06781f3133e1964388895d132210e404980d105fe2a7c0ae86ee81a30bc486b8149036207ea067c07b09ba1364500890d099e261c4cc851f0cd212cc49d82fd0bb2267c32c8711220a3e144ae81b105fe1ae45038336817717644cf40938a3e19a43f98f851e220bfc7c38fb680f7176403d84cf1302024c25986851852262a03dc07b012612cc34287e30f6a133c05d80bd0cbe473c77d89a081771a143f587af0fc61e6c3da91cf130a242c4e88457131d01ee03d860f012612cc34280bb017a1f8c04984cf0966141430489d1019e47444c140cf8fd61ebc6138e0701ee0c5c4a940bb8fc23a443f180bb1aba274205dc65f217e08c417f82cd0129024e25984d9099e25fc5ee87e30f6a024c2ec89930c1201ec4aa8e21120a02f48918994815f15a404a409389b2024c2ec8992812713644cb84cf12fe198c259919c80f70cd40a64075881a44848e4401b81761adc03a85d90bae01ec060801b012617644638593015e033c40a81f302c6347c5599215111a045a067c01703e62702057c0af0182024c2ec86b7002e18540f986570d4a13e434287e30c0a35743e740af80ea02ec05740c18bae0e52049c8c70b96175c2ec80750176006c4d18395019e28244f489ed13f6024c1af828d0f921e1c06040cf8bae172c46385d90036005c4d2895d05f640ac4d1897b0c0a18742b786670cb61b348968800818f18741fc91910d5503062a780af89661582051c6670c3a02ba04fc96307b625aa049ca0907b627ea046c927134901ee2b1809f0ac101d635b80d100ea154c30c407580f6006c2e584cd0c2a1adc31e85d700f602ec2e5801b099a06b40d480c10bb244c403a80a30122145c35b80cf13461e9c4e9808d0a1e34dc5a680d90706371473b8df91b3635ec3d680e903fa07fc448407b8182172c2ec91310bae01d405185170036185435b8e490f56031c06789a3011a036c2878553169a03641c18e771cf6024c1d8807b1cb5036e14a80d081b3268c5a288a11669034600d88150182185435b8a0f0b96031c266863c818f1eac31e40c1902a006c03a80c10a6614c42c9824f018e2972060c5310036172c35b8615042218f203ac1f30036176400b86150d6e28942e580750c79028e051861b0c2a1adc31e85d9002e4a3a051c0c10146172c69b40a3818203642988533054a033c2eb85d9004e03442e589a3003602440518c151bd9028e00085a31c7238dc05183ed19d9036635b85cb0bb244c406880c1019e175c4d1801b0a2e08ac046838321ea143c2a98419096e38ea068c0c1019e20542eb86b70b96176400d80d9226203442a990f481a3034411540d98c2a1adc2e585d905d603642a986a481b329ac62e40d19d662d62067c5d903e6006c00b88df02c6344c2c980c7822e14fa060c6b70c36185431e408d811a2e0a05dc8150c2a1adc0eb855b0aaa00e431e851103e6471a057c56f0c0a140c2d34093874239ea046c56f0cce2dd4302861d0f8d01d606380c90c59006e2ec85d7003607cc30a8b290c561adc04686150c7a186c2eb85d900ea006c4b08b2903e6005c22591b301263e6c3f08e91015e02ec861826e81773e6c3f286570a1a183436140afa4922992049ca6f13d22b8c0498291175e278200dc5d70bb201d400d809f0405006e04686b70c2a18f404686b700ea15cc37d90550036392429f81a90baa0bc2052d2391219023635b85730c6a414c03a85d9002e175c30a86af04621a94154850f09ce204a03bc2911f7901d640a90550ae6045c30a8b290b8e46cc2ec807700ea0bc404682f480eb176403b857320aa045c0fa86150d6e1a942878b291f4a01d425484af0072308a046c59d08aa452c3cb85610b36185435b863d209214a41f74077a0aa15cc08b80170c2a1adc35285d70a5e2d3a03acacd20920ac2038d24b06e501b63788455217d01a646f8d130ec9017e2938afe80b319843c485a880a7421c253404fa3422972022c8dd000101061738673002e174403485db01a100f62ee8016805715ac4594013849a1f8a006c029005e2e2a004c0c50352044c01a4005875e11f403680130da100061588de3000200346ee40019bc60104000800500a6166c1bd4005800a2c92000c005001200041a38de1213e091a000c4491bbe00040228c17005637941d5803d0386331a022cddf005637941d58263079a2582000c4630892377c0158de5075600042a0847709921e4c3b08d071bc2477c5da85608083378c01e82d3198d00f60048005009500ae0158de3001a3774234800d1bba0014004909f1a96331c1a383328057378c052800d815e00160028cc7000200247bd8b28800b00040ab8541026a37740028c17001a36840158d8b0112378c01e83a30e820edc1a28de5103e0e1a01ec0db0dca017c36b8de70e2a29fa015c00d011e00042889034801b001409a8ddd00a6055c00081691b1600346aa901b18ca378c05d83ed2256378404683e5095e49340378bb50a563522006c00d1bc6305c36883ed0dca37841d183b70e820d1c6f2912b1d95003637f914c800b03646f18001026a37740028009009e37940ab8541001a377c1d5840500561f546aa402b8316))))) (q (q (q (ReplayFast.packedGroup 6 0x21e2a580890f3225e203cc513087a44e40f983770e3a069400690ef096601e4043810d002e074433c8029027a043c170900b05fe2de41cb8e530a2e1b3c0d1827312d9021e043917504163ba476b8e52834b16c48b3410f8cf204f439082ed05c1003600681a50b2a459a006c00d159e134433c8a75021d00360d284d1001219e421e86a10a263cac8b38f8f107619e476b85b1127a00347a088ba834b134492186a11e49022e2fc92850bf901be28583b7031900263098679087a07c48b285810ae615fc0458f9f00de069409e8721001211fc7c892650bf5022e21e91650afe160453a8b7a80df10f48b2857f0ae616940f88613011600a4729806f099e06a693288ee811710f40f886130cf209c40458c030c6a24da0d2d25504e1068e367829a833f0e3c89f88270959066e0f190df1df1061e0c3819f245e41040cd4187887a061c464419b83363c4a0c3c445006200740c390ee833f10f487784ad0e6212aa0cec59b0fe1066e00e80211b7a05020acc1590ec610b20c3c6550b22269a0b3c5790b6a12bc2fb40e9833612cc33e819d030e067c0748cf106d607cc13b87ff0c0e297a074c01b033e066c0748605081d03a60c384bf00ee0674287819f0966068c7cd87e30f3603a40938167199211bc93b8f4b0862052474d416782ba40040b340e993b629d4074822f0349068e0c384bf00ee06740d181c50392225c8f287ab1b45068e25f88d700ed067e0ce8a0b0966356403b8187133a0db488c8441087e21442964187833623ac5d08d5900ee263c505819d0336061c33180f70d01061e7cd87e30f6a236c34c84b3030e03a44f881ed05fa2a1a0cecac512022e845b8419b89fe066c32f86810fc61ed48e7898e833706740cd89451315067627f897c8337143427f890283334a0c1274191887a0e020c6c50b18220ed46df418985ca1774268847482ff23dc49481b9126505e6121894e809301248b190ee82bb4004116415b8ce23e3c90c40eb85f2182c39b91470541037667380eb01ba2f2a084c07b077503a62878d0f1a0503463048a7c813f181404f40b592060bec4a9409fa1f61ed48e790fb013e19f405a8935072a43ec04f80b5126a195c2a086750f9e20546ae40b583e63e6c3f28af31315027e05a86570c0e08e42a085e1007e027c3e781091ab9027e2a085e1007e195c27d809e816b195c6b582390a82178405a803f11f102d62f08f9b0fd21f0c07f81630cae35ac11c8541002e04ac1fc803f1212173c483409f920635ac498407781a2259c00d80e912da005c4a68077127e009c47e80b502f101de0958017129a03a44b6809f12d603444b38573003620b401381f3022e02d44ee892b0976197c03b40e981d203460ae80d112da05fc0ad80d112da027c4b5860f0ad6062434c82fb0b1223f43d990bf16723a4417f89630d5a25920c4c56b01a225b4358815b221613e4304827e82b703444b686b1013e25ac49585d105f2182c4b4856b116e09fa068c5850cfa3e6c09580d11256027c4b581950bbd034617c80d0813f056c04f861d02ff17444b4409f802e25340bf89670ada056c04f896503120bec47e832b12be258c21a851b09dd062604f89650312056c358910b09f205fc4b386030cb2066c3f9821f05ea05243548962813f06240ad86b1221613e40bf8017129a185c4b385e1165223f404f82fb21a1062600b817f1256259c2f0894d05f2258c04f84ff21a105fe2eb815a82bb005c4a6415b82b625b40138ba112cd056e47e896d0cae005c4a682fb1f364a1c3f141358ca210f4099c2c30d2904b62ee84db103633ba095c12b124a04b40ad8135123e04cc3078b29123a274487d4133826a247c30489251af2248a095c12b09fe246a095c12b0ba22482095c135123e056c095412d825a17440ae412d825a245c0ad8135123e018c490412d82fe24540968f9b0fc6005c47a81330a1e1adc0ad8135123e19648879287124504ce33e8f9b0fd61ebc48e8461026504b6492817f002e244c09a891f0ba204b4490417f8bba05764928cef0cbe056c09a891f0c121d7a0adc135123e1a640ad817f122e01ec0ae89251f361f8c3da818711ea019417d832f1225061e72e81ba82ff112434c8135123e057449286831f3605d66b387e282130b8c084415d8bba056e09a891f122a005c48982fb11ea056c195891706c60be4487869b0d32359c402858d0f7e1eec48c878b02ba4a04488830112362d5c15b891c82bb04d448f8363022a0abc22c8c01098224720adc01712260bec47a89150d361a6409a891f124a3e6c48d87e301ee1ed43c289190e9a245c28990db087a35120a7c4c521c904d600d85d7026a11842ec8914826b249434287eb0f5e24742ec8027002e04ce94d90ff123504b647a850d11ea0bec095c40b0bba245208fc2e50049044e1d68571022d043e21e8ecd0251003600e800c82130cd42484107972e1142080c513106503ee27e907e819b109406640f389660d5a033c44300cd03c6284818c81df0c045e840ed89962fc202ac0550a49036616c82db03c2036417940e98bae259a072c6b10ed618a414e40e1842a000206fc6051c01036e3468c2281b315d416882d523461202068c2910025033e33987f081770524871407b89ba133c03d898709b2266442c84b3079202ec2898c9b024e267c55586591322) (ReplayFast.packedGroup 6 0xc19e8b39010201fc0418005030232b444d8cb31776071c2f785571dd601a46558cb5195e0ea410c8914800b14440018b390d661c7c26a82c30102020c00282551b19001604080851b25000e35984df1e4a14446388b390e3e000c0b485668007029c00180b1015a020403f8083030232b444d8cb91776406c2f78ca11dd6001465a40ab807a215a047c08f13460b949408673022a01442eb86b10bba047c06c8f251ac23bbc1048f2f09660b7424684970ad20a142ee8b3d0e7e2c7a047c0b7011e02ac17f80c4815702dc055808f1fda186c30a912f0032414a062c01905dd023e7cd87ed0eba1fac3d787e302be02dc4df808f0cae29d4055801b13fe1f3c3068aa318ce2a5c2b981b9022e0c840688291150a031454b40d1945228e4062c4bd18b502de32f80c50d021f8c3da91cf0fc23a440f980b701a202545c040d1818a07c40f68a75015e0ee2062c1f3133502ae0478f9b018a1f9432b80ab153a0be430f40ab811e3e6c06280ef0fc61ed40af8609024202ac36f87d3002502ae36580ab01a229e2090ca8505f213fc6dd40ef9f36023c05b80c509fe03da062c7ed0eba1f8c39b8a8f14622e3414882f920b6182c12040b79f3603bc090808f1f3611dc3f187b5016e03a40624121971a280c07b40ef9f3607c40f684770cfa29d407781270a46144c237820502022a22077c6cb01ee2d4c25c8b8c818b18248e7858d06b20d947108b6702ba281205bcf9b0fc23a4404ec65f012b06cc04a408f82be2562023c5850cfa053403280ff008e031405b8609017e01940628047011e299c1b0809d017a2a5a047c0bf018a011c0778a430576197c04740ef829a199404782bb01de2942047c06515aa1414304851306c2131c21486810fc61fac3b987af07fe2f3c04781b11f5d02de0258121016e48bc820882b0462184c85f90e3034e17ea090c653087e02a2062c0c512e6011c1b2823f01fe02fc30490f3029e299c0ca8b36818b06d4062804701fe02fc5318121032a2c7a062c609098e0d840ba8684808f053409c8047018a02fc09e813b0972294a09dc0ff029a12e409d8ae6827b011c06284b912e504ee05d832c818b0534062813900ca19f41ec8af5036a2b92092c513024a49a2023c04700c904e60328047018a03fc032814d017e197c34087e30fc23a440688973028e291491b8a70818b04842e980c4824318248e840c5821a048405f80c514f229341b2921d151d048662c8064821b019407f814d028d031603280bf152e182404e835906ca11944b940bf817e021e2c280870472004a043c087047216143e980c481d70a242f640c58c16021c8e88239017a006409c89ea810f021c05fc14d047216148fd86ed2251021e04382f910f602fc04386850fc61ed417c88f30ba62c245768cf3160102fe11f860b0cfa02fc54d8b76817f1a143f187b5010e0be48df836115b62b746798ad8810f197c11f860b0ebd01be0758fb0802701bc304808700260bf40db4013810e01bc05f89ad13ae0be414880131f3502fe30485050c860be432f8f9b012a19241b889d4810f01bc032867d0c12021c4dd865f1f3614140da80950ebe1fac19385690f5e459c0bf900d0ffe1532043c6090a1a190c17d892880df276c03789bd152a296c0c1843312ce021c18e82ff1f360bc43f181490e16313437c40878eae1f948db85d3153901be306920b1435012e6a8804b00f20742025c00905d6012c6a88079001201ba025c0bf009601e400a80091766021c90d89e3018a259c43b80650c1216fa062c015197601e40628db2810f012c04340c5818a36bc1d583f31b6a0de46d640c59b6603141f98dac818b0d1490c40bf801201e47cf82eb03a201bc0258cbb018a02fc6d840c5801201e47cf806f03a20bac0258cbb002a0314917810c818b002403c8f9f00de0744175804b19760314086cdad07e636ca062d1811fde034c12d40bf87da36ca043cdb319760fb46d8404b80f20024043804b0b3a09441774089802a005a043c009169d01e60938015002e00242898acf07b101be14d806519f100a6014850b0762063201ac0150c320bda014c06f1819005600a836d099e002421e8c59006a00a4062814100f221640328844806b174c0f6801506d22dec91f86a10d460ac421e8d4718b20db41ac8009006a20ec33882eb054618f430d9183099a28840e7821f066e0bfc0438fed0a7229041ea8a3c810f3fb44d18233010e22f47a28ba6810f171403a8ad6806b08c40f6801506d22dec91f86a3056210f46a3836f006a133c62c80090116021c1758da3011202fc51040898c9e239c616929c810f48fc35183690116133c1df8e451cca04ec8ef8f910bf501e6338878d11cd0056267800913c62ea466786a30d4201e44bc8087002a0bac408838d07a240847ce81ae810f2ea4351807912f2333c35084cf055e204467e838d07a101e61518009199e2ea4350801505d63f5c6678465190e133c1e884af07dd005615784d6801b29d40cd8034801300240f9800d002a19e421e8ecd099e25047d4813d00a729d44174015899e19e421e89e3199e0144766801510760e340298ee920420f4200ac4cf087a3ea42139139027a04fc00a400d83e601e400685de80f307c421e91390cf207cc004837700f211cc0908617010d01e621e9139001219e435180790242)) (q (ReplayFast.packedGroup 6 0x1c304800300160c540b1808500fe3204462873306c221244e2867701ae21c202bc0070102021421888e509fe13d2026c035000e1824001800b010a01fc05f88ed111e06d4282804d11a21a143f1870b0ee642dc1fe887106b20572003c035000e000a026c00300160c540b180e90986002446840358006002c01a8f9b0fc61c2c478801b11da42dc0608870806b000c5ed8003006a212404080850106172c7cd86050fc617a43cd86491d36238a01ac085010617aa005c00b00233e6c001400b90522054005400f810a01fc30490f680171f8c7a1879b0fca005c35c800300fa0204042800f029a002c47190a92412233c09788e8801f44a48cc91fb05c644f437681990dd2094c1038be88017005c0018081010a020c0a688e311e242a490484f70bd6233c47488d507222122003cf9b217242ea002c9c3000702ac4148003000a2082001c81d00060a4417d807f0106091439d8759000e02e4412400790ae19cc00182fb00fe020c17285d70ba22124003860b0ad645b42c4400780fe020c43f8291048a1ce439d87270eb2086c0fc831a8007000c42d80ab10c2001442e885700fe175c2e8886f109215ac0ec4005800a20f400d800b000e238c05588a905f6215c359910b0a1e015c4654007800e215c359800b001e004442182fb00ae442c2878830802302ac040808500fe22bc008860921520d94026879e801f02042808c2b0ddd001e42b86b3001602040428083000e1f343d080350036003c28090a909ee004417d80688023215c35980ab114a0044453400f8156021404188a911c60bec2868d4c800f215c359800f000e00d6040808511ca140485484f709e6234452488d8800f02140418006801f215c04280830f42006c00780078bd6001a007c0ab1162239447882fb0a02196430487f880170014001886d006a1e7c3e5800b10e242ec00d886e8017000c002886d006a1e7c3e587a10016003a01ac8570d66000c4348081010a42a427b886310ce00462878034801f000c42f86130156218440586ab0462186c0364005800602ac0408085000a21844348cbf00221e7c42f87cb0017215c00181f305ca21bc11e90bb10e1001642b800301560204042800b05f622a465f879f0f96001445890bf06620bfc940800f1125001642b80ab010a020c85d85eb000a22ba005c0ab1052141c42b80030102021404190b703721c243868f110eb632fc00581f305ca238c11e8d4d11c9002e005831c80af021403f860906ca0fd4026c7751389010e32c864c800b1734424400390ae02ac001800480230c04007c081010a32fc7cc8b5680170c0444c400580fe020c002867325020b9409180d90622002c17a805b19a5002e33982e52502048c06c8081010a0bb40058d92800b010c158868b0086003c4148005007e004452c801906250046158801100ae05cc026806b05de1674050406b8dd218441a14057810a01fc0418cd905da20941808cf6802301f402b818500222a04351918e80af45dc02682df08aa2a02021c00f02a605444148005007e01f4042807f01060454093812300b6015c138806b19b208d4085804280d7048c0a982710196049c8bb82df1d8211541e240578ce2010e412830100d5003e4148005007e01f417882f522220bfc2ce82350086003c08a811d0246015c065843700d70c344128b731fca2072007c00f009a0282021c03f05ea08d4289812721b604940c48882801719cc03e808100fe4a0408e82e5196245dc29686e8800f174442440058086002c0038005001e01ac1f18a810ed219cc8a4406ba5021152002c007008601ac257807f217e074c1f283e306a6106c8fe8f6d00e2277c3378849042e2dcc002407180fe020c66f8cdd0d4e3352035c08100fe020c048847f046232b2021c00700fe002c04080850106336444d82ed046233dc0219185030a330427c851300e220a441b8831109e0c5c302806a80e30204042807f010634242a388ad11c223b418b80698c0a18fa021c00700fe021444d808319b20bb467b815100fa14ec6869289054a05b46728cc1063222a428d88ac8017001c00580691135002e003800b0086074c1f2835323fa1154178806982e24a22021c41b149d002e03f808307c608c41578cd2800f001c3588485251205ec060800b0c0a182487188f08017002c11f8081010a01fc02188e112e642a41b285768087021403f804311960d941fe87710f8a42ec87188e480870204042807f197e1e7c3ba87cb07fa42ec1b290e311a1002e47488af2502020444e88cf1616238a003c1732511000e2889289000500166668d170b463412001c0ab0bba000c00284d505860ac2002c003167218040ab80810106206c05680a7000e010c005800504aa36446c783b517fd002e288816b2445001e59c80030c02206c05680a70a22055c03f8083030a001c0e38d2500e2002c03480b10ba2046405b884906fe028c44040a78b2e0dca005c0a70016021403f80710bde33ec6859057179101c6053800b00fe020c5df8cdb20ae335a002c0a7001602040428d9d180a346c82b8d968007000c00281270a2201c2002c127167218042888003067a00140b780ad025602dc31c80b0816f20a414888208163021403f808319c233945e08cd1075217bc7758ce2815b01fc04188a3110a245445a82f9052209241fa40058a22) (q (ReplayFast.packedGroup 6 0x9b4030869f0d46185c31c860f0abe0ca45f88063007e002a030c05b05ca177c1cb8023058a005c03681db04da126c23b86c1058e1f9c15980610d4218ec35b80ed0652018c0058a590c96496c0b382ed04be00fa031c00304ca117c01492590fb2361c63b840918fd018600b81db14ea18f413d8061054a3e9c2b0806300e600fa031c017119a3574031406d855e016a035c29b19f2021c0bf406980b6005c53a82e51d960e641ce904f0206030c76b85cb0dc201b425d82af00d201aa036c0170ac21adc2f281cc80d70754014800f00d600fc071844680d708fc2908cf90c8a05e2034c8bf0fea11040aa8bed1df200ea011c7e700d20e641ce80d30b7a16bc01140698fce01a424b848b05c201ac1cd80d5028901a602d82e500d203241cb85df14d614b2034c069073501ae24b92b90b8249aa034ced7093e16f4935406385fe0b9400b90ef02b221ac095800f11ee147447d405b8fce016c03185df073a0e6c064811280c71f9c35885d11e4a0e7424b848b06f9016e76b85af0b7a397c74c91cd0356127c0a140598b3a013a02bc19905dd01164a981b91311010e304836118c6448c5c9403b83e2148a01ac2e90ba20112015c02b082a101c73b402b9cea102473e401185f200aa007c01112f6015c4cf803b1276003c01a8705121a268c17e8062801f00ec49d8057133e00444bd85090256257400782f9008500ee02c861700ae267c304801112f6142442c81ed03e200ec02d89a5217e08c4871819505fe05247d289a31322171c37785e30c9e261c54c84b3033e186c378405b80b2015c4cf8609002225ec43987b31d221f1472080688077016430b8057133e1824008897b1652266402d89a5007601ac439895d05fe1ecc1838e910ba62d24319405ba17e065452782ff00d90166008897b00ae267c1b286090a12005c4ae8ed105f6243401d8c2b00e1015e0f9801b133200444bd893b0182243417e82750bb225b2008c12b00222434286899100b20bfc17782f10292015c00d8999169207cc49d91b3014a183417e805b0dce268c6ab807b0c822eb40b281ff0536057c4a5407b8cce1fcc2f38d311e22269430d80da80b726645a48991130e14d45d8809280af016417f82f102920bbc10f8991133e016c6a88057217e26644c389a51a5a3eda02dc99f0022016c4864059932201f44cf807b0a1e266403f88051f261ab44c389a300ae169402c407f80fa267c03d850f13322d244c88011121a14343cd896f1276015c4c38e871f6e02ec046407d9322004400d899900fa20343ae8815121a257414d82fb063901f67c986ad130e1b9c4d1407b8022243432c860900f6016e02d893a80f700444868d51218a26642a8895c80eb0fe43e087c31e8620247204071818200ec4cf8a4f032a01b630d8a99134500ee15b8999062a03044cf801112f60d9430b8859134a01ac17f803b005e00c4102811d2012054c0718cc307ca3d7c5a4808d0d420bd43cc82cf03423984087842080d72694008897b05de087c4c8808d1e1e405a01dc56d002225ec1b286090076268c8e4861d0e3100ee0f8801112f60d9430488590af607b42c385b90f76261c098878b016500461ca899f0c12004403b836100761e0c768403b8022005c4ae8395133e0be449d884100ae05742748260802321641ca851300f60044664801900b2077460780cb0c1e022a01ac0170b0a00ec4d2803500b214440e486bb12f621cc3dd878b0eee261c69480b28077072c49d833903d2252c4cc80170256214c4bd89911692174c001843506ca19ac30689a311e615ac0ff85ab0f661ef453080f100ea104c7488f110e560aac15686210e4a18cc07d821b00760c0c1eb82931eb101a62e989a280b704ac32c850d05fa0f3c4ae80170ba600ac4d14059933e04ac49d8659134a15b401a8059121a029428683cf12ba005c2708359011a18c202cc93b00b204ac3048659020e257400787830d39016617e82f9121a041c4ae4035927600d417e803f121900d600189990a0a267c4d2856d0c06196442987db0fe61ee43ba87cb1e2200d44bd805912763f3c45c896d06b20d9c03d81bb132202345a4890d014a3a9c06f8cbf07f610ec11082230296033202cc99f134a00d44bd86030cb2266428287f31e22015c4c3851f0dfa264202bc089009500d64cc8505235d00460f881ed0211003e30582f905221d7439e82410635002e19281d0800f0bac000400380061f8c00840059652011a001c011000e00d400787e11d221e6c39b870b00160204042807f0106000c00282f9048a0a4443c8cbf10f90016005888b216e2172001c003000a00643e982ef05fe3c9c5c280bf201a222a003c00f0fba001a01ac00f00ae0ac400390bf000607cc3cd800b062a19f401a804b00b2000c003807d03e207b429186550af2212433080ae80b307cc0408085220613dc4714035859200d202bc007024e0cc2026c61b00b100d60058315198a000a007c00f009a015c04280810f3642a439b80351111015e04280810f36013485481f311c5013639b88cf006a07cc4434035801601fc04182f90495003e3b9800f000618243f08e910fca001c00586571196365417c809d110d001e01a800700221f8c3b9804d001e2342026c035000e1824042807f0ee601341ac83fd09fe2392026c79b00ae1dcc3da804d006a) (ReplayFast.packedGroup 6 0x4314118876902e60bd2011c2e302be0c1c33b80d88023003423a4007800e17740084007800e003a008c007001e008c4c58011005225c4095821300ee005c4a9827d131e00344a1830100be039449840298082005c006807700461ac4026818908ea04d4024806303a2240c02280290d164812031c00d08ea278c0318f9e809b1744358801700ee3cac0ed804d09b62abc1a0404d802e074429a8903008a2dcc6db40419072185c020804d08ce0cfa026c1ed00820abc02686a10d0e04a2026c0770046004434a86a50cde13e44c5840b1319010601181f103da148c020847105621a2c6b0404183120ac2011c1f3000e175c54989fb146a17640068017158e2c1405c87550e6e2a4c1488864800f197c0038f9b0fc23a440118095000e01947cd87e30f6a003402086972246012e2e9808e8083001c7cd87e3002236ec4984023800e01947cd87ed0eba1f8c3da832f0046473c54889f9146601bc5814023800e01947cd87e11d221f8c7a1832f0022008c04782bf13f22c0c30b804113a22e22020cd1d16aa18245774023800e008c03240078082003400b8355000e00745614007802e003403b80110036172c0038a17135628b464a8a10800f07cc7cd87ed0eba001c4e48aa7148e327c560400783e60044025800705220c044dc8c931515001e33e80071601012e7cd87ed0eba3ecc58d8abe808317644c54035836601346d140118082004448182fd05f600d45c88aff151a0a7c01a8041145e1a645c7890305f62bfc1978ac300ea1c145c64035806a0044007403592060bec0208065006a08f429e804b160500d603282e3016900b632f817680231744008803d13ee0bec5804011807a01b4020869b0d3200d44ea89f5002226e401689c900ea03944fc4035807a01b434c82fb006a00b4553807501ca2c0a036ca1705f626aa020c04103e626e417c881513a901060f982fd05f6205452b40358cfa174403682fd05f62a4c5068a57008200d40ff8a4680db2a3c17e89f680973e6c3f187b5239e012c4fa82fb065e2bfa025c6991f361f8474887e31e8617840f981ef1c822154938808e80770b8c08d82ff22a23fb2018c03b0c9e19dc025806d0062004a036cf9b0fc23a443f18f430f6a023c891806b9c822672018d0bf046202a4188803121d1012e025806b0b8e279201dc04b001a00ec035823d0ba60ae417f8b7317a101ae38d8f9b0fd61ebc07487071ad215343048b848077003453a871b00963e6c3f187b5081e01ac4ef806d239e16244e0856903da00ec32a406d83a214d47cd87e11d222e1467c899d1b9247842e98ba280d700347cd87e30f6a08f42e982b9011e0bfc8918b8517a1012e33e804b087a017633c903b240a0144667800c803b0acc0b1867d05d608f2001c7530f4a0074001805d057901a600d8b291095018e0ad82c280c30ec403b405f8cb2182c0be405b8132026c85f830f21c61dfc0a980ca80ab005c0068162800f07fc0034053898a4b02019c4b109c500b62ee800c8057003407f860f001a2ca403240258bb20032011c5d30019007e2cf830103fe03847154003800645f200ec0030dd5003603b800b80460abc001800b003a076c011802d004a00ac184801f05ca0acc35b8d1d0d4a139c2a9855b020a09cc0c7800d200e18d42d6862504b21db48cb848d04ca49642e192a9129100360058025005a00ac01186b70d4a154c1728d1d09ce394c00f91e31652006c31e803303e20032019c01711be344c1f087df07d63bda015c01f0046076c01680250a82007400582b30d3e1a8c00d862f0c720834184876d04ba037401982cb1ebe252422680fd0056156413983191fe100ae0018267032e03f40828e27082200aa019c00b003a00940ed801f00361a8c34f802305ca18bc106825d0c721db406e861703ba080c0168033002e0acc2e482590ca64cbc273847700aa12c402982c714f5015618485410ab23efc139894903161f640b089d880a7158c258823b058e0064145401f80460094172801e8067194433c932f09cd00b60ed801d00160462012c01d001600940ed8118804b008c172801d001613a4275800922ce005c27484eb041e07440ed82730b2601aa011c01d001600860ed8284803f006c2ef401d803a172c00e86771ac100762cd85df05ca1ac40678f2b0049002e0058021003a160400f8235044900760108a75068a1f9c029801d246a008c28a8beb2085008e91a801d068a15e42b981a880430d143f380210046014c2db922b0222054c32a85950fbd008e010834503ca008c1ce916700a9008e2e59040803f007c1a2839b073248c421e858e80430d140f992168017002c019802d006200841a6834f06a2008c84383b9041619cc1cf80d50186034c177805b046e07cc2ef405b8c1e1572011c00b06a20d3c1a68021006200b40198023210e0ee4105867318620ac42ef81f31846009c2ff40238592421a005c00b0046030c1cd83bd0731008e00584b300b6008c00b8a7505fe0b941bf8311061e105c20e8061073a139c2748ed70b961b842878d5108623bdc5fe8e8f03622104031899f0cc61a040ef805f22e21a6c1ad406396fe2bdc54182f922e101861cb92b90b26177a005c0230622016c01182c70fce01a40058d330955002e0348445087a126c23b805b0d82008c16382c514ea0b9415981db18ba)))) (q (q (ReplayFast.packedGroup 6 0x64421e8015068a003c81140158026490c35082af1e55004e00a85d10025005626890ef0bae19c421e80152409004e26890ef0bae19c40048186801f034c7a98b108013009421e800900b9002e24d8489003d00161da80768007003c33e800b072a004c002800b0006006c00e860f00320bbc189845505121bc200ec0030c1e002c53a829903ba303c00c8ca501160bd4329864f02da05cc35e80f903261b2200dc0130016000c00d829900320bbc17a832302e20ac200dc013001600640028a5c8027001400580030052051a002c00b00060ad4001860f0036002c00180271f361f8c3cd801300323e6c3f6875d0fc61e6c0138003066a006c005812b05ea0bbc0a4815305fe00147f6861b0bf217ec49b865307a6272c8548a7720b6253a009ca750462016c871800521c21da40a48153054a189c3bf84530bf6194c4e583d31a9e42a4279851b12e5002e00580130076002c00981f103e6000c3078f9b0fd21f0c00d802d004e00846a88a75011e42fc11885c7047a032c33082c9058e194c2b49009125e00745b880030036002c7cd87e90f86183c010801314ea00b404782310cc207cc11e90bf05920b1c2e386530ad235440f880cb201224bc00e90e302920bfc01380050d6e20643f1879b0fc2008c85483d3165a17ea00ec4d3003a12b43c886f08047121c5a54021802607cc001860f00163e6c3f1879b0036009c85f82310b8e438c018823d05920b1c10e86530292025c01040138006183c005801b002647ec2ec8c0f0dda07dc2c0808a8027008c00d85d90025008e001860f0036347401b8068803b0e3c015400b8072009c005801d004604ac02081ff236e1f8474880350005010601389468047009c016899a803b2794013801d1f361f8c905840f13fa24d4013865724fe241a00ec01b0006007453a860f00d204bc01b401d8256009c32b801d0046292c1e789cc8043001411f8b8509e24a4435a4003807201040108003004e2d7464c840e80830084001802712ea276a010c027133a010c7cd87e300060a5427c8005008a03dc01080410036011433c82950c2e1adc00185d310322e7c45d82ff06223fb48e9861b0f32227a020c027008227ba010c2950d6e00845954045852a058c0108da31542435a021c09f004e264a020c65717c62542001c041004e19f47cd80050086000c0b1877708a22f0c5a8851701ee29a45a540438082144414a801b1f361f8474887e31e8644bc30080270ba601ac0474041807e01040138f9b1a9e00143f280270a3603dc9048a69008601e41ed8b7c80870f6c5b140418e0e009c7cd87e11d221f8c7a18b9b1c8200b45cc40398bb2006a013c027021a3e6c3f187b50c12448c025801a804f009c0a68585008202fc35c801b227a0b8c90181dd0072145c5e882ff1e7e0b5a020c0270d7205342c2913d23f60b8c90181dd0dda010430789370c3610ac7f682ff05ad01065d0893880730b8c35d8bc314264afa013c0051f361f8c01385850cae13fc4f287ce805b174c00d4027804e1a6400d91d1009500ae26983d0804f161433e80ff05d60ac49418c0f00a207dc0f2831305de0354075402380ca007455440218aaa156c01c8da2803f04641e880768037003400f80550cfa008c13c859b0b96006c00b807705d6008200dc01b0b3601dc5528499221a0e4c61180f50c6a43bc1579163187603cc2304023805a008c00f867d00ee197c34087e30fc21fac3c28e910f5e009c00d802b00a625cc002851b183a315c4e3402d8046005c03b865f129e131433f87e30f0a00ae03b84c5143e0012011c67d04ad007e001802b008d000e00b8003001700744a34003802e19f41ec8003002e01dc64786850fc23a440b1894712ae1aac00e82f90c36293c49a4003802e01dc647867d0d0a1fb43ae87e10e8e3a4417581630bc2251c6758957003a3c6c7498dab063604ac20a826907ba039c3078b29000613ac00f8622800b002c00289528017002c00b4007850a01da002c0050bae001c4c5400b8bba0012003c005008a001c1d1800b1285001e095802d018e263c01182b3000e0c540a3402d931a17440024023800a1ac401684f90082443c506802315210106016804101721d543da84f9000a1ac488785d1000a010c022c5dd00ed01060168005008214240968a22808319b4016c3010cb21824498817d0255008e2e880c7151d0016020800f004600b40b1860f000a001a016c00f0cbe00b46bf802d008a181c11c85e1001e3e6c3f6875d0046001c897803f0c2a2bfc7a5800d081e28bc5a88fb10362235a022c045005a003c7cd87e30f6a07cc8e7898a808b00b42f0800f1f361f8474887e31e861ed4003912f0c0218547208a8d10e62a3c05e8a72805b0114016800f0046001c0248b0316aa2a4489782f90c0214242074049800e0114016800f1f361f8c01186570c1e2ca411f8395126202fc7a582010f9d0116016800f000e144c0208045040602fc4984045801e3e6c3f187b5000e07ac548803f01d2182c36f4041800e0e544c5402d800e00b4289800d040a0402016c1f3001e001c0168b8f008a2a84527402d801a174c00781f300823e6c3f08e910fc61ed4016808f060a2d52020c00f0082186c7f682ff0c12011685f8b8e8083001c3048a4f171d008e0078041029a47ec01140419316030400340298546) (ReplayFast.packedGroup 3 0x1a8c30b860f001e002c3c7803e800b000c000868b00220024033819d0d22076c00f80030ba2005c006839b0d820072000c0210002108c00a80130f6d00060108023002e00341aa800103b604ac70a8005043231140309226800b30d40028e0e8047005c006805900ad006e234819c802b000c2ee801b08d60054158401b80061a8409a801a802b000c34580148043175c001401b88da006c00c80030d421a54339866f00121a8c01e81db003e04dc1cf801d8c7a030c027401b855e11c200cc5dd0005005600180090d4204ca009d2890005003e77b800f0b6e0552007c02f0335002600185dd0ba2134400486710026)) (q (ReplayFast.packedGroup 2 0x1a3c53a86551d9a152c2c98f15210e442c15b852f0065001600180010d260ac402886890d1e005c00680050012195481d80e522163c1423392bc8013194c22e8c84800b000c34982b100a21a2434785990b261a9432a845b1909000600b800d0b16000c00080110d16019c00481db0ba22c44222819d000a) (q (ReplayFast.packedGroup 1 0x434982b10d12006c347910b221e303c01f800718020e72005c05102e2144477c810b09c5002600180010d260ac4002811d0656003400b858b0d12) (ReplayFast.packedGroup 0 0x6400185d10006076c000869305621a3c53a80050656002400590f50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32748 : (runProg 6 (evenMask 217) (s32748,get4 s32748 0) p32748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h38 h63 h64 h76 h82 h84 h90 h93 h94 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u102 := (R u38 Z1924 38)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,Z5040,Z930,Z930⟩,⟨Z1977,(R Z6769 u28 28),Z1977,Z1977⟩,⟨Z2772,Z7629,Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4175 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5278,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z6882,Z2207,Z2207⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7843 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4742 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1560 63),(R Z5627 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2358 62),Z7016,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3443⟩,⟨⟨(R Z702 u94 94),(R (R Z4870 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1770,Z5807,Z1770,Z1770⟩,⟨(R u121 Z2551 121),(R Z7283 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3983 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,(R Z5136 u84 84),Z1027,Z1027⟩,⟨(R u71 Z2023 71),Z6814,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2843 63),Z7719,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4422,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1222,Z5301,Z1222,Z1222⟩,⟨Z2232,Z6901,Z2232,Z2232⟩,(R u126 Z3202 126)⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5668,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2408,Z7078,Z2408,Z2408⟩,Z3505⟩,⟨⟨(R u71 Z739 71),(R (R Z4894 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1817,Z5848,Z1817,Z1817⟩,⟨Z2629,(R Z7413 u28 28),Z2629,Z2629⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4026 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1090,(R Z5188 u84 84),Z1090,Z1090⟩,⟨(R u121 Z2119 121),Z6838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2936 57),(R Z7756 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4494,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R Z5481 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2253,Z6940,Z2253,Z2253⟩,Z3321⟩,⟨⟨(R Z540 u76 76),(R (R Z4803 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1674 1),Z5696,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2454,Z7148,Z2454,Z2454⟩,Z3546⟩,⟨⟨(R Z783 u12 12),Z4933,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1848,Z6720,Z1848,Z1848⟩,⟨Z2655,Z7464,Z2655,Z2655⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z5245,Z1129,Z1129⟩,⟨Z2169,Z6860,Z2169,Z2169⟩,⟨(R u57 Z3020 57),Z7805,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4623 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1393 u89 89),Z5594,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2289,Z6984,Z2289,Z2289⟩,Z3382⟩,⟨⟨Z663,(R (R Z4840 u12 12) u76 76),Z663,Z663⟩,⟨(R u38 Z1724 38),Z5774,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2502 u104 104),Z7244,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3642⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4992,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6741,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z2719,(R Z7591 u28 28),Z2719,Z2719⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,Z5052,Z942,Z942⟩,⟨(R u7 Z1987 7),Z6776,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7669,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4223 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5283,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2216,Z6888,Z2216,Z2216⟩,(R u116 Z3105 116)⟩,⟨⟨(R u65 Z418 65),(R (R Z4746 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1581 93),Z5633,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7022 u104 104),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3451⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1790,(R Z5819 u109 109),Z1790,Z1790⟩,⟨(R (R Z2582 u18 18) u52 52),Z7303,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3999 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1047 u29 29),(R Z5160 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u38 Z2041 38),(R Z6819 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u120 Z2855 120),(R Z7734 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4439 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),Z5437,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2237,Z6913,Z2237,Z2237⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u90 Z486 90),(R (R Z4771 u12 12) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1649,Z5676,Z1649,Z1649⟩,⟨(R u63 Z2417 63),Z7106,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3512⟩,⟨⟨(R u71 Z746 71),(R Z4909 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z5957,Z1822,Z1822⟩,⟨(R Z2635 u52 52),(R Z7434 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4031 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1100,Z5215,Z1100,Z1100⟩,⟨Z2136,(R (R Z6843 u28 28) u104 104),Z2136,Z2136⟩,⟨(R u57 Z2945 57),(R Z7765 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4506,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1374,Z5488,Z1374,Z1374⟩,⟨(R Z2264 u12 12),Z6965,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3333⟩,⟨⟨Z599,(R (R Z4809 u12 12) u76 76),Z599,Z599⟩,⟨(R u65 Z1694 65),Z5754,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,(R Z7158 u104 104),Z2472,Z2472⟩,Z3579⟩,⟨⟨Z800,(R Z4958 u109 109),Z800,Z800⟩,⟨(R u116 Z1858 116),Z6725,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2665,Z7476,Z2665,Z2665⟩,Z3805⟩⟩,⟨⟨⟨Z160,(R Z4091 u109 109),Z160,Z160⟩,⟨(R u7 Z1139 7),Z5252,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z6865,Z2177,Z2177⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7812,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4651,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1433 90),Z5610,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2293 u76 76),Z6988,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3388⟩,⟨⟨Z679,(R (R Z4844 u12 12) u76 76),Z679,Z679⟩,⟨Z1740,Z5781,Z1740,Z1740⟩,⟨Z2507,(R Z7253 u28 28),Z2507,Z2507⟩,Z3649⟩,⟨⟨(R u65 Z853 65),Z5000,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1925 38),Z6745,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2744 u61 61),(R Z7596 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3903 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z5094 u84 84) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R Z6788 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2803 126),(R Z7690 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u38 Z263 38),Z4240,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1193,(R Z5288 u109 109),Z1193,Z1193⟩,⟨Z2221,Z6892,Z2221,Z2221⟩,(R u116 Z3115 116)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1591 93),Z5639,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2390 126),(R Z7027 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3470⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1799,(R Z5826 u109 109),Z1799,Z1799⟩,⟨(R u116 Z2589 116),Z7339,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4011 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1058 93),(R (R Z5167 u84 84) u109 109),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2083,(R Z6824 u104 104),Z2083,Z2083⟩,⟨(R u120 Z2908 120),(R (R Z7743 u28 28) u104 104),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4455,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5452,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2241,(R Z6922 u28 28),Z2241,Z2241⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4776 u12 12) u76 76) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1653 u94 94),(R Z5682 u109 109),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2432,Z7117,Z2432,Z2432⟩,Z3521⟩,⟨⟨Z758,(R Z4919 u84 84),Z758,Z758⟩,⟨Z1829,Z6089,Z1829,Z1829⟩,⟨(R u116 Z2643 116),(R Z7447 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4036 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1108 82),Z5235,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2157,Z6849,Z2157,Z2157⟩,⟨(R u121 Z2956 121),Z7791,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4575,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨Z2271,Z6971,Z2271,Z2271⟩,Z3351⟩,⟨⟨(R u93 Z628 93),(R (R Z4829 u12 12) u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1701 65),(R Z5762 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2480 u64 64),(R Z7192 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3611⟩,⟨⟨(R Z807 u76 76),Z4979,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1866 u104 104),Z6731,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7568 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3821⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4107,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1146 7),Z5268,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2186 u122 122),Z6870,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3047 121),Z7822,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4679,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5615,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2318 u61 61),(R (R Z6996 u28 28) u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3415⟩,⟨⟨Z685,(R (R (R Z4860 u12 12) u76 76) u109 109),Z685,Z685⟩,⟨Z1758,(R Z5791 u109 109),Z1758,Z1758⟩,⟨(R u121 Z2535 121),Z7266,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3671⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5025,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u38 Z1936 38),Z6756,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2757,(R Z7607 u104 104),Z2757,Z2757⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3974 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,(R Z5128 u84 84),Z976,Z976⟩,⟨(R u71 Z2018 71),Z6810,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),Z7705,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z287,(R Z4339 u109 109),Z287,Z287⟩,⟨(R Z1207 u56 56),Z5294,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2225,(R Z6896 u104 104),Z2225,Z2225⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1614,(R Z5664 u109 109),Z1614,Z1614⟩,⟨Z2402,Z7060,Z2402,Z2402⟩,Z3498⟩,⟨⟨(R u7 Z723 7),(R (R Z4887 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1813,Z5838,Z1813,Z1813⟩,⟨(R u116 (R u82 Z2599 82) 116),Z7373,(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4020 u12 12) u76 76) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z5173 u84 84),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6832,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z7749 u28 28) u104 104),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4482 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z5467,Z1358,Z1358⟩,⟨Z2245,Z6928,Z2245,Z2245⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z519,(R (R Z4780 u12 12) u76 76),Z519,Z519⟩,⟨(R Z1658 u94 94),Z5689,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7127,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3530⟩,⟨⟨Z774,(R Z4929 u109 109),Z774,Z774⟩,⟨(R Z1839 u52 52),Z6713,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2647 116),Z7454,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4044 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1115 82),Z5240,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2162,Z6856,Z2162,Z2162⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7800,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,Z4607,Z334,Z334⟩,⟨(R Z1389 u89 89),Z5588,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2279,Z6976,Z2279,Z2279⟩,Z3357⟩,⟨⟨Z653,(R (R Z4833 u12 12) u76 76),Z653,Z653⟩,⟨Z1712,Z5768,Z1712,Z1712⟩,⟨Z2487,Z7220,Z2487,Z2487⟩,Z3617⟩,⟨⟨Z811,Z4985,Z811,Z811⟩,⟨(R u38 Z1877 38),Z6737,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7578 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4159 u84 84) u109 109),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z5272,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R Z6875 u104 104),Z2194,Z2194⟩,⟨(R u121 Z3060 121),Z7827,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4736 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u62 Z1515 62),Z5621,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2348,Z7009,Z2348,Z2348⟩,Z3427⟩,⟨⟨Z693,(R (R Z4864 u12 12) u76 76),Z693,Z693⟩,⟨Z1762,Z5797,Z1762,Z1762⟩,⟨(R u121 Z2544 121),Z7274,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3689⟩,⟨⟨Z917,(R Z5032 u109 109),Z917,Z917⟩,⟨(R u38 Z1945 38),Z6761,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2767 u125 125),Z7617,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,Z5042,Z935,Z935⟩,⟨(R u7 Z1981 7),Z6772,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2777 62),Z7639,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4206,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5279,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2209,Z6884,Z2209,Z2209⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7845 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u63 Z1572 63),(R Z5628 u109 109),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 Z2360 62),(R Z7017 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3445⟩,⟨⟨(R Z703 u94 94),(R (R Z4871 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1773,Z5812,Z1773,Z1773⟩,⟨Z2556,(R Z7284 u104 104),Z2556,Z2556⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3990 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,(R (R Z5149 u84 84) u109 109),Z1030,Z1030⟩,⟨(R Z2024 u104 104),Z6815,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2848 u56 56),(R Z7723 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z297 u102 102),Z4423,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u120 Z1223 120),Z5303,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2233,Z6909,Z2233,Z2233⟩,(R u126 Z3207 126)⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1637,Z5670,Z1637,Z1637⟩,⟨(R u63 Z2409 63),(R Z7097 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3506⟩,⟨⟨(R u71 Z740 71),(R (R Z4896 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,Z5853,Z1818,Z1818⟩,⟨Z2632,Z7416,Z2632,Z2632⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4027 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1092,Z5210,Z1092,Z1092⟩,⟨(R u121 Z2123 121),(R Z6839 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),(R (R Z7759 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4498,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1366 u28 28),(R Z5482 u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2254,Z6942,Z2254,Z2254⟩,Z3323⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4805 u12 12) u76 76) u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1675 1),Z5700,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,(R Z7153 u104 104),Z2459,Z2459⟩,Z3547⟩,⟨⟨Z788,Z4935,Z788,Z788⟩,⟨(R u116 Z1852 116),(R Z6721 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2656,(R Z7469 u104 104),Z2656,Z2656⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z5248,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z6862,Z2171,Z2171⟩,⟨(R u57 Z3021 57),(R Z7808 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4627 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1421 90),Z5596,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2290 u76 76),Z6985,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3384⟩,⟨⟨Z667,(R (R (R Z4841 u12 12) u76 76) u109 109),Z667,Z667⟩,⟨Z1726,Z5775,Z1726,Z1726⟩,⟨(R Z2504 u104 104),(R Z7248 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3644⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4995,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1921 u102 102) u109 109),Z6742,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨Z2735,(R (R Z7592 u28 28) u104 104),Z2735,Z2735⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R Z5061 u84 84),Z943,Z943⟩,⟨(R u7 Z1990 7),(R Z6783 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2790 62),Z7684,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4227,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,(R Z5285 u109 109),Z1177,Z1177⟩,⟨Z2217,Z6889,Z2217,Z2217⟩,(R u116 Z3106 116)⟩,⟨⟨(R u65 Z422 65),(R (R Z4747 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1582 93),Z5634,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 Z2367 62),Z7023,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3452⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R Z5821 u109 109),Z1791,Z1791⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z7322 u28 28),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4002 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1049 u29 29),(R Z5163 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u38 Z2045 38),Z6821,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u120 Z2857 120),(R Z7737 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4442,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1250 57),Z5444,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,Z6919,Z2238,Z2238⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z488 u76 76),(R (R Z4772 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1650,Z5678,Z1650,Z1650⟩,⟨(R u63 Z2418 63),Z7107,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3515⟩,⟨⟨(R u71 Z748 71),(R (R Z4913 u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,Z6029,Z1823,Z1823⟩,⟨(R Z2637 u52 52),Z7437,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4033 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u18 18),Z5216,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2145,(R Z6844 u28 28),Z2145,Z2145⟩,⟨(R u57 Z2947 57),Z7769,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4559 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,Z5489,Z1375,Z1375⟩,⟨(R Z2267 u12 12),Z6967,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3337⟩,⟨⟨Z603,(R (R Z4811 u12 12) u76 76),Z603,Z603⟩,⟨(R u65 Z1695 65),Z5755,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),(R Z7163 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3606⟩,⟨⟨Z804,Z4959,Z804,Z804⟩,⟨Z1859,(R Z6726 u104 104),Z1859,Z1859⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7479 u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3806⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4094,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1141 7),Z5253,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,Z6866,Z2180,Z2180⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7814,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4654,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5611,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2294 u76 76),(R Z6993 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3390⟩,⟨⟨Z680,(R (R Z4845 u12 12) u76 76),Z680,Z680⟩,⟨Z1746,Z5784,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z7258,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨(R u65 Z856 65),Z5016,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1927 38),Z6747,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2745 u61 61),Z7597,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3915,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z5095 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),Z6789,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2807 126),(R (R Z7692 u28 28) u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u38 Z267 38),Z4319,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1194,(R Z5290 u109 109),Z1194,Z1194⟩,⟨Z2222,Z6893,Z2222,Z2222⟩,(R u116 Z3117 116)⟩,⟨⟨(R Z436 u89 89),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1604 u127 127),Z5645,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2393 126),Z7031,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3471⟩,⟨⟨(R u7 Z719 7),(R (R Z4883 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1802,(R Z5828 u109 109),Z1802,Z1802⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z7356 u28 28),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4014 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1064 93),(R (R Z5168 u84 84) u109 109),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2086 57),Z6826,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7744 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4473,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨Z2242,Z6924,Z2242,Z2242⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z515 u12 12),(R (R Z4777 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1654 u94 94),(R Z5683 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2434,Z7120,Z2434,Z2434⟩,Z3524⟩,⟨⟨Z761,Z4925,Z761,Z761⟩,⟨Z1831,(R Z6309 u28 28),Z1831,Z1831⟩,⟨(R u116 Z2644 116),(R (R Z7448 u28 28) u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4041 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1109 82),Z5237,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2159,(R Z6851 u104 104),Z2159,Z2159⟩,⟨(R u121 Z2961 121),Z7797,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4582,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1386,Z5499,Z1386,Z1386⟩,⟨Z2273,(R Z6972 u28 28),Z2273,Z2273⟩,Z3352⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1703 65),(R Z5763 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,Z7195,Z2481,Z2481⟩,Z3613⟩,⟨⟨Z808,Z4981,Z808,Z808⟩,⟨Z1871,Z6732,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7571,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4114,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5269 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u122 122),Z6871,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3048 121),(R Z7823 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4686,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5617 u109 109),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2319 u61 61),(R Z6997 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3422⟩,⟨⟨Z687,(R (R Z4861 u12 12) u76 76),Z687,Z687⟩,⟨(R Z1759 u102 102),(R Z5792 u109 109),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2538 121),(R Z7267 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3672⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5029 u109 109),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u38 Z1937 38),Z6757,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2758,Z7608,Z2758,Z2758⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5129 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z6811,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,(R Z7707 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z290,Z4342,Z290,Z290⟩,⟨Z1210,Z5296,Z1210,Z1210⟩,⟨Z2226,Z6897,Z2226,Z2226⟩,(R u62 Z3193 62)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5665,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2404 63),Z7062,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3500⟩,⟨⟨(R u7 Z725 7),(R (R Z4889 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,Z5839,Z1814,Z1814⟩,⟨(R u116 (R u82 Z2602 82) 116),Z7382,(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4022 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1078,(R Z5176 u84 84),Z1078,Z1078⟩,⟨(R u57 Z2102 57),Z6833,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7750 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4486,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1361,Z5468,Z1361,Z1361⟩,⟨Z2247,(R Z6936 u28 28),Z2247,Z2247⟩,(R u126 Z3306 126)⟩,⟨⟨Z532,(R (R Z4782 u12 12) u76 76),Z532,Z532⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z7132 u28 28) u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3531⟩,⟨⟨Z778,Z4930,Z778,Z778⟩,⟨(R Z1844 u52 52),Z6715,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2648 116),Z7457,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4051 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,Z5241,Z1118,Z1118⟩,⟨Z2163,Z6857,Z2163,Z2163⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7802,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4608,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1390 u89 89),(R Z5590 u109 109),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2280,Z6978,Z2280,Z2280⟩,Z3359⟩,⟨⟨Z654,(R (R Z4834 u12 12) u76 76),Z654,Z654⟩,⟨(R u38 Z1713 38),Z5769,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2493,Z7234,Z2493,Z2493⟩,Z3618⟩,⟨⟨(R u1 Z823 1),Z4986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1879 38),(R Z6738 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u116 Z2706 116),(R Z7588 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4162 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5273,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,(R Z6877 u104 104),Z2196,Z2196⟩,⟨(R Z3069 u127 127),Z7829,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z387,(R (R Z4738 u12 12) u76 76),Z387,Z387⟩,⟨(R u62 Z1516 62),Z5623,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2351 62),Z7010,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3428⟩,⟨⟨Z696,(R (R Z4866 u12 12) u76 76),Z696,Z696⟩,⟨(R Z1763 u102 102),Z5800,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2547 121),Z7277,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨Z922,(R Z5034 u109 109),Z922,Z922⟩,⟨(R u38 Z1948 38),Z6763,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2769 u125 125),Z7619,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,Z5047,Z938,Z938⟩,⟨(R u7 Z1984 7),Z6773,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7660,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4207,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5280,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,Z6885,Z2210,Z2210⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u1 Z402 1),(R (R Z4744 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1574 u29 29),(R Z5630 u109 109),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z7019,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3446⟩,⟨⟨(R Z704 u94 94),(R (R Z4872 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1787,(R Z5817 u109 109),Z1787,Z1787⟩,⟨Z2560,Z7299,Z2560,Z2560⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3991 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1044 u29 29),(R Z5150 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u38 Z2032 38),Z6817,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u120 Z2852 120),Z7727,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4431,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 Z1224 120),Z5308,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2234,Z6911,Z2234,Z2234⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z484,(R (R (R Z4766 u12 12) u76 76) u84 84),Z484,Z484⟩,⟨Z1638,(R Z5672 u109 109),Z1638,Z1638⟩,⟨(R u63 Z2411 63),Z7099,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3509⟩,⟨⟨(R u71 Z742 71),(R (R Z4899 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z5855,Z1819,Z1819⟩,⟨Z2633,(R Z7418 u104 104),Z2633,Z2633⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4028 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1097 u18 18),Z5212,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u121 Z2125 121),(R Z6840 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2940 57),(R (R Z7760 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4499,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R Z5484 u109 109),Z1372,Z1372⟩,⟨Z2256,Z6959,Z2256,Z2256⟩,Z3326⟩,⟨⟨(R Z544 u76 76),(R (R Z4806 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1689 65),Z5703,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z7154,Z2461,Z2461⟩,Z3550⟩,⟨⟨Z794,Z4954,Z794,Z794⟩,⟨Z1853,Z6723,Z1853,Z1853⟩,⟨Z2658,Z7473,Z2658,Z2658⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4086,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5250 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,Z6863,Z2173,Z2173⟩,⟨(R u57 Z3022 57),(R Z7809 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4635 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1424 90),Z5608,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2291 u76 76),Z6986,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3385⟩,⟨⟨Z676,(R (R Z4842 u12 12) u76 76),Z676,Z676⟩,⟨(R u38 Z1729 38),Z5777,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2505 u104 104),(R Z7250 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3645⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4996,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R Z1922 u102 102) u109 109),(R Z6743 u104 104),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R Z2740 u61 61),(R Z7593 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R (R Z5065 u84 84) u109 109),Z958,Z958⟩,⟨(R u7 Z1992 7),Z6785,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7688 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4232,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5286 u109 109),Z1182,Z1182⟩,⟨Z2219,Z6890,Z2219,Z2219⟩,Z3107⟩,⟨⟨(R u65 Z424 65),(R (R Z4749 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1585,Z5636,Z1585,Z1585⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7024,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3456⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1793,(R Z5823 u109 109),Z1793,Z1793⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7333 u28 28),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4004 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1051 93),(R (R Z5165 u84 84) u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2048,Z6822,Z2048,Z2048⟩,⟨(R Z2877 u127 127),(R Z7741 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4443,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1251 57),Z5445,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2239,Z6920,Z2239,Z2239⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z493,(R (R Z4774 u12 12) u76 76),Z493,Z493⟩,⟨Z1651,(R Z5680 u109 109),Z1651,Z1651⟩,⟨(R u63 Z2420 63),Z7111,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3517⟩,⟨⟨(R u71 Z749 71),(R Z4914 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,Z6049,Z1825,Z1825⟩,⟨(R u116 Z2640 116),(R Z7445 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4034 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1102 u18 18),Z5217,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2147,(R Z6845 u28 28),Z2147,Z2147⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7771 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4566,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1376,Z5492,Z1376,Z1376⟩,⟨Z2269,Z6968,Z2269,Z2269⟩,Z3339⟩,⟨⟨(R Z620 u29 29),(R (R Z4826 u12 12) u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1698 65),Z5759,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),(R Z7164 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3609⟩,⟨⟨(R Z805 u76 76),Z4960,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u116 Z1860 116),Z6727,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2694 116),Z7483,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3808⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4095,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),Z5254,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2183 u122 122),Z6868,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3033 57),(R Z7818 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4659,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1487 93),Z5612,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2310,(R Z6994 u28 28),Z2310,Z2310⟩,Z3412⟩,⟨⟨Z682,(R (R Z4847 u12 12) u76 76),Z682,Z682⟩,⟨Z1752,(R Z5789 u109 109),Z1752,Z1752⟩,⟨(R u57 Z2512 57),Z7261,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3656⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5019,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u38 Z1928 38),Z6752,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2751,Z7601,Z2751,Z2751⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3939,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z5115 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),Z6807,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7693 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z268,Z4322,Z268,Z268⟩,⟨Z1203,Z5292,Z1203,Z1203⟩,⟨Z2223,Z6894,Z2223,Z2223⟩,(R Z3120 u122 122)⟩,⟨⟨Z440,(R (R (R Z4756 u12 12) u76 76) u84 84),Z440,Z440⟩,⟨Z1606,Z5648,Z1606,Z1606⟩,⟨(R (R Z2396 u102 102) u109 109),Z7033,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3472⟩,⟨⟨(R u7 Z720 7),(R (R Z4884 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R Z5830 u109 109),Z1805,Z1805⟩,⟨(R u82 Z2596 82),Z7370,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4018 u12 12) u76 76) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1067 93),(R (R Z5170 u84 84) u109 109),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2089 57),(R Z6829 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7745 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4475,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1353,(R Z5465 u109 109),Z1353,Z1353⟩,⟨Z2243,Z6925,Z2243,Z2243⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z517 u12 12),(R (R Z4778 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1655 u94 94),(R Z5685 u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7122,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3525⟩,⟨⟨Z768,Z4927,Z768,Z768⟩,⟨Z1833,(R Z6609 u104 104),Z1833,Z1833⟩,⟨(R u116 Z2645 116),(R Z7449 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4042 u12 12) u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1112,Z5238,Z1112,Z1112⟩,⟨Z2160,Z6852,Z2160,Z2160⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7798 u104 104),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4599,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1387,Z5501,Z1387,Z1387⟩,⟨Z2274,Z6973,Z2274,Z2274⟩,Z3353⟩,⟨⟨(R Z647 u109 109),(R (R Z4831 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1704 65),(R Z5764 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,(R Z7217 u28 28),Z2484,Z2484⟩,Z3615⟩,⟨⟨(R Z809 u76 76),(R Z4983 u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u38 Z1874 38),Z6733,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u116 Z2700 116),Z7572,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3824⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4142 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1149 7),Z5270,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u122 122),Z6873,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3058 121),(R Z7824 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5618,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2320 u61 61),(R Z6998 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3424⟩,⟨⟨Z689,(R (R Z4862 u12 12) u76 76),Z689,Z689⟩,⟨(R Z1760 u102 102),(R Z5794 u109 109),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2541 121),Z7268,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3675⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5030 u109 109),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u38 Z1942 38),(R Z6759 u104 104),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2761,Z7612,Z2761,Z2761⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5130 u84 84) u109 109),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z6812,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2836 63),Z7708,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z294,Z4347,Z294,Z294⟩,⟨(R u120 Z1212 120),Z5298,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2228,Z6898,Z2228,Z2228⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5666,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2406,Z7064,Z2406,Z2406⟩,Z3501⟩,⟨⟨(R u71 Z733 71),(R (R Z4890 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1815,Z5841,Z1815,Z1815⟩,⟨(R u82 Z2605 82),Z7384,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4023 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z5181 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2112 121),(R Z6834 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z7751 u28 28),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4487,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1362 u28 28),Z5469,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2248,Z6938,Z2248,Z2248⟩,Z3318⟩,⟨⟨Z535,(R (R Z4800 u12 12) u76 76),Z535,Z535⟩,⟨(R u1 Z1663 1),Z5693,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u127 127),Z7145,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3534⟩,⟨⟨(R Z779 u12 12),Z4931,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1846,Z6716,Z1846,Z1846⟩,⟨(R u116 Z2649 116),Z7461,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1121 82),Z5242,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2166,(R Z6858 u104 104),Z2166,Z2166⟩,⟨Z3018,(R Z7803 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z4614,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1391 u89 89),Z5591,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2282,Z6979,Z2282,Z2282⟩,Z3375⟩,⟨⟨Z655,(R (R Z4836 u12 12) u76 76),Z655,Z655⟩,⟨(R u38 Z1718 38),Z5770,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2499,(R Z7238 u28 28),Z2499,Z2499⟩,Z3619⟩,⟨⟨(R u1 Z825 1),Z4987,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1897,Z6739,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7589 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3837⟩⟩,⟨⟨⟨Z194,(R Z4163 u84 84),Z194,Z194⟩,⟨(R u71 Z1165 71),Z5275,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,Z6878,Z2198,Z2198⟩,⟨Z3071,Z7831,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4739 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1520 62),(R Z5625 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),(R Z7011 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3430⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4868 u12 12) u76 76) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1764 u102 102),Z5803,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2548 121),(R Z7278 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3692⟩,⟨⟨Z924,Z5036,Z924,Z924⟩,⟨(R u38 Z1949 38),Z6764,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2770 u125 125),(R Z7623 u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,Z5049,Z940,Z940⟩,⟨(R u7 Z1986 7),Z6775,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2781 62),(R Z7668 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4215,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5281,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z6886,Z2212,Z2212⟩,(R u116 Z3102 116)⟩,⟨⟨(R u65 Z415 65),(R (R Z4745 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1580 93),Z5632,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 Z2364 62),Z7021,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3449⟩,⟨⟨Z705,(R (R Z4874 u12 12) u76 76),Z705,Z705⟩,⟨Z1788,(R Z5818 u109 109),Z1788,Z1788⟩,⟨(R Z2581 u52 52),Z7300,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3998 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R Z5151 u84 84),Z1046,Z1046⟩,⟨Z2035,Z6818,Z2035,Z2035⟩,⟨(R u120 Z2854 120),Z7729,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4435,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1228 120),(R Z5435 u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2236,(R Z6912 u104 104),Z2236,Z2236⟩,(R u63 Z3231 63)⟩,⟨⟨(R u90 Z485 90),(R (R Z4769 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1640,Z5673,Z1640,Z1640⟩,⟨(R u63 Z2413 63),Z7101,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3510⟩,⟨⟨(R u71 Z745 71),(R Z4904 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,Z5858,Z1820,Z1820⟩,⟨(R Z2634 u52 52),Z7427,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4030 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1098 u18 18),(R Z5214 u109 109),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2131 u109 109),(R Z6841 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2941 57),(R Z7763 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4500,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R Z5486 u109 109),Z1373,Z1373⟩,⟨Z2259,(R Z6961 u28 28),Z2259,Z2259⟩,Z3328⟩,⟨⟨Z545,(R (R Z4807 u12 12) u76 76),Z545,Z545⟩,⟨(R u65 Z1692 65),(R Z5753 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z7157,Z2463,Z2463⟩,Z3572⟩,⟨⟨Z799,Z4956,Z799,Z799⟩,⟨(R u116 Z1854 116),Z6724,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2659,Z7475,Z2659,Z2659⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4087,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),Z5251,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2175,(R Z6864 u104 104),Z2175,Z2175⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7811 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4642 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R Z5609 u109 109),Z1427,Z1427⟩,⟨(R Z2292 u76 76),(R Z6987 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3386⟩,⟨⟨Z677,(R (R Z4843 u12 12) u76 76),Z677,Z677⟩,⟨(R u38 Z1731 38),Z5779,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R Z2506 u104 104),(R (R Z7252 u28 28) u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3647⟩,⟨⟨(R u65 Z849 65),Z4997,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u109 109),Z6744,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2741 u61 61),(R Z7594 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3895 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z5071 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),Z6786,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7689 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z247,Z4239,Z247,Z247⟩,⟨Z1187,(R Z5287 u109 109),Z1187,Z1187⟩,⟨Z2220,(R Z6891 u28 28),Z2220,Z2220⟩,(R u116 Z3114 116)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1590 93),Z5638,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2386 126),Z7026,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3469⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4879 u12 12) u76 76) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1796,(R Z5824 u109 109),Z1796,Z1796⟩,⟨(R u116 Z2587 116),Z7335,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4010 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1054 93),(R (R Z5166 u84 84) u109 109),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2055 u56 56),Z6823,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7742 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4447,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5447,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2240,Z6921,Z2240,Z2240⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z512,(R (R Z4775 u12 12) u76 76),Z512,Z512⟩,⟨Z1652,(R Z5681 u109 109),Z1652,Z1652⟩,⟨Z2423,Z7114,Z2423,Z2423⟩,Z3519⟩,⟨⟨(R u71 Z751 71),(R Z4915 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z6057,Z1827,Z1827⟩,⟨(R u116 Z2642 116),(R Z7446 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4035 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1103 82),Z5220,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2151,Z6848,Z2151,Z2151⟩,⟨(R u121 Z2955 121),(R Z7777 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4567,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1377,Z5494,Z1377,Z1377⟩,⟨Z2270,Z6970,Z2270,Z2270⟩,Z3341⟩,⟨⟨(R Z625 u29 29),(R (R Z4828 u12 12) u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1700 65),(R Z5761 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2479 u64 64),Z7167,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3610⟩,⟨⟨(R Z806 u76 76),Z4964,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u116 Z1864 116),Z6730,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2695 116),Z7485,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3818⟩⟩,⟨⟨⟨Z164,Z4099,Z164,Z164⟩,⟨(R u7 Z1145 7),Z5256,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2185 u122 122),(R Z6869 u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3046 121),Z7820,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4666,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5613,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2316 u61 61),(R Z6995 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3413⟩,⟨⟨Z683,(R (R Z4859 u12 12) u76 76),Z683,Z683⟩,⟨Z1753,(R Z5790 u109 109),Z1753,Z1753⟩,⟨(R u57 Z2518 57),Z7265,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3670⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5023,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u38 Z1931 38),(R Z6754 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2755,Z7605,Z2755,Z2755⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3947,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5119 u84 84) u109 109),Z969,Z969⟩,⟨(R u71 Z2016 71),(R Z6808 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7701,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z284,Z4334,Z284,Z284⟩,⟨(R Z1205 u56 56),Z5293,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2224,Z6895,Z2224,Z2224⟩,(R u62 Z3191 62)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1609,Z5663,Z1609,Z1609⟩,⟨Z2401,Z7035,Z2401,Z2401⟩,Z3475⟩,⟨⟨(R u7 Z722 7),(R (R Z4885 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1808,(R Z5833 u109 109),Z1808,Z1808⟩,⟨(R u116 Z2598 116),Z7371,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3732⟩⟩,⟨⟨⟨Z35,(R (R (R Z4019 u12 12) u76 76) u109 109),Z35,Z35⟩,⟨Z1072,(R Z5172 u84 84),Z1072,Z1072⟩,⟨(R u57 Z2093 57),Z6831,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 Z2913 120),(R Z7748 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4478,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1355,Z5466,Z1355,Z1355⟩,⟨Z2244,Z6926,Z2244,Z2244⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R Z518 u12 12),(R (R Z4779 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1656 u94 94),Z5688,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2449 u109 109),(R Z7123 u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3528⟩,⟨⟨Z772,Z4928,Z772,Z772⟩,⟨Z1836,Z6661,Z1836,Z1836⟩,⟨(R u116 Z2646 116),(R Z7450 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3778⟩⟩,⟨⟨⟨Z88,(R (R Z4043 u12 12) u76 76),Z88,Z88⟩,⟨(R u82 Z1114 82),(R Z5239 u109 109),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2161,Z6853,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7799,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4602,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1388 u89 89),Z5504,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2276,Z6974,Z2276,Z2276⟩,Z3355⟩,⟨⟨Z652,(R (R Z4832 u12 12) u76 76),Z652,Z652⟩,⟨Z1706,(R Z5766 u109 109),Z1706,Z1706⟩,⟨Z2486,Z7219,Z2486,Z2486⟩,Z3616⟩,⟨⟨(R Z810 u76 76),Z4984,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z1876 38),Z6735,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7574,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3825⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4154 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),Z5271,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R Z6874 u104 104),Z2189,Z2189⟩,⟨(R u121 Z3059 121),(R Z7826 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4734 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5619,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R Z2321 u61 61),Z7003,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3425⟩,⟨⟨Z691,(R (R Z4863 u12 12) u76 76),Z691,Z691⟩,⟨(R Z1761 u102 102),Z5796,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2542 121),(R Z7273 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5031 u109 109),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u38 Z1943 38),Z6760,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2766 u125 125),(R Z7613 u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3982 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5131 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z6813 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2840 63),(R Z7713 u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4350,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u120 Z1217 120),Z5299,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2230,Z6900,Z2230,Z2230⟩,(R u126 Z3201 126)⟩,⟨⟨Z473,(R (R (R Z4762 u12 12) u76 76) u84 84),Z473,Z473⟩,⟨(R (R Z1631 u28 28) u64 64),Z5667,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2407 63),Z7074,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3503⟩,⟨⟨(R u71 Z736 71),(R (R Z4892 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1816,Z5845,Z1816,Z1816⟩,⟨Z2613,Z7392,Z2613,Z2613⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4024 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1084,(R Z5185 u84 84),Z1084,Z1084⟩,⟨(R u121 Z2117 121),Z6835,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2935 57),(R (R Z7754 u28 28) u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4490,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z5471,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,Z6939,Z2250,Z2250⟩,Z3319⟩,⟨⟨Z538,(R (R Z4801 u12 12) u76 76),Z538,Z538⟩,⟨(R u1 Z1672 1),Z5694,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7147 u104 104),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3545⟩,⟨⟨(R Z780 u12 12),Z4932,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u116 Z1847 116),Z6719,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2651,(R Z7463 u104 104),Z2651,Z2651⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4063,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),Z5243,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2167,Z6859,Z2167,Z2167⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7804,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4622 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,Z5592,Z1392,Z1392⟩,⟨Z2285,Z6981,Z2285,Z2285⟩,Z3378⟩,⟨⟨Z657,(R (R Z4839 u12 12) u76 76),Z657,Z657⟩,⟨(R u38 Z1723 38),Z5772,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2501 u104 104),Z7241,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3620⟩,⟨⟨(R u1 Z827 1),Z4989,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1909,Z6740,Z1909,Z1909⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7590 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4167 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5277 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,Z6880,Z2204,Z2204⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7834 u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4741 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1553,(R Z5626 u109 109),Z1553,Z1553⟩,⟨(R u62 (R u38 Z2356 38) 62),Z7012,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3441⟩,⟨⟨(R Z701 u94 94),(R (R Z4869 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1765,Z5805,Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z7280,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3694⟩,⟨⟨Z926,Z5037,Z926,Z926⟩,⟨(R u38 Z1950 38),Z6767,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2771 u125 125),Z7627,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32748 ok32748)
