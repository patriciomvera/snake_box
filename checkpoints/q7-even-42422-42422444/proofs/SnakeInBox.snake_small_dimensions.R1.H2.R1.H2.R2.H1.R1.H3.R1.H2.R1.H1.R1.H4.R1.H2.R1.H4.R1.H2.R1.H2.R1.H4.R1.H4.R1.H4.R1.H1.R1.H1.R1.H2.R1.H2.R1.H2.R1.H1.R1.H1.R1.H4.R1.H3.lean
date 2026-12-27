import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s39927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 7674539165976971395084) (lf 57349)) (node (lf 3422871587) (lf 128656551796842) (lf 7453277332776530870314) (lf 3422871587)) (node (lf 125907840311491) (lf 918839888643096620) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676933) (lf 123158993305686) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760533807327459983364) (lf 3162463) (lf 8191093040436098662420) (lf 79791760533807327459983364)) (node (lf 6862972516324592599178) (lf 1008900880973791256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 100061330079798) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726117) (lf 8634103170363527299168) (lf 15906726117) (lf 15906726117))) (node (node (lf 9731940489) (lf 102263909990407) (lf 828759098526138390) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 131948912230424) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916691) (lf 1053944574500208698) (lf 14295916691) (lf 14295916691)) (node (lf 1007667) (lf 5534653800828964536328) (lf 1007667) (lf 1007667))) (node (node (lf 85232590957989897410068490) (lf 112162400985142) (lf 828759099197227040) (lf 85232590957989897410068490)) (node (lf 12550824107) (lf 13690798120) (lf 12550824107) (lf 12550824107)) (node (lf 14832804045) (lf 8486511185782886891584) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 7674593206973476683784) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335429) (lf 3506491) (lf 7305676342096147333132) (lf 1335429)) (node (lf 10773348921001831055364) (lf 136348502523990) (lf 936849889374634032) (lf 10773348921001831055364)) (node (lf 56630687899719) (lf 1053936877918814252) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007367) (lf 1080989268585611364) (lf 15504007367) (lf 15504007367))) (node (node (lf 1663115) (lf 3359079) (lf 882806691967041556) (lf 1663115)) (node (lf 90673421238059478307651620) (lf 1116992771199516696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6376005711) (lf 954863182332723254) (lf 6376005711) (lf 6376005711)) (node (lf 13503521126143666995278) (lf 891787500862357512) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3422740499) (lf 123154362794008) (lf 8191264178321450680342) (lf 3422740499)) (node (lf 3959873587) (lf 1117024657037197336) (lf 3959873587) (lf 3959873587)) (node (lf 14832803989) (lf 1080966172667199546) (lf 14832803989) (lf 14832803989)) (node (lf 8121147495) (lf 6051198663690790535176) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214764557) (lf 102263910105146) (lf 8191246169420499304480) (lf 2214764557)) (node (lf 1581231) (lf 116554004594728) (lf 1581231) (lf 1581231)) (node (lf 14967070927) (lf 123158993305672) (lf 14967070927) (lf 14967070927)) (node (lf 3244303) (lf 909828288926007304) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 5903633724897170210836) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 1117018060974129252) (lf 936857586492899398) (lf 88858040197222780681601030)) (node (lf 1477224663142154308) (lf 9150566939844758159404) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 136355549855972) (lf 9150566961834990714964) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 385035) (lf 3441009) (lf 8191291198819703324692) (lf 385035)) (node (lf 1062946280693858444) (lf 981890277923356696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 9150566945342316298294) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 882787998591647766) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 4832165899) (lf 828753601236353050) (lf 14295408773)) (node (lf 12349489300) (lf 112162400288808) (lf 12349489300) (lf 12349489300)) (node (lf 2031828) (lf 9150666026733141884986) (lf 2031828) (lf 2031828)) (node (lf 25233924212) (lf 7231799291609604079624) (lf 25233924212) (lf 25233924212))) (node (node (lf 10805829783) (lf 1026926274868150283) (lf 882806693040783396) (lf 10805829783)) (node (lf 1441187618913386528) (lf 1080983764853276712) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101304993) (lf 125351037157448) (lf 15101304993) (lf 15101304993)) (node (lf 3522841) (lf 8191291192222633558024) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3342673) (lf 6051252713483388846100) (lf 1105927)) (node (lf 1333091880732508196) (lf 13690535960) (lf 8191291226307494019142) (lf 1333091880732508196)) (node (lf 129207314784459) (lf 8633913996089433210934) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 1080987063388209238) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 3473785) (lf 7674566193072293806102) (lf 1695879)) (node (lf 16040452263) (lf 136347495497752) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 918839889582620730) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194289) (lf 101166210785318) (lf 16175194289) (lf 16175194289))) (node (node (lf 100066162565254) (lf 819749699509993516) (lf 8191264180520473935898) (lf 100066162565254)) (node (lf 12282388631) (lf 1008908577555300392) (lf 12282388631) (lf 12282388631)) (node (lf 999920078253867162) (lf 1117004870659801152) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16577847519) (lf 7453205256490795139080) (lf 16577847519) (lf 16577847519))) (node (node (lf 6510092321) (lf 123154631229512) (lf 8781442903887011250214) (lf 6510092321)) (node (lf 13624713411) (lf 7822239236948668891180) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1053967664244621384) (lf 15369789603) (lf 15369789603)) (node (lf 3162407) (lf 6051207673089068548108) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548869) (lf 3211569) (lf 7231844329804901122060) (lf 548869)) (node (lf 12013838499) (lf 981901276328181844) (lf 936849888971980842) (lf 12013838499)) (node (lf 125907840311429) (lf 8265006130714777223212) (lf 125907840311429) (lf 125907840311429)) (node (lf 1062975421309026468) (lf 131955086458966) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 79174032212100) (lf 3375457) (lf 7305658332095684329492) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 1080958476085461016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323533) (lf 1035927976699035702) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 8855491120846208843872) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715081) (lf 9060024344) (lf 891813891356016662) (lf 10805715081)) (node (lf 132504104607919) (lf 1026943867054456856) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 1026932877709574202) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 6124949611188743929864) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952621706) (lf 981884783653765174) (lf 8191147090228696973344) (lf 981886983952621706)) (node (lf 102816283967642) (lf 123151745351720) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690001999) (lf 8486529200181396406336) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211529) (lf 7231889363602151653384) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3408193) (lf 7305703363693911605260) (lf 1597575)) (node (lf 11611185285) (lf 1035947767908483083) (lf 8191237171017337569328) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 981896880496263212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1117021364139524202) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652990688889487364) (lf 3539303) (lf 7305793440084505690132) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 954865381221548056) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 8634031089679745056822) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143398363182) (lf 666609718516678668) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013707411) (lf 126450682494987) (lf 6272613645666841002010) (lf 12013707411)) (node (lf 1532083) (lf 94562832187432) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 8855419042361449857082) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798647) (lf 7231790284410349322248) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478164998020239933460) (lf 981886982677020730) (lf 6272640672762163413028) (lf 10478164998020239933460)) (node (lf 1532087) (lf 1053958868151468072) (lf 1532087) (lf 1532087)) (node (lf 53332689952801) (lf 131955086458952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178773) (lf 7305793433487435923464) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 7453160227091591118868) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1080990363466727526) (lf 999910180299456586) (lf 88859811120685952352403462)) (node (lf 58829174300739) (lf 8855464070661142249516) (lf 58829174300739) (lf 58829174300739)) (node (lf 16644964582) (lf 8855446078252865290324) (lf 16644964582) (lf 16644964582))) (node (node (lf 647215) (lf 3539313) (lf 6272586621870053474326) (lf 647215)) (node (lf 7449485359) (lf 1053947873035026456) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192783) (lf 8855446061760190873654) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 909811795379175450) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 30238650343447) (lf 9060401192) (lf 7453250302382673575962) (lf 30238650343447)) (node (lf 1499191) (lf 1008906378532012072) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 981890277923422272) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007707) (lf 8191029983444245594120) (lf 1007707) (lf 1007707))) (node (node (lf 1302683) (lf 1053947873035026443) (lf 1071957877390688292) (lf 1302683)) (node (lf 106115288670369) (lf 1053965465221333032) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 136347495612488) (lf 1859683) (lf 1859683)) (node (lf 3326235) (lf 6051198665889813790732) (lf 3326235) (lf 3326235)))) (node (node (node (lf 581639) (lf 3473749) (lf 828750302298767380) (lf 581639)) (node (lf 32438747504683) (lf 123151745089560) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 918839889314185270) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071986469458690218) (lf 1117019159478976598) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7600842271574581133446) (lf 3219847) (lf 828752501456273430) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 126457528238104) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080978823360118928) (lf 8265006138411358617658) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507057660081) (lf 101166881923120) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143619768329) (lf 112161729896492) (lf 7305649331493499338784) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 1080966172666970152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 8412670166292385923136) (lf 1810525) (lf 1810525)) (node (lf 16510730462) (lf 6272631650169745866760) (lf 16510730462) (lf 16510730462))) (node (node (lf 123708011454623) (lf 128652189450312) (lf 936849888703545382) (lf 123708011454623)) (node (lf 14161600707) (lf 9150404810258172526636) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 1080990361923141704) (lf 15772442819) (lf 15772442819)) (node (lf 3309863) (lf 7231799293808627335180) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 8191075021639542636556) (lf 548875)) (node (lf 15235080355) (lf 1117009265149542484) (lf 7453376411968333201450) (lf 15235080355)) (node (lf 1026932878448541828) (lf 9150449846254446313516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 56631493189671) (lf 1053962173263200346) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1138699) (lf 3514795) (lf 6494019607249497178132) (lf 1138699)) (node (lf 26941055131661) (lf 112162400288792) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 954875283403079734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 9150639028225121796196) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027071633) (lf 102263909990424) (lf 1071957876451164182) (lf 14027071633)) (node (lf 132504104607889) (lf 1035953265466703896) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308438262509764628) (lf 8265096210403906191418) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1859795) (lf 7231754255613330292744) (lf 1859795) (lf 1859795))) (node (node (lf 2214813709) (lf 1035927978913873974) (lf 936849888300892192) (lf 2214813709)) (node (lf 4362575917) (lf 131948912115752) (lf 4362575917) (lf 4362575917)) (node (lf 12913153249393756454942) (lf 8855473088855513284672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326217) (lf 828759097586614280) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3522881) (lf 936849886958714892) (lf 1335443)) (node (lf 1368103) (lf 1035951068658057312) (lf 8191264192615101841456) (lf 1368103)) (node (lf 1035941177349128326) (lf 1080976072298594348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 1026937269984608340) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 774698310208405636) (lf 3457387) (lf 8781532965983954173972) (lf 774698310208405636)) (node (lf 97318390243469) (lf 1026922976333217816) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1035927976699150390) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090831) (lf 675621316220600340) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161207443) (lf 131950724382744) (lf 7305631313796454940698) (lf 14161207443)) (node (lf 12282388627) (lf 1008900880973791272) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 8634085135074296856634) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130743) (lf 8191020976244990836744) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302559) (lf 1035930178205564986) (lf 6494019616045590200356) (lf 1302559)) (node (lf 1499295) (lf 125351037157416) (lf 1499295) (lf 1499295)) (node (lf 1585320401323032608) (lf 1008922871206674504) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211543) (lf 8781532959386884407304) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 6125012668180596998164) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1117021359777448042) (lf 7453376426261984362564) (lf 1035923583015338118)) (node (lf 12175328513094792527882) (lf 9150638997438796218412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 59930565173291) (lf 8855491114249139077204) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1302673) (lf 3473779) (lf 7674539171474529533974) (lf 1302673)) (node (lf 11879702699) (lf 116553870278680) (lf 11879702699) (lf 11879702699)) (node (lf 12396716465226540187664) (lf 9150611981338590085174) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1657386792662171696) (lf 101165808181280) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 47832447049751) (lf 126450682626059) (lf 909828290133966874) (lf 47832447049751)) (node (lf 1396180759362289702) (lf 1080963973643681832) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122610379350219) (lf 1053947873035092032) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007677) (lf 828747002958528520) (lf 1007677) (lf 1007677))) (node (node (lf 1826975) (lf 13691347016) (lf 8191264186018032074788) (lf 1826975)) (node (lf 5033730115) (lf 1117019159478976552) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1053962166686400584) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 828743704692031500) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3408215) (lf 7674566191972782178324) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 131948911853592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 8265006136212335362102) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941613) (lf 8486511200076538052698) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 3441021) (lf 828753600967917590) (lf 3288473613)) (node (lf 35737416605737) (lf 1008922871206674456) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 9150449853951027707962) (lf 5839167571) (lf 5839167571)) (node (lf 1007733) (lf 111063023444042) (lf 1007733) (lf 1007733))) (node (node (lf 1261025489527685128) (lf 1035922479140667403) (lf 828753601639006240) (lf 1261025489527685128)) (node (lf 16711688377) (lf 954868679756480552) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 1053947873035206720) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 7305649318299359805448) (lf 3227907) (lf 3227907))) (node (node (lf 123158188531870) (lf 136348770959432) (lf 7674728331454972461094) (lf 123158188531870)) (node (lf 8338874188302428700867) (lf 837764094462738476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382426180) (lf 1117024657037197384) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424553) (lf 6051225687487578062860) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 6272640659568023879692) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 123154631229526) (lf 8781559999676346351658) (lf 1351717)) (node (lf 47833655337027) (lf 981879282807144492) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400242012121219110) (lf 1035951073288568928) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 614411) (lf 3424613) (lf 7231916391796985692180) (lf 614411)) (node (lf 33538124898317) (lf 1008906378532012056) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898083468) (lf 1035940076695896118) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929839) (lf 666607519493423112) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1543675923) (lf 9060401176) (lf 7453376400973216923670) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 1053968763756265496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510330785989) (lf 981886979388653626) (lf 121510330785989) (lf 121510330785989)) (node (lf 991349) (lf 8190984947447971807240) (lf 991349) (lf 991349))) (node (node (lf 4093861909) (lf 1080963975456096310) (lf 7674728328156437577760) (lf 4093861909)) (node (lf 1581243) (lf 123158993305640) (lf 1581243) (lf 1581243)) (node (lf 15101321435) (lf 9150666030031676768320) (lf 15101321435) (lf 15101321435)) (node (lf 3293453) (lf 7674638242969750470664) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3195205) (lf 7674755338759085572108) (lf 1089541)) (node (lf 56628540153895) (lf 1035953265466703883) (lf 936856486981271620) (lf 56628540153895)) (node (lf 44535120453701) (lf 9150539918246993887276) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175128805) (lf 1117009263874195540) (lf 16175128805) (lf 16175128805))) (node (node (lf 918828891447050372) (lf 3309935) (lf 8781541973183208931348) (lf 918828891447050372)) (node (lf 792728653582860428) (lf 1116994970222805016) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 8265123229802647207990) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 720658412006014998) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 100064886702120) (lf 6493992588950267789338) (lf 1220629)) (node (lf 12416606357) (lf 1116987273641295912) (lf 12416606357) (lf 12416606357)) (node (lf 16711950549) (lf 8634112156672061128762) (lf 16711950549) (lf 16711950549)) (node (lf 2039929) (lf 6051207670890045292552) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 105562176553024) (lf 828759099465662500) (lf 2080595991)) (node (lf 175926223011888) (lf 136347495612456) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101321425) (lf 1080980466318344264) (lf 15101321425) (lf 15101321425)) (node (lf 3326231) (lf 8781541966586139164680) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 7305604288900155785236) (lf 13221601413)) (node (lf 26940786663461) (lf 100059182333976) (lf 8191291225207982391364) (lf 26940786663461)) (node (lf 120410416455883) (lf 7822257256844736544822) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288167125515646877738) (lf 1117012562409111638) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433739) (lf 3375481) (lf 828750302432985110) (lf 1433739)) (node (lf 11745452199) (lf 125351037042712) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595533) (lf 8855491097756464660534) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792527724592) (lf 909815093914058784) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 84023517546408279781031942) (lf 131950455947304) (lf 7453367395972985421850) (lf 84023517546408279781031942)) (node (lf 12416639143) (lf 112162668757032) (lf 12416639143) (lf 12416639143)) (node (lf 122610245066907) (lf 112163071639616) (lf 122610245066907) (lf 122610245066907)) (node (lf 761917) (lf 6272613635771236352008) (lf 761917) (lf 761917))) (node (node (lf 53330676293663) (lf 119855827861576) (lf 828755801064947750) (lf 53330676293663)) (node (lf 5570617411) (lf 6863008545114027376684) (lf 5570617411) (lf 5570617411)) (node (lf 106993846205060452603936802) (lf 1035951066443415624) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3277089) (lf 7674512144379207122956) (lf 3277089) (lf 3277089)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 6493992585651732906004) (lf 40133852274697)) (node (lf 102815948431523) (lf 864785690750451736) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871749) (lf 8855301946572114755638) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194661) (lf 9150621008329054142554) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957257) (lf 3383707) (lf 7674593214670058078230) (lf 5435957257)) (node (lf 62125695672337) (lf 1080980466318344216) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839151171) (lf 981886979388538938) (lf 5839151171) (lf 5839151171)) (node (lf 974931) (lf 936856482887630916) (lf 974931) (lf 974931))) (node (node (lf 3959644179) (lf 1116987274916986924) (lf 7674593220167616217120) (lf 3959644179)) (node (lf 11585104750433446281258) (lf 1026926274868150312) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832853205) (lf 8412697187890150195264) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 828753600028393480) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 119860458774618) (lf 8781559997477323096102) (lf 1335331)) (node (lf 11953868501719538221060) (lf 8633913990591875072044) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13134604257418382180388) (lf 1026937276964044884) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195179) (lf 828747003226963980) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 6125039685380314759180) (lf 90117)) (node (lf 6644097059) (lf 131955086647408) (lf 882806693443436586) (lf 6644097059)) (node (lf 125908377182403) (lf 7822284272944942678060) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676901) (lf 125358016594006) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605864921497911300) (lf 3277151) (lf 6494001592850987663380) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 1026915279751708696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 981884780365283382) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 9150612004428334268512) (lf 15906726093) (lf 15906726093))) (node (node (lf 10805715085) (lf 9060401163) (lf 7305703369191469744150) (lf 10805715085)) (node (lf 91882494649641645491159056) (lf 1026940568519524376) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569923) (lf 1080966172667084858) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 5682227753418909384712) (lf 811091) (lf 811091))) (node (node (lf 120409073868947) (lf 954863185889493046) (lf 7231916398394055458848) (lf 120409073868947)) (node (lf 12550824091) (lf 116553870278696) (lf 12550824091) (lf 12550824091)) (node (lf 1008927827197329612) (lf 8634085138372831739968) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3547567) (lf 8191102041038283653128) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3522875) (lf 7453250294686092181516) (lf 1597573)) (node (lf 11611185315) (lf 136348770959446) (lf 7305793455477668479024) (lf 11611185315)) (node (lf 56630151012419) (lf 1080958476085690412) (lf 56630151012419) (lf 56630151012419)) (node (lf 15504007335) (lf 1117018065604640868) (lf 15504007335) (lf 15504007335))) (node (node (lf 1155085) (lf 3408231) (lf 891813891221798932) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 864793387331960856) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449747535) (lf 8265096208204882935862) (lf 7449747535) (lf 7449747535)) (node (lf 13503521126143666995246) (lf 891787501265010696) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5570224147) (lf 123154631229464) (lf 8781559988681230073878) (lf 5570224147)) (node (lf 3959840803) (lf 819749693805658152) (lf 3959840803) (lf 3959840803)) (node (lf 14295802005) (lf 1116994970223034426) (lf 14295802005) (lf 14295802005)) (node (lf 8121147479) (lf 6124985639985762959368) (lf 8121147479) (lf 8121147479))) (node (node (lf 4093911061) (lf 112162669420602) (lf 7674755349754201849888) (lf 4093911061)) (node (lf 1581215) (lf 981901273039798312) (lf 1581215) (lf 1581215)) (node (lf 14967070879) (lf 125358016593992) (lf 14967070879) (lf 14967070879)) (node (lf 3260687) (lf 936849886690279432) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 828744804740546580) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1117018061242564708) (lf 999907981276201030) (lf 88859811084653856798556166)) (node (lf 1477220814650114056) (lf 8855446056262632734764) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136355549855972) (lf 8412724220483030745172) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 385031) (lf 3457393) (lf 8781587009179482718228) (lf 385031)) (node (lf 1433647) (lf 1008911876090232856) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 8412724203990356328502) (lf 16040845519) (lf 16040845519)) (node (lf 16040911023) (lf 765696606900404250) (lf 16040911023) (lf 16040911023))) (node (node (lf 116558232961156) (lf 9328721960) (lf 7453232287984164061210) (lf 116558232961156)) (node (lf 101167016476820) (lf 954863182198259752) (lf 101167016476820) (lf 101167016476820)) (node (lf 2031840) (lf 112163071524928) (lf 2031840) (lf 2031840)) (node (lf 2040055) (lf 7305586267904576503816) (lf 2040055) (lf 2040055))) (node (node (lf 1319071) (lf 1026926277485690944) (lf 891813892295540772) (lf 1319071)) (node (lf 12953526449) (lf 1117012562409111592) (lf 12953526449) (lf 12953526449)) (node (lf 123709890896033) (lf 126450683002952) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195163) (lf 5534689831825006821388) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3375445) (lf 6125039689778361270292) (lf 73735)) (node (lf 1333088032240467976) (lf 116553870016536) (lf 8781587036667273412678) (lf 1333088032240467976)) (node (lf 129207314800843) (lf 8855274924974350483510) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411765419) (lf 1117018059967332438) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 3506553) (lf 6125057705276382412822) (lf 1433759)) (node (lf 1958063) (lf 116561923440664) (lf 1958063) (lf 1958063)) (node (lf 132506252353681) (lf 7822284280641524072506) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 101166210834470) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 819742003734659206) (lf 837764098019508268) (lf 8781559990880253329434) (lf 819742003734659206)) (node (lf 12282290327) (lf 1026922976333217832) (lf 12282290327) (lf 12282290327)) (node (lf 999920078253801626) (lf 954868679890862144) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2023663) (lf 7674566185375712411656) (lf 2023663) (lf 2023663))) (node (node (lf 53330676293657) (lf 125353386082376) (lf 882806693175001126) (lf 53330676293657)) (node (lf 14161584323) (lf 8264961094718503436332) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 1080989262411497544) (lf 15772475619) (lf 15772475619)) (node (lf 3211559) (lf 6272568601973985820684) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548871) (lf 3244337) (lf 7305631306099873546252) (lf 548871)) (node (lf 15235063971) (lf 1008922874092453972) (lf 1071957877793341482) (lf 15235063971)) (node (lf 125908377182341) (lf 8412580083304722071596) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 136353133035606) (lf 1892455) (lf 1892455))) (node (node (lf 79174032212100) (lf 3408225) (lf 7453232284685629177876) (lf 79174032212100)) (node (lf 1417261) (lf 1116987273641295896) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1053942375476953142) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 9150666047623862812768) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456905) (lf 94567328481304) (lf 909828289865531414) (lf 11879456905)) (node (lf 106114751766673) (lf 1035951066443415576) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308438262509879364) (lf 1080976073238118458) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023651) (lf 6272523563778688778248) (lf 2023651) (lf 2023651))) (node (node (lf 981886983751221386) (lf 1008906381149601846) (lf 882806692772347936) (lf 981886983751221386)) (node (lf 4362575931) (lf 125351037042728) (lf 4362575931) (lf 4362575931)) (node (lf 53332690001951) (lf 8634103152771341254720) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227913) (lf 7305676339897124077576) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3440961) (lf 7453277316283856453644) (lf 1204363)) (node (lf 15369347237) (lf 1053962168901124186) (lf 7453376415266868084784) (lf 15369347237)) (node (lf 98531217821735768226848774) (lf 1026932876770050092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781959) (lf 1117024662674407536) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743109) (lf 3359083) (lf 7453367392674450538516) (lf 95117487743109)) (node (lf 95119232770189) (lf 102260353220632) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 8855392018564662329398) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 666609718919331852) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161191059) (lf 128651921014808) (lf 6493974574551758274586) (lf 14161191059)) (node (lf 1466531) (lf 112161729118248) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 9150566947541339553850) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 7305577260705321746440) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164998020239933452) (lf 1008908580441292858) (lf 6494001601647080685604) (lf 10478164998020239933452)) (node (lf 1532079) (lf 1080980466318344232) (lf 1532079) (lf 1532079)) (node (lf 1585320401457348688) (lf 136353133035592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195157) (lf 7453367386077380771848) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 7674521155976508391444) (lf 4630814725)) (node (lf 127005875298467) (lf 1117019160754192486) (lf 1071967774337515594) (lf 127005875298467)) (node (lf 58829979639883) (lf 8855473077860397006892) (lf 58829979639883) (lf 58829979639883)) (node (lf 16644964580) (lf 9150593983432754987092) (lf 16644964580) (lf 16644964580))) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 828747003898052630) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1080969471201902616) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 9150593966940080570422) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 999883787524096026) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836387863) (lf 119856096297000) (lf 828759098794573850) (lf 47830836387863)) (node (lf 30239992635415) (lf 1026920777309929512) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961290) (lf 1008911876090298432) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 5903651732698609958920) (lf 1007675) (lf 1007675))) (node (node (lf 14966579355) (lf 1053947875249963072) (lf 7305793448880598712356) (lf 14966579355)) (node (lf 106115221553312) (lf 1080987063388209192) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913040483) (lf 1008926169741606984) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 6124985642184786214924) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3490133) (lf 7231844334202947633172) (lf 1122439)) (node (lf 32438613270563) (lf 125351036780568) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634058124478226456714) (lf 7822284278442500816950) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071986469458493610) (lf 1080992560946430038) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187857) (lf 3375485) (lf 7231862349700968775702) (lf 1187857)) (node (lf 35737416622121) (lf 128656551526424) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080987069898670224) (lf 8412580091001303466042) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16174948529) (lf 882802292242808880) (lf 16174948529) (lf 16174948529))) (node (node (lf 18143619751945) (lf 954857688331354156) (lf 7453223284083444187168) (lf 18143619751945)) (node (lf 12953526455) (lf 1116994970222805032) (lf 12953526455) (lf 12953526455)) (node (lf 6510321755) (lf 8634031095177303195712) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 6493992579054663139336) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454609) (lf 131950455947336) (lf 999900283486847014) (lf 123708011454609)) (node (lf 15235342531) (lf 7084387488397454164012) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 1117019159478976584) (lf 15772442787) (lf 15772442787)) (node (lf 3326247) (lf 7305586270103599759372) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 6272631652368769122316) (lf 286739)) (node (lf 12013887651) (lf 119855827861590) (lf 7674737340853250474026) (lf 12013887651)) (node (lf 1026937276495052932) (lf 112161729347628) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 1080983771027472474) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 3309923) (lf 7231889370199221420052) (lf 106507)) (node (lf 59926672416811) (lf 954863182198259736) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707800064226900869260) (lf 112162400550966) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 9150666049822886068324) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14027202705) (lf 9060286488) (lf 7305793441184017317910) (lf 14027202705)) (node (lf 864788446912544912) (lf 1053967664244621336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832804051) (lf 8634031091878768312378) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 7305541231908302716936) (lf 1859763) (lf 1859763))) (node (node (lf 4093911067) (lf 1053942377423388726) (lf 999900283084193824) (lf 4093911067)) (node (lf 532541) (lf 136347495497768) (lf 532541) (lf 532541)) (node (lf 12913153249393488019486) (lf 9150620994035402981440) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178765) (lf 7231916385199915925512) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7305793435686459179020) (lf 1597587)) (node (lf 30239321546787) (lf 1035951066443415563) (lf 8781560002974881234992) (lf 30239321546787)) (node (lf 126457193447558) (lf 1117004869317623852) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407143297191) (lf 1035944469373567060) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918813498284261508) (lf 3539307) (lf 7453376399873705295892) (lf 918813498284261508)) (node (lf 130304007577765) (lf 1035930175722176536) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 1053942375477067830) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090799) (lf 936830094205911060) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013756563) (lf 136348502523928) (lf 7453205266386399789082) (lf 12013756563)) (node (lf 12550824099) (lf 1026915279751708712) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672326) (lf 8855446063959214129210) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023655) (lf 8781316786604770230280) (lf 2023655) (lf 2023655))) (node (node (lf 2214846491) (lf 1053944576715079738) (lf 828755800930730020) (lf 2214846491)) (node (lf 864793395251757214) (lf 126450683002920) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15101321437) (lf 1026937269984591944) (lf 15101321437) (lf 15101321437)) (node (lf 3227927) (lf 7453376393276635529224) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 6272586620770541846548) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1117024658043895920) (lf 7674737355146901635140) (lf 1035927981061849222)) (node (lf 12175328519692063694858) (lf 9150666019036560490540) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61030076604459) (lf 9150639019429028773972) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 3506547) (lf 6051252714582900473878) (lf 1433745)) (node (lf 11879702695) (lf 5771952152) (lf 11879702695) (lf 11879702695)) (node (lf 12396716473473078771728) (lf 8634112154473037873206) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13577312605488510795824) (lf 891800695001890848) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84022336846697872777953286) (lf 126453166161960) (lf 936849887898239002) (lf 84022336846697872777953286)) (node (lf 1396180759362289686) (lf 1116992771199516712) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610379350171) (lf 1080969471201968192) (lf 122610379350171) (lf 122610379350171)) (node (lf 958557) (lf 7305604282303086018568) (lf 958557) (lf 958557))) (node (node (lf 1318945) (lf 116557292929096) (lf 8781559996377811468324) (lf 1318945)) (node (lf 5570601027) (lf 1080992560946429992) (lf 5570601027) (lf 5570601027)) (node (lf 6913024067) (lf 1080983764853276744) (lf 6913024067) (lf 6913024067)) (node (lf 3522845) (lf 7231790286609372577804) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3424599) (lf 8191075026037589147668) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 136347495235608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323595) (lf 8412580088802280210486) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194667) (lf 8634085152666482901082) (lf 7584194667) (lf 7584194667))) (node (node (lf 5435957261) (lf 3473789) (lf 7231871356900223533078) (lf 5435957261)) (node (lf 26941055115281) (lf 1026937269984591896) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107603027) (lf 112162668871738) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 114361558278224) (lf 958547) (lf 958547))) (node (node (lf 1261025489527668744) (lf 1053936880133685292) (lf 7231871362397781671968) (lf 1261025489527668744)) (node (lf 136352328261814) (lf 105558888153128) (lf 136352328261814) (lf 136352328261814)) (node (lf 794717) (lf 1080969471202082880) (lf 794717) (lf 794717)) (node (lf 3252619) (lf 7453223270889304653832) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453079184) (lf 116561923891284) (lf 8191237165519779430438) (lf 1008911880453079184)) (node (lf 1613893) (lf 8043618180232095678508) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382426148) (lf 116561923457108) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3457321) (lf 6125012663782550487052) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 828753600296828940) (lf 1106053)) (node (lf 55528357437477) (lf 126452897726550) (lf 882806693846089776) (lf 55528357437477)) (node (lf 56629748359235) (lf 1008900880974020652) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400238163494748198) (lf 1053965471798083680) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1155211) (lf 3457381) (lf 7305703368091958116372) (lf 1155211)) (node (lf 59926403964941) (lf 1026920777309929496) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 1053954475205410870) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 666607519896076296) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3422724115) (lf 9328836632) (lf 7674737329858134196246) (lf 3422724115)) (node (lf 1080969475564880016) (lf 1080990361923141656) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510330785941) (lf 1008908577555529786) (lf 121510330785941) (lf 121510330785941)) (node (lf 958565) (lf 5534689829625983565832) (lf 958565) (lf 958565))) (node (node (lf 6241345557) (lf 1116992772206690358) (lf 8191237162221244547104) (lf 6241345557)) (node (lf 12953510063) (lf 125358016593960) (lf 12953510063) (lf 12953510063)) (node (lf 123710025195679) (lf 116561923440712) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326221) (lf 8191147077034557440008) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3227973) (lf 8191264172823892541452) (lf 872488965)) (node (lf 30239724199971) (lf 1053967666459263076) (lf 999906881764573252) (lf 30239724199971)) (node (lf 40136939708425) (lf 1008900880974135340) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711999717) (lf 8265123246295321624660) (lf 16711999717) (lf 16711999717))) (node (node (lf 253969) (lf 3342703) (lf 7674755343157132083220) (lf 253969)) (node (lf 1062946280693907620) (lf 105557948629016) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 8412697182392592056374) (lf 14966972619) (lf 14966972619)) (node (lf 16040943847) (lf 101165137043478) (lf 16040943847) (lf 16040943847))) (node (node (lf 5704458261) (lf 102263909990440) (lf 828752501724708890) (lf 5704458261)) (node (lf 12013838485) (lf 837769590141796392) (lf 12013838485) (lf 12013838485)) (node (lf 16644833492) (lf 8855473085556978401338) (lf 16644833492) (lf 16644833492)) (node (lf 206716307161204) (lf 6124994647185017716744) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6375596059) (lf 1008911878707740736) (lf 7231916400593078714404) (lf 6375596059)) (node (lf 175926223011872) (lf 1008926169741606952) (lf 175926223011872) (lf 175926223011872)) (node (lf 15101321377) (lf 1117009263874179144) (lf 15101321377) (lf 15101321377)) (node (lf 3408153) (lf 7674755336560062316552) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 7453178241490100633620) (lf 11074183301)) (node (lf 22542605918217) (lf 102258474024984) (lf 8781587035567761784900) (lf 22542605918217)) (node (lf 129206509478091) (lf 8264979114614571089974) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245323) (lf 1026943867054456918) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695883) (lf 3408249) (lf 7231844335302459260950) (lf 1695883)) (node (lf 1433771) (lf 126450682888216) (lf 1433771) (lf 1433771)) (node (lf 132506252353743) (lf 9150639002936354357302) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194349) (lf 936836691275677728) (lf 16175194349) (lf 16175194349))) (node (node (lf 819742003734659206) (lf 131948911853579) (lf 7453376403172240179226) (lf 819742003734659206)) (node (lf 12416639127) (lf 954865381221548072) (lf 12416639127) (lf 12416639127)) (node (lf 122610245001371) (lf 981896881838440512) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020074998952721350716) (lf 828750301493461000) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 2214797329) (lf 119852807815179) (lf 7453250308979743342630) (lf 2214797329)) (node (lf 6644359235) (lf 7084369473998944649260) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 1053965465221333064) (lf 15504023779) (lf 15504023779)) (node (lf 3195173) (lf 8191020978444014092300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926016521) (lf 3440987) (lf 7305649324896429572116) (lf 40134926016521)) (node (lf 129204227498147) (lf 94562832187416) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 9150449851752004452406) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 9150639022727563657306) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288604689) (lf 9059893259) (lf 6494019608349008805910) (lf 3288604689)) (node (lf 62126769446953) (lf 125351037157400) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839151123) (lf 1008908577555415098) (lf 5839151123) (lf 5839151123)) (node (lf 974899) (lf 999906877268279364) (lf 974899) (lf 974899))) (node (node (lf 6107389979) (lf 837769595577647158) (lf 8191102054232423186464) (lf 6107389979)) (node (lf 11585104750433446281242) (lf 1053947873035026472) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14832853197) (lf 8855419045659984740416) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 7231871349203642138632) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 123158993657952) (lf 8191291208715307974694) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 8855274919476792344620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676963) (lf 1053958874728317012) (lf 15906676963) (lf 15906676963)) (node (lf 3244331) (lf 7231817308207136849932) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 6272613637970259607564) (lf 155653)) (node (lf 11208532131) (lf 136353133035527) (lf 891813892698193962) (lf 11208532131)) (node (lf 125908377247941) (lf 864785692227010604) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 126457528238166) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605869320014209030) (lf 3318163) (lf 828753600833699860) (lf 79791760605869320014209030)) (node (lf 8633913991695816810634) (lf 1035922479140667416) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724033677) (lf 1008906378532159542) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 8634112177562782056544) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456909) (lf 119856096296967) (lf 7453277321781414592534) (lf 11879456909)) (node (lf 106114751783085) (lf 1053962166686400536) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 1116994970222919738) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 5903588682303826657288) (lf 811059) (lf 811059))) (node (node (lf 837756402512576650) (lf 100064618528822) (lf 7305703374689027883040) (lf 837756402512576650)) (node (lf 12550758555) (lf 5771952168) (lf 12550758555) (lf 12550758555)) (node (lf 1826911) (lf 8855446067257749012544) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 6494019600652427411464) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204359) (lf 3350935) (lf 828759097855049740) (lf 1204359)) (node (lf 125905692565667) (lf 1008926172627337306) (lf 7453367408067613327408) (lf 125905692565667)) (node (lf 56630687883331) (lf 1116987273641525292) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577847527) (lf 1117019165116268646) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020038157) (lf 3424615) (lf 909828289731313684) (lf 3020038157)) (node (lf 90673421238059478307602444) (lf 102259413696536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302214727) (lf 8412670160794827784246) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 909801899371872264) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 125353386082328) (lf 6051252716781923729434) (lf 10134659219)) (node (lf 3959840787) (lf 837764092583575592) (lf 3959840787) (lf 3959840787)) (node (lf 121510330671253) (lf 8265123232001670463546) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 6493920521460625080328) (lf 8121147447) (lf 8121147447))) (node (node (lf 6241394709) (lf 954865384912748602) (lf 8191264183819008819232) (lf 6241394709)) (node (lf 12550856879) (lf 1008922871206674472) (lf 12550856879) (lf 12550856879)) (node (lf 1008928926708908190) (lf 126457528238152) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293455) (lf 999900281473581064) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 7231799298206673846292) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 1053968763756265483) (lf 1071965575314260038) (lf 88859811120682653817520134)) (node (lf 1477224663142137864) (lf 9150593961442522431532) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16108011748) (lf 8486511196778003169364) (lf 16108011748) (lf 16108011748))) (node (node (lf 385055) (lf 3482023) (lf 5903651740395191353366) (lf 385055)) (node (lf 3288719403) (lf 1026926274868150296) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 8486511180285328752694) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 101165405528090) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 13691314216) (lf 6494019610548032061466) (lf 1237015)) (node (lf 11946721428) (lf 100061329932328) (lf 11946721428) (lf 11946721428)) (node (lf 16644833492) (lf 954868679756546112) (lf 16644833492) (lf 16644833492)) (node (lf 2039993) (lf 7453160220494521352200) (lf 2039993) (lf 2039993))) (node (node (lf 14966595743) (lf 1035933474257109003) (lf 909828290805055524) (lf 14966595743)) (node (lf 12953526433) (lf 1026943867054456872) (lf 12953526433) (lf 12953526433)) (node (lf 15101206689) (lf 128649974693960) (lf 15101206689) (lf 15101206689)) (node (lf 3244315) (lf 5682263784414951669772) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3391829) (lf 6272613642368306118676) (lf 188423)) (node (lf 1333091880732491784) (lf 5771690008) (lf 8191291228506517274698) (lf 1333091880732491784)) (node (lf 129207314768067) (lf 9150422830154240180278) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207851638955) (lf 1053968763756265558) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 3539321) (lf 6272631657866327261206) (lf 1695903)) (node (lf 1450033) (lf 123158993305624) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670284) (lf 864793388808405050) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175177937) (lf 101166479269930) (lf 16175177937) (lf 16175177937))) (node (node (lf 18143619768341) (lf 94567060275244) (lf 6272631663363885400096) (lf 18143619768341)) (node (lf 16577388711) (lf 1035930175722176552) (lf 16577388711) (lf 16577388711)) (node (lf 990912328639266970) (lf 8043735284817523802176) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2023647) (lf 8191075019440519381000) (lf 2023647) (lf 2023647))) (node (node (lf 53330676293649) (lf 126452897726536) (lf 891813892429758502) (lf 53330676293649)) (node (lf 15235326147) (lf 8633895976193365557292) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1117018059967332424) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 6493929530858903093260) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 7453205258689818394636) (lf 155659)) (node (lf 11476983971) (lf 1035944469373550603) (lf 7305793452179133595690) (lf 11476983971)) (node (lf 1026937276964839618) (lf 8633941012189639344172) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029808365639) (lf 1026940575498928218) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9195012228) (lf 3440993) (lf 7674593213570546450452) (lf 9195012228)) (node (lf 26941055131685) (lf 864791188308672536) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1080963973643829302) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 9150621013826612281444) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940553) (lf 102258473893895) (lf 936849887629803542) (lf 14026940553)) (node (lf 132504104607917) (lf 1053965465221333016) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308438262509879316) (lf 1117004870257147962) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023635) (lf 6493884492663606050824) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 1008906381418037302) (lf 891813892027105312) (lf 8043618172539877081226)) (node (lf 4094124077) (lf 126450682888232) (lf 4094124077) (lf 4094124077)) (node (lf 52232909938719) (lf 9150611986836148224064) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260681) (lf 7453250292487068925960) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3473729) (lf 891813890684928012) (lf 1335435)) (node (lf 15369281669) (lf 1117012563684425818) (lf 7674737344151785357360) (lf 15369281669)) (node (lf 98531217821735768159698950) (lf 1035940076024807468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 981901273039814740) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 3391851) (lf 7674728321559367811092) (lf 112711552868493)) (node (lf 130303739125925) (lf 981886979388424216) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 9150539923744552026166) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 891789699885613068) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403111059) (lf 128652189450264) (lf 828750302701420570) (lf 10403111059)) (node (lf 1466515) (lf 954857684640038952) (lf 1466515) (lf 1466515)) (node (lf 65427317907527) (lf 8412724206189379584058) (lf 65427317907527) (lf 65427317907527)) (node (lf 2040055) (lf 7453151213295266594824) (lf 2040055) (lf 2040055))) (node (node (lf 10478164998019837231116) (lf 1026922978950807610) (lf 828753601907441700) (lf 10478164998019837231116)) (node (lf 1532063) (lf 1117009263874179112) (lf 1532063) (lf 1532063)) (node (lf 1585320401457348640) (lf 116554004594760) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227925) (lf 7674728314962298044424) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 8191029990041315360788) (lf 9463472261)) (node (lf 127005875364007) (lf 1080992562489983082) (lf 999913478834339920) (lf 127005875364007)) (node (lf 58829979607107) (lf 9150620983040286703660) (lf 58829979607107) (lf 58829979607107)) (node (lf 1925227) (lf 9150611997831264501844) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 3391859) (lf 7231817313704694988822) (lf 1187979)) (node (lf 7449468971) (lf 1116998268757737496) (lf 7449468971) (lf 7449468971)) (node (lf 62127843385361) (lf 8634103147273783115830) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722499121) (lf 792721503199559712) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 47832447000599) (lf 123154362794024) (lf 7453277323980437848090) (lf 47832447000599)) (node (lf 65424633159703) (lf 1035927976698888232) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 1026926274868215872) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007725) (lf 6051225685288554807304) (lf 1007725) (lf 1007725))) (node (node (lf 1302679) (lf 1116998269764829248) (lf 7674737337554715590692) (lf 1302679)) (node (lf 1597507) (lf 1117015860944044072) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1026940568519524424) (lf 7181475939) (lf 7181475939)) (node (lf 3391773) (lf 6272559594774731063308) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3539285) (lf 7305631310497920057364) (lf 1237127)) (node (lf 58827831877675) (lf 126450682626072) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 864791189785149494) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1062978719843958954) (lf 1117024657037197398) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1140957193) (lf 3391869) (lf 7453223278585886048278) (lf 1140957193)) (node (lf 62125695688745) (lf 131955086458904) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898653840) (lf 8633941019886220738618) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367919390896) (lf 108864000188486) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1261025489527685140) (lf 94567328825388) (lf 7674584212968361459744) (lf 1261025489527685140)) (node (lf 16711622839) (lf 105557948629032) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 9150539929242110165056) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 828752500516749320) (lf 3187075) (lf 3187075))) (node (node (lf 105563922088080) (lf 131950724382792) (lf 1071957877524906022) (lf 105563922088080)) (node (lf 14161633475) (lf 837764093523214380) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 1080992560946430024) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375401) (lf 7453160222693544607756) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 548883) (lf 3506487) (lf 828752500785184780) (lf 548883)) (node (lf 15235113123) (lf 119856096297046) (lf 7674755355251759988778) (lf 15235113123)) (node (lf 1026937276964839556) (lf 954857684640268332) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 65427854647335) (lf 1117012568046501978) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 221195) (lf 3375461) (lf 7453250299084138692628) (lf 221195)) (node (lf 33538124898341) (lf 100061329932312) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132620) (lf 1008918478931623990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 9150639029324633423974) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252833928) (lf 13691314200) (lf 7674728322658879438870) (lf 7674638256168252833928)) (node (lf 1080969475564880044) (lf 1080989262411497496) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916741) (lf 8855392020763685584954) (lf 14295916741) (lf 14295916741)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 6241394715) (lf 1053942377691824182) (lf 1071957877122252832) (lf 6241394715)) (node (lf 499757) (lf 116561923440680) (lf 499757) (lf 499757)) (node (lf 12913148743045081579550) (lf 8855491103254022799424) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195149) (lf 7305703361494888349704) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3457347) (lf 7453367388276404027404) (lf 1597603)) (node (lf 56627600613411) (lf 1053965467436007520) (lf 891820490707484740) (lf 56627600613411)) (node (lf 126457663250566) (lf 8043735273822407524396) (lf 126457663250566) (lf 126457663250566)) (node (lf 135805189808295) (lf 1053958868151484500) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046280383705464964) (lf 3162479) (lf 7674737328758622568468) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 1053944574500093976) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 1080963973643943990) (lf 14966989007) (lf 14966989007)) (node (lf 16175194343) (lf 936830094608564244) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 136348770959384) (lf 7674566195271317061658) (lf 14161240211)) (node (lf 12550824083) (lf 1053936877918584872) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672278) (lf 9150593969139103825978) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023607) (lf 5682272789415183171592) (lf 2023607) (lf 2023607))) (node (node (lf 2214846487) (lf 1080966174479351866) (lf 7231889378995314442276) (lf 2214846487)) (node (lf 1581121) (lf 128649974693928) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 1035944469373550664) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 7674737322161552801800) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 828747003763834900) (lf 10000375941)) (node (lf 1035927981531652230) (lf 1117024658312331376) (lf 8191246189211708604484) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 7084387493895012302902) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609034) (lf 9150666041026793046100) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695889) (lf 3539315) (lf 6125039690877872898070) (lf 1695889)) (node (lf 1450159) (lf 119852807815192) (lf 1450159) (lf 1450159)) (node (lf 101553901350691461298454544) (lf 8855473083357955145782) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 891800695404544032) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517438318590189256710) (lf 128652189450280) (lf 999900282681540634) (lf 84023517438318590189256710)) (node (lf 1396180759362191382) (lf 864793387331960872) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 121510733373595) (lf 1116998268757803072) (lf 121510733373595) (lf 121510733373595)) (node (lf 893021) (lf 7453178234893030866952) (lf 893021) (lf 893021))) (node (node (lf 2214846489) (lf 9060401224) (lf 8191291207615796346916) (lf 2214846489)) (node (lf 6644342851) (lf 1117021358502264872) (lf 6644342851) (lf 6644342851)) (node (lf 6913024035) (lf 1117012562409111624) (lf 6913024035) (lf 6913024035)) (node (lf 3178785) (lf 7305577262904345001996) (lf 3178785) (lf 3178785)))) (node (node (node (lf 40133852209157) (lf 3490135) (lf 6125057704176870785044) (lf 40133852209157)) (node (lf 90068884532267569981440010) (lf 819749693805658136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 8486367065097252634678) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742821) (lf 9150593986731289870426) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731785) (lf 3506557) (lf 7305658333195195957270) (lf 2214731785)) (node (lf 62125695672361) (lf 1035944469373550616) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933443) (lf 954865381221662778) (lf 5704933443) (lf 5704933443)) (node (lf 1007735) (lf 114361558327376) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 1080958477897957420) (lf 7305658338692754096160) (lf 1269787)) (node (lf 1531963) (lf 981890277923356712) (lf 1531963) (lf 1531963)) (node (lf 761941) (lf 1116998268757917760) (lf 761941) (lf 761941)) (node (lf 3260675) (lf 6272640657369000624136) (lf 3260675) (lf 3260675))) (node (node (lf 1008911880453079184) (lf 13691314262) (lf 7674737338654227218470) (lf 1008911880453079184)) (node (lf 55531042054213) (lf 8264979109117012951084) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604253569890156580) (lf 981901280690258004) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522857) (lf 6272586616372495335436) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 7305658327697637818380) (lf 1138821)) (node (lf 10773096719422698307588) (lf 128652189450326) (lf 891813893100847152) (lf 10773096719422698307588)) (node (lf 47834058006599) (lf 1026915279751938092) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012120989734) (lf 1117015866581385312) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1269899) (lf 3506533) (lf 7453277320681902964756) (lf 1269899)) (node (lf 33538393350181) (lf 1053942375476805656) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465227) (lf 1080976072969682998) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897071) (lf 738665113934135304) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570207763) (lf 119855827861528) (lf 8191246163922941165590) (lf 5570207763)) (node (lf 1080969475564863632) (lf 1080992560946429976) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 117112149942421) (lf 1026922976333447226) (lf 117112149942421) (lf 117112149942421)) (node (lf 958549) (lf 5682263782215928414216) (lf 958549) (lf 958549))) (node (node (lf 4093861901) (lf 1116992772475125814) (lf 7453376406470775062560) (lf 4093861901)) (node (lf 12953510047) (lf 131955086458920) (lf 12953510047) (lf 12953510047)) (node (lf 15101321423) (lf 13690912840) (lf 15101321423) (lf 15101321423)) (node (lf 3162383) (lf 882806691161735176) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 8781559983183671934988) (lf 1409359877)) (node (lf 56628540137507) (lf 1080989263955099748) (lf 1071964475802632260) (lf 56628540137507)) (node (lf 44535120453641) (lf 1035922479141011500) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712081639) (lf 8634058127770183745620) (lf 16712081639) (lf 16712081639))) (node (node (lf 385041) (lf 3375473) (lf 8191264177221939052564) (lf 385041)) (node (lf 1062946280693907596) (lf 112163071459352) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 8634058111277509328950) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 101165137092630) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981044251920580612) (lf 105562444922920) (lf 7453223280784909303834) (lf 10182981044251920580612)) (node (lf 12416491669) (lf 864791188308672552) (lf 12416491669) (lf 12416491669)) (node (lf 1835220) (lf 9150620990736868098106) (lf 1835220) (lf 1835220)) (node (lf 206716307161204) (lf 6493929528659879837704) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6375596055) (lf 1008911878976176192) (lf 7453277329477995986980) (lf 6375596055)) (node (lf 1441187618913386528) (lf 1026940568519524392) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025113761) (lf 119852807929928) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424537) (lf 8191264170624869285896) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 7674539170375017906196) (lf 13221666949)) (node (lf 26940786663433) (lf 105557411561496) (lf 7674755370644922777670) (lf 26940786663433)) (node (lf 120410282221763) (lf 8412553067204515938358) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407546245291) (lf 1035951066443415638) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1302663) (lf 3424633) (lf 7305631311597431685142) (lf 1302663)) (node (lf 16040452267) (lf 128649974579224) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 9150666024534118629430) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 792724801734443046) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86871553228934) (lf 131950724382760) (lf 7674737332057157451802) (lf 86871553228934)) (node (lf 101717107859607) (lf 102260353220648) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1026932878112227392) (lf 120410684874907) (lf 120410684874907)) (node (lf 1941725) (lf 7231844327605877866504) (lf 1941725) (lf 1941725))) (node (node (lf 4362346521) (lf 119856096297032) (lf 828759099599880230) (lf 4362346521)) (node (lf 97322144410151951708749891) (lf 819749695013699628) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772459235) (lf 1080987063388209224) (lf 15772459235) (lf 15772459235)) (node (lf 3227941) (lf 8781316788803793485836) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926082057) (lf 3473755) (lf 7453223277486374420500) (lf 40134926082057)) (node (lf 129205167038635) (lf 112161729118232) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849485) (lf 112162400436278) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 9150666044325327929434) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 9060024331) (lf 828755799991205910) (lf 5436088337)) (node (lf 62125695639569) (lf 126450683002904) (lf 62125695639569) (lf 62125695639569)) (node (lf 14698586323) (lf 1026922976333332538) (lf 14698586323) (lf 14698586323)) (node (lf 1007715) (lf 999906877670932548) (lf 1007715) (lf 1007715))) (node (node (lf 32437673615379) (lf 864791193341919286) (lf 7305676353091263610912) (lf 32437673615379)) (node (lf 11585104750433446215706) (lf 1080969471201902632) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101305045) (lf 9150566950839874437184) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 7305658325498614562824) (lf 3449251) (lf 3449251))) (node (node (lf 2885984291) (lf 125358016913508) (lf 828759099868315690) (lf 2885984291)) (node (lf 11953940565910847266820) (lf 9150422824656682041388) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15369789637) (lf 1080980472492589140) (lf 15369789637) (lf 15369789637)) (node (lf 3260715) (lf 7305604284502109274124) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 828750301761896460) (lf 286725)) (node (lf 11476967587) (lf 136353133191288) (lf 909828291207708714) (lf 11476967587)) (node (lf 117111747289221) (lf 8043645201829859950636) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497435301) (lf 128656551526486) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 79174032212100) (lf 3342687) (lf 7231871355800711905300) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 1053936877918584856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301325) (lf 1026920777310076982) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177957) (lf 9150621011627589025888) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 123154362793995) (lf 882806692101259286) (lf 14026940557)) (node (lf 132503030849709) (lf 1080983764853276696) (lf 132503030849709) (lf 132503030849709)) (node (lf 981901281160872082) (lf 1008918479200059450) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 679987) (lf 6051162634893771505672) (lf 679987) (lf 679987))) (node (node (lf 981871590588432522) (lf 100064886964278) (lf 7453277327278972731424) (lf 981871590588432522)) (node (lf 102816351084699) (lf 119852807815208) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 9150593972437638709312) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 828755799051681800) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3375425) (lf 7231916387398939181068) (lf 1335431)) (node (lf 15369281699) (lf 1026940571136852058) (lf 7674728336952530599984) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 954875282731991084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 1080992567120494698) (lf 16040911047) (lf 16040911047))) (node (node (lf 3020005381) (lf 3457383) (lf 936849887495585812) (lf 3020005381)) (node (lf 97318390292645) (lf 112162668757016) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8486457137089800208438) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143666798638) (lf 909801899774525448) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10403094675) (lf 126452897726488) (lf 6125039693076896153626) (lf 10403094675)) (node (lf 1499315) (lf 864785690750451752) (lf 1499315) (lf 1499315)) (node (lf 990909030104334484) (lf 8634058113476532584506) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798679) (lf 828743704423596040) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241394701) (lf 102263910219834) (lf 8781559994178788212768) (lf 6241394701)) (node (lf 12550856863) (lf 1026937269984591912) (lf 12550856863) (lf 12550856863)) (node (lf 1843297) (lf 128656551526472) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 1071957875511640072) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 7305586274501646270484) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 1053968765970890854) (lf 936859785516154954) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 8634103141776224976940) (lf 1663051) (lf 1663051)) (node (lf 16644882660) (lf 8634085149367948017748) (lf 16644882660) (lf 16644882660))) (node (node (lf 647199) (lf 3506545) (lf 6051225692985136201750) (lf 647199)) (node (lf 3288719399) (lf 1035933474257109016) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434569) (lf 8634085132875273601078) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 909811794976522266) (lf 1974385) (lf 1974385))) (node (node (lf 30238247673875) (lf 13691346984) (lf 828755800259641370) (lf 30238247673875)) (node (lf 12349374612) (lf 981884780365135912) (lf 12349374612) (lf 12349374612)) (node (lf 1794139) (lf 105558888218688) (lf 1794139) (lf 1794139)) (node (lf 1007723) (lf 7674521149379438624776) (lf 1007723) (lf 1007723))) (node (node (lf 10671579287) (lf 1053947873035026439) (lf 936849888569327652) (lf 10671579287)) (node (lf 12953460897) (lf 1035951066443415592) (lf 12953460897) (lf 12953460897)) (node (lf 1013431976714698912) (lf 131948912230472) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277083) (lf 5903624713299868942348) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3424597) (lf 6493974571253223391252) (lf 319495)) (node (lf 1400875) (lf 119852807553048) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 864791188845625398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071986469458690250) (lf 1080990361923141718) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695919) (lf 3187075) (lf 6493992586751244533782) (lf 1695919)) (node (lf 26941189365801) (lf 125358016593944) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008921229322190992) (lf 8043645209526441345082) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16175177905) (lf 101166881873968) (lf 16175177905) (lf 16175177905))) (node (node (lf 13745439023113) (lf 94567328710700) (lf 828752502127362080) (lf 13745439023113)) (node (lf 16577388695) (lf 1053944574500093992) (lf 16577388695) (lf 16577388695)) (node (lf 999919527894007962) (lf 8265096213702441074752) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1958111) (lf 6125057697579801018376) (lf 1958111) (lf 1958111))) (node (node (lf 87046201075363972919787536) (lf 128651921014856) (lf 909828290939273254) (lf 87046201075363972919787536)) (node (lf 13624729795) (lf 8855256905078282829868) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 1053968763756265544) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 828744804203675660) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 7674566187574735667212) (lf 286731)) (node (lf 12013854883) (lf 1053958870366240852) (lf 7453367404769078444074) (lf 12013854883)) (node (lf 954875284410613892) (lf 8855301941074556616748) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808365607) (lf 1035947774753685594) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 9664798854) (lf 3490145) (lf 8191102047635353419796) (lf 9664798854)) (node (lf 33538393350187) (lf 100060390408216) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898132676) (lf 1116992771199664182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 8855491123045232099428) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 102258473893899) (lf 999900282413105174) (lf 11879587985)) (node (lf 132503030833297) (lf 1080987063388209176) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726246480931749908) (lf 954865381355978810) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023603) (lf 828739306377019400) (lf 2023603) (lf 2023603))) (node (node (lf 2214813717) (lf 1026920779927552054) (lf 909828290536620064) (lf 2214813717)) (node (lf 499771) (lf 128649974579240) (lf 499771) (lf 499771)) (node (lf 105784551419033653416149022) (lf 8634112159970596012096) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293449) (lf 8191120055436793167880) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3506497) (lf 909828289194442764) (lf 1597579)) (node (lf 1026915284114751620) (lf 1026943869671735392) (lf 7674755358550294872112) (lf 1026915284114751620)) (node (lf 113263053914246) (lf 1053954474534322220) (lf 113263053914246) (lf 113263053914246)) (node (lf 15503777959) (lf 1008922871206690900) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3441003) (lf 8191237155624174780436) (lf 112711552835717)) (node (lf 130303739125901) (lf 1008908577555300376) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 1026920777310191670) (lf 7449862223) (lf 7449862223)) (node (lf 16175194347) (lf 891789700288266252) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 131950455947288) (lf 7231844337501482516506) (lf 12013723795)) (node (lf 12282388643) (lf 94563771711528) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 8486511182484352008250) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 7674512142180183867400) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164998020239884300) (lf 1035930175722176523) (lf 7453232293481722200100) (lf 10478164998020239884300)) (node (lf 1499311) (lf 123151745466408) (lf 1499311) (lf 1499311)) (node (lf 12986944728738600452128) (lf 981901273039798344) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162391) (lf 8191237149027105013768) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 5903651739295679725588) (lf 10000343173)) (node (lf 819750800901554310) (lf 1080992562758418538) (lf 1071971072872398928) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 8855491092258906521644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 59930565173323) (lf 9150621005030519259220) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1187975) (lf 3424627) (lf 7453178242589612261398) (lf 1187975)) (node (lf 7449468967) (lf 13690798104) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 8855464076158700388406) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1657386792662171728) (lf 101165808132128) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 47830836371475) (lf 123154631229480) (lf 882806692369694746) (lf 47830836371475)) (node (lf 1396146124410372118) (lf 1053942375476805672) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 104576584816600607743361050) (lf 1035933474257174592) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007709) (lf 6272586614173472079880) (lf 1007709) (lf 1007709))) (node (node (lf 14966579351) (lf 13691314248) (lf 7674755351953225105444) (lf 14966579351)) (node (lf 4765294659) (lf 1117018059967332392) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 1035947767908483144) (lf 6778806307) (lf 6778806307)) (node (lf 3440925) (lf 6493920523659648335884) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1368199) (lf 3359063) (lf 7453205263087864905748) (lf 1368199)) (node (lf 58827831894059) (lf 128649974317080) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 8043645207327418089526) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071985919098699946) (lf 8412724223781565628506) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731789) (lf 3416479) (lf 7674584207470803320854) (lf 2214731789)) (node (lf 62126769446959) (lf 136353133035544) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 8855301948771138011194) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 111063023394890) (lf 974965) (lf 974965))) (node (node (lf 1261021641035644936) (lf 981879286095626284) (lf 6272640670563140157472) (lf 1261021641035644936)) (node (lf 136902151184567) (lf 112163071459368) (lf 136902151184567) (lf 136902151184567)) (node (lf 761947) (lf 1008911876090413120) (lf 761947) (lf 761947)) (node (lf 3195139) (lf 7231862342004387381256) (lf 3195139) (lf 3195139))) (node (node (lf 123156108132496) (lf 136348502523976) (lf 7305793449980110340134) (lf 123156108132496)) (node (lf 15235375299) (lf 918836590108164140) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1117021358502264904) (lf 1876069) (lf 1876069)) (node (lf 3408169) (lf 7674521151578461880332) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 7453223273088327909388) (lf 548899)) (node (lf 8338730055520019054755) (lf 123154362794070) (lf 8191264189316566958122) (lf 8338730055520019054755)) (node (lf 1630279) (lf 94563771940908) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 1026943874033811552) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 352267) (lf 3391845) (lf 828759098391920660) (lf 352267)) (node (lf 24741897609229) (lf 981884780365135896) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1026932877441138742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 9150666053121420951658) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 13691346968) (lf 8191237156723686408214) (lf 1204243)) (node (lf 1080961229026328720) (lf 1117018059967332376) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916693) (lf 9150539925943575281722) (lf 14295916693) (lf 14295916693)) (node (lf 135255098540210) (lf 7674476113383164837896) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1812111373) (lf 1080963975187660854) (lf 7305793446681575456800) (lf 1812111373)) (node (lf 12953542839) (lf 13690912808) (lf 12953542839) (lf 12953542839)) (node (lf 123710025195727) (lf 9150639008433912496192) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244301) (lf 7453277314084833198088) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7674737324360576057356) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 1117015862219309152) (lf 909834889216999492) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 8265096202707324796972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 1080980466318360660) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891648401546) (lf 3285391) (lf 8191246162823429537812) (lf 918828891648401546)) (node (lf 130303739076749) (lf 1080966172666970136) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1116992771199778870) (lf 16040730831) (lf 16040730831)) (node (lf 16175194319) (lf 720658411603361814) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 100064618266664) (lf 6272631660065350516762) (lf 7748434236364146507923)) (node (lf 12416606373) (lf 1080958476085461032) (lf 12416606373) (lf 12416606373)) (node (lf 12618104419007622332438) (lf 9150611983537613340730) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781943) (lf 5903633718300100444168) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375612447) (lf 1116994971498381370) (lf 7453250307880231714852) (lf 6375612447)) (node (lf 35738221944865) (lf 131948912230440) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025212065) (lf 1053958868151468104) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293463) (lf 8191246156226359771144) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 7231817312605183361044) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 94560953106456) (lf 8781541999571487998020) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 837769591081353270) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261609002) (lf 1080983764853276758) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302667) (lf 3252619) (lf 6272613643467817746454) (lf 1302667)) (node (lf 16040468655) (lf 123151745351704) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 9150620988537844842550) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792661942320) (lf 909815093511405600) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517546408279848181766) (lf 131948911853575) (lf 7305793443383040573466) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 102259413696552) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 954875284074168384) (lf 122610245066955) (lf 122610245066955)) (node (lf 892989) (lf 7674539163777948139528) (lf 892989) (lf 892989))) (node (node (lf 4362346527) (lf 119852807815175) (lf 6494019617145101828134) (lf 4362346527)) (node (lf 5033746499) (lf 1117024657037197352) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 1026943867054456904) (lf 7181459523) (lf 7181459523)) (node (lf 3244321) (lf 7453151215494289850380) (lf 3244321) (lf 3244321)))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 6272631656766815633428) (lf 22541666230281)) (node (lf 129204361732267) (lf 837764092583575576) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849541) (lf 8633941017687197483062) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742765) (lf 9150612001129799385178) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473609) (lf 3539325) (lf 7453232285785140805654) (lf 3288473609)) (node (lf 62126769446957) (lf 1053958868151468056) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 102260353335354) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 130854232694894) (lf 974947) (lf 974947))) (node (node (lf 3959676955) (lf 1116987273641295879) (lf 7453232291282698944544) (lf 3959676955)) (node (lf 32439015923739) (lf 1008911876090232872) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 8265123235300205346880) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 6494001586253917896712) (lf 3293443) (lf 3293443))) (node (node (lf 123158188531856) (lf 13691347030) (lf 7674755353052736733222) (lf 123158188531856)) (node (lf 55531042021381) (lf 8486340038001930223660) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076771388835266596) (lf 1008922878454530132) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162411) (lf 6493947545257412608012) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 7453232280287582666764) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 131950455947350) (lf 909828291610361904) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 1035922479140896812) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911075) (lf 1053967670821339236) (lf 16040911075) (lf 16040911075))) (node (node (lf 1400971) (lf 3539301) (lf 7674638249566820237332) (lf 1400971)) (node (lf 26941055082509) (lf 1080963973643681816) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1117004869988712502) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 101164197519368) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812127763) (lf 119856096296984) (lf 7674755344256643710998) (lf 1812127763)) (node (lf 1466419) (lf 1117021358502264856) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 1035930175722405946) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 5903624711100845686792) (lf 2023543) (lf 2023543))) (node (node (lf 6241345549) (lf 102263641669690) (lf 7674737335355692335136) (lf 6241345549)) (node (lf 1581239) (lf 136353133035560) (lf 1581239) (lf 1581239)) (node (lf 15101321375) (lf 119860458373192) (lf 15101321375) (lf 15101321375)) (node (lf 3211535) (lf 891813890416492552) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 5682272796012252938260) (lf 2483101701)) (node (lf 56628540203047) (lf 1080989264223535204) (lf 909835988728627270) (lf 56628540203047)) (node (lf 44535120437257) (lf 1116987273641639980) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712081637) (lf 8855419056655101018196) (lf 16712081637) (lf 16712081637))) (node (node (lf 253963) (lf 3408241) (lf 8781559987581718446100) (lf 253963)) (node (lf 1062944631225090188) (lf 954868679756480536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972615) (lf 8855419040162426601526) (lf 14966972615) (lf 14966972615)) (node (lf 16040943791) (lf 882787998188994582) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408787) (lf 9060286504) (lf 6272640667264605274138) (lf 14295408787)) (node (lf 12349489316) (lf 100060390408232) (lf 12349489316) (lf 12349489316)) (node (lf 16644833492) (lf 9150639005135377612858) (lf 16644833492) (lf 16644833492)) (node (lf 206716307161204) (lf 828744803935240200) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805829787) (lf 1026926274868150279) (lf 7674638258362913259556) (lf 10805829787)) (node (lf 175926222913568) (lf 1053962166686400552) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101305041) (lf 123151745466440) (lf 15101305041) (lf 15101305041)) (node (lf 3490073) (lf 8781559980984648679432) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3293521) (lf 8191048004439824875540) (lf 13221798021)) (node (lf 26940786647049) (lf 4832165912) (lf 8191264204709729747014) (lf 26940786647049)) (node (lf 129206375243971) (lf 8486340043499488362550) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 1053965465221333078) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 3449251) (lf 7453205264187376533526) (lf 1433735)) (node (lf 1433767) (lf 131948912115736) (lf 1433767) (lf 1433767)) (node (lf 123709085556881) (lf 864793387868880954) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194321) (lf 792724802137096230) (lf 16175194321) (lf 16175194321))) (node (node (lf 100065692762246) (lf 136348770959400) (lf 7674755346455666966554) (lf 100065692762246)) (node (lf 12282388647) (lf 981886979388424232) (lf 12282388647) (lf 12282388647)) (node (lf 999920078253867210) (lf 1053954475876499520) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1933532) (lf 7305631303900850290696) (lf 1933532) (lf 1933532))) (node (node (lf 6509830169) (lf 123154362794056) (lf 7453277330577507614758) (lf 6509830169)) (node (lf 13356277955) (lf 918834391084875820) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 1035953265466703944) (lf 15369789635) (lf 15369789635)) (node (lf 3309861) (lf 5903633720499123699724) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 7674584206371291693076) (lf 79790579942186610048679940)) (node (lf 129205167022243) (lf 94563771711512) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886871693) (lf 954863182198407222) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177963) (lf 8486529217773582450784) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436219409) (lf 100064886702087) (lf 7453250300183650320406) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 128649974693912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 1035930175722291258) (lf 14295916739) (lf 14295916739)) (node (lf 1007699) (lf 5460866824533992112136) (lf 1007699) (lf 1007699))) (node (node (lf 50031738740763) (lf 100064618414134) (lf 7453250305681208459296) (lf 50031738740763)) (node (lf 94905178115550791936065562) (lf 1116998268757737512) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305037) (lf 8412724209487914467392) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 7453232278088559411208) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 126457528238091) (lf 7305703380186586021930) (lf 2886000675)) (node (lf 117111747289283) (lf 864785691287486508) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789605) (lf 1117009269511618644) (lf 15369789605) (lf 15369789605)) (node (lf 3309867) (lf 7453178237092054122508) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p39927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c829e4c11327894f1e420885191d221429e2c09f05a203a2235c0a108d54f0e18780e8a693032c9a4815488db028423653c180de0b4c07453bf887e133a9dec0d506354eee01d80a8a7731e2c3fd52cb84ba0c0c9659320a76b127403183d727694ede03193b5887a10a23d0c7a101954ece42c84d08f431e843c580828f4f1e9c06553b180c605a40aa53af8ca611529c7c5a9271d4eb63c5885c8ee7018c3b953ab8f3a032a9d4d3250485233647788cd0e114e9e375831aa74b018c12d803f00fd4e8e3c5880aa74305a407a825d058e1fa29a9c5a909a94cbe1da831a8fd3018c9a988850fd209040098007265d4d4e031878f0f6e4d4a9a3d347048d4e7e3758316a73b0a2c18953338032032c999876ea73704941a047ff910a1ffa9ccc06d039e057241dc8d710754e5e3709296a72b04940ad4849904a21229c9c3c30dc20c6a9a1d34301954e463cf80caa52b032c94a84cea71f032c26a9295a52a1e729c6d38307814cf6102933ca7171e2c3cb53898ad613dc2c3854ca62b01bc98a4271812e09c297fc39105e20f023f8d2ff0fe1206e477881a8ffb22dc3fe538790c220943cd5385820a0ac41895361813604141589360a707237441547798ef221829c0c21906891cf639e937f8eb6236c47788ec8fe723143f947818f0221aa98ac2d326294df627685ac90f323bc43c482785f60ee240cc81911f2209a46ec8df11b91e963d280caa59304e41a0486591de21923fbc7f725920bfa3c2c3b90f0a20629bdc10326314de625b80e88fc304043f0415b80da07341ad815aa6ef0f1408481eca6eb09cc06593330ff14dce47387f6a6e30144046536f83fe184c12447e591ae1f923c5c8d70f154d96033825d26c94db603280cb269205629b5c8f910314da608893678b8a07d29a7c7f9269e0c029b2c03d00fd1e564748794a6c74c7418052838e121d6c94188caa6c3015c0585357812e019c0ff935704e61f8c9afc8e90ff14d1e9a387e4a6bb019c9ab53438f3a239c3c947e181360134058477b90921de6065877b0f4d1db63f087e90eda1de43c388472685210e3d080ca8ee7032c3ce87a10eda1dcc3c3884326874d0c041535b91ae210a9acc7e9110a211a9abc1ff048534ee1368d3aa6ab0f5c297842ca6a701fc0028152a6a3014494c534f91d22022043c04f010d4d36050934b896203a29a2d34501951ece46b87b2a6931ecc9a3c8d70f414d163d192c302a520363bc880ca6870024214531981364c623d7c8e70f5d4d06032803f01ea05a499fc07f2637032c98d8786a67b0b7c0378359049d4cee45b87c6a6730d6419f532ba6561f8299bc1b902a54cd647387e08f8723a43e1483f91ce20fa999c8e90f3d062604e8188a663034418947e7824a056a3dac7b5116e1f9a997c15300fe4cb63d7932b91ce1e1a3d5c8e90f554c8e04f9322a56f028495b53298ef21fa2993c04d010d22b647788aca64b1fa406587790f494c8e16d8284831b02740c6532183fe09020c6c12d03194c7e17f931d8196201c98dc8e70f394c6602a80b0a62f01bc16f9315840a093a989c06f05be081412848c38da21dfe3bf88c2a517014c9454817813a06323c1c783102d084610782110e2d1e063c088e2a62315cc0ef85ac904f209c1dd530f8e421cea986c17b03514bc697888188efb23743be882b07714c2e39384210a654c0619383408b5f1d6c2d7930111d94c264478781105e0eea983c20b006d1e163c28826a60b16b438e84f1111a219c2865303904e203e47c880ea60323bc44552ff8efa20aa97ec57b0ebd4bee0a68352a5f308e41a848cf919e1c2297bc4e10dd94bd63e7886791be219a3dfc7810f7d4bce43f8891104121de47c8876a5e323e446c52ef8a9a4bb6384887b11be233a975c53325d3218c437c8f910dd4b96972871686130c4418480e8a5cf1b6c3af52e5806200cc2f652e3842a0b7414152e18e56053429a52df85b60a0296ec5810d1a101424752db8d0615ec230848e89db237446f888c89cb139406a84eca5b31c74278850aa5af007c019840ea5ab0e24969c09f040e0b6c14152cf8afa4b3a046c06b01194b462bf92cf838607ba949c3e725254b3605084b907ce11b2965c7e12593239c40352c781aa03940f7442f80e210ba044c10901114b1642292c3916e1ed2218c431258318843158716a57f0ca419f52bd81b6038401b52bb8eb6226446f88f0841708241058716a57301c425c842ea56f12ec23652b58e8a1512959c06b0222022a958c4c301d14abe0958506a55b15fc24a52ab896a4aa60e285a4a54f127426952a582124a62440c8e711014a8e092814283ef15fc24c41f183ee03440f852a18d221d7a94fc5bd096a13aa94ec31b01c607ca94dc06b0216022a94cc06b01154a5e08783c906354a564738858a527028425c8466a523170c3af45b58b6a1d7a947c4b3251b01c41ef8430a51701ac0868088a5131d6c1dc88ed11de20a2943c22d044e00da942c54b0eb621dc941c8f911d54a061068280a4ff1c6439e85f324fb236c44bc8ef112d49ee34892798afe1d7a93bc56b0a991cfe38c87230e7d49d609a81868e831c643a052738e321c9439f527187260e54607526f89fe140401b4bd38cee2f4a936c67b05ee1b62935c74b06420e2c1bc526985ee19ec15052678472098239dc7190e75) (ReplayFast.packedGroup 6 0x51363028412a7ff4ffc8d7487590ea224aa24c35b288707340b053ffa7fe479aa00c375076a0eca87bd3d722ee510c7bf90f723cd13260f384c9060543de0c7908b272a43dca24828d2801512e1ef8412a8930b1407d81692802511e0fe803f288b09cc9dc807ea8874f5c8bb94078f3a501a9f3c097051a07f43fb53d7a7ce407c9eb94431efe097c8d791e7067a5106a20901ea8874efca2053d7a03e4f5ca20c197211550fe1ad8160a7af4f5c8f3543d822207ba9ebd01f28020a44162804327ad50ce3ad883107754f9e9f39433235e070c9a9543384be4f847bf53e7a7ce50cc8f343e58afe07ca1f1c3e507c61c5aa1dc1bb112150ce1a481c306b64d5487b908b27c23dfc07b8167007a4cb603f932d266d4f9e8f383c527cd505e19b8388a7cf479c9eec74506e54f5e0fe827327ab1fec3ee821ca79f096ca1953bf82124eee0279298a76f23ac44785aaa7630cf48b553af8222139a98dd31b26c94eae19e9094a753182c36393a18e8a19229b7c5bb0b8a485c2509214a6af13aca0d84e8a6ab0154a0b535380ae505a065c0ff01951fde16287f6a68f024c9eb534180ce4ea2993c067268d10c60388430a59703fc9ea529d894a4f3a93bc2c725951db6034876ca4d306d49a048f981f24efa47bc4a126a523d604c93ae91e701a49b748f1894e4d52477c10f253923b60da93e6811701c404548e982164c9a473c07127b9237e0da93b091af06d49d048d5893e4eda467c0932775231616593568107018c041407f80c601fa040c0630101021603180848cb31d1c32c46578e8e195a32ac7470ca9152e3a4854a8beb1c6c2fa45f78e3617da120c067048102a604980a884e7025c1394181812a0602214c0690851114604c8450884f01a4213442d80d210b2215c0690855091603382448493019c124424380ce090a123c067048d0566032815882ab01940aa415780ca055a0a9c06502a5113e04c844e88a7026422945118e3a1442287c71d0a1d143638e850c84eb025c13a4455813211521bcc74b06f1153e3a4854e8a9b1d242a648bb8e9249da1bfc74b06fd0df63a5837c86f71d2c1bd450b8e3a142a45cc39124d117e638d85f88be31c6c2f845f38e3617ca043c06d010d22d646f88ce914b237c452487391be21ca425c8df1095204e46f88128f7b237c3de489991be2262458c8ef11a9200e47788028f9b23bc3e6477191ae1dc23eec8d70fb91eb646b87ac9123239c9d5476b91ce1daa427c8e7116920ce473884e906320cc41848239066208a402c83310091fd641987f48fa720cc3e947c190661f02447c891111d21fe448887e90eb224443a486b912221aa3e8c8910fa10f7646283dc9157231445848a7918a229a426c8c51099226e462889a8eef23e43bb48a191f222aa443c8f91141209641288ba910b20944434861904a218241ec8251079176644285d8916f221445c47df910a1f7a441c8b711051f6645b87d88edf23a43b7483991d220e23edc8e90fb51d6e47b875a91d723d43ad48d591da1d6a469c8eb0eb52346479875a919723c43ad470991aa1c22449c8d30e1120d646887088eef232c38445d9912617621eec83507b900663bb80188eeb1dd400c47718ee200623b7c76f00311dae3b58018a8730b6c357839905114c860339320a66f047c0329336a7131d249c4537783864dda971c09f25c54b7e04f92dea53f044494f44678142119a05cc09b017102d604d80b4849f01bc1274469814211a212bc06f04ad094e037825284a301bc128425580de0952144c09f05110a0604f82808507027c1414285813e0a12940c09f25010a1e04f828682c701b40b1408f80d6023a059c09b016502c604d80b0816f026c05b415d80da057293ac09d24e9061e04e8186830b02740c2418b813a062a219c071086510d60388434a5730f9c95c5437821a4d42a1ac05325494de617193788fef1fdc139408980da0222a19c33d237950c601d942f867a405aa16cf612857064478a5429a80e45daa13cf2d032e3c523f3c06d0fcd50962f48036a84704940afc06d02bd508619e91b6a83f0cf489e541d867a503a9b2c0f726c9506e244929082c301b40b054198d1a1d7aa0bc103013602cc058927b03dd50560c89186a82706448115411a04645fc0c89148a81f1a4415d540d8322463a404c809281706440c78fd6901340340cb906e8ff309cc3fc88e910124fec17f540985220a3480b54078322407a044c04d011150168b5900d231e065c19e906ea8071a4424752ab8b7a4aaa3cec04d02024a62065c0cb094216a43ce88e70faa21640f382f709a51f1e04a87c6a8030cf48d753ff831e0cf484553fd8136040c05853fb876a07b29fcc5c509d54fde19e909ca7eb07c49f9c5c10ebd4fc60e285bb03dd4fbe2e281f088470f34211860b09364fb6915843780e210da3e3c1810f8e09d29f5c7450a854fa62dd81f08ffb1a1415e47c78ffa1f1a94dd21f04ba3e8242bc82510ad0146028929aa7cf04640b28152a7cb02740e593daa7c7081411740cb81fe128406553e1809a4a923d1c7a301954f7e02892a4a7bb044c25980e8a7b7044c9ecc4b501d14f5e9a180a8a7ab10f49e9c6cb09a14f4641f8786a79f018c04c877b27694f36464883310620f029e5c7c310814b2e03192ca8f3f032c428879ea68f4d1c06553218596)) (q (ReplayFast.packedGroup 6 0x3b1e9f380fb020e07fc03382c5012e09cc462934f0ff64d7c30586c70f164e4403f80850936010420f84e9090a10d49284293a8c603ec083907d00ae4f9c0ff88c527524d3a0bbc60b0d8e1922065d3b30f3a42fc08180cb04b209747b98f551ec2063c19e8f2c819742fc08193b30f3a05dc0658ec71d923d54a0f81ff058a05ac9b28787266a4dcc120827304ea0a3c149832106f64dac0d288d2819742fc08181772766032c34d44c98f0e1e343c7889128361f6440683b50991032e0d980eb03fe019c9fd939528d24fec76c946f28ca06cc0758067058a025c065833d23a21d9ca2291d2a8cb3b6419e91cea7f703449fd946502d605a4a1f9048a8ab22443d3878710925152a32c1b301d607fc033907d28ca0a2c02b80b914de1a0c33685eb0bfe08ba0bbc177226551c6346848ea8df06cc07d81ff00ce0b1404b8273118a51943fd935f0c161e2c9c880850936107c21a925ca7f7063c85d50bfa76607fc03382c5012e1e7404d90bf04b209747b98f551f76015c94d81b301fe4ffc3d287ff27f551b6105822ea17f4ecc3ce87f7217e519e7aa9467283f416c9ca90cf02d23b64a0f546783fe0b140b593651db21e1c89e937300ae4fea85fc7f727661a6c85f801f00aa015c0ad907d02d605a482450bf836603ec0ff8067217e4e54a33946982d2447ca34946b867a43b2a34c2c5012e0a3401f8273269e1fec9af878b2722131c041546783fe019c19e8ed9036603ec8e793e728cb0b1404b8273269e1fec9af878b2722131c04250bfa17e518e0b5816928924122a2ac083289f002421350bf81f607fc03382c5121206cc04b809b031e02c485f828b26e941f676c818f20f91fde0bb87f722654ece87b9142a76314bc0ac4fb389423ecc0e892169f7f22449d94fb38936128c07482e324313bc641187088d374a6c87b93b10d3604040838fbb01f606cc0ff8067058a025ca2794628d3743dc94d93b128aa03ec0d981ff00ce0b1404b946328ca3eec9ca8f45023e3bc424d81ff00ce0b1404b828d118a09cc9a7860b0ff61a6c7df87671f7a12ac7d9928f1f5610dc02583cd0ee1519604d81ff00ce0b1404b93ff28c71e943ff8273051a3bc29ffc49b0942127c2518fbd1f663efc0e8807127fd515602a9298a88b128c36587a5286322dc35350bf893642ec25084a3217a42fc0e893fea80b505c1d953b18f3a4d4e0c78f2ca53743dc0bb825926a6501412e825927624efc7b9833d25354ec69d893e9a05e065c85253b1a6ee509a9a9c25d28aa070c081819f27c24a6a777c3290711067614580b482ef43dc0ff82c5033a03dc0bb8eef27d24032777c177033a43dc77780d3022203dc0ff82c527624d4c81793e9852209cc9eac7ff0f32233a9a9d431038603dc16283c5272a506c3c993d5038607fc033809720723fb40dc93e906ea0ecc1a4932126521e9481dc4a109464d4c81d53e9812e09d49af939109424fa481d543183fe0b14a22902f052250c49b98272a88b070c16283c5283650c47eb8167287e3fb2a18c79301ee4f5614888cea76303dc0ff82c527aa4ec2a0ec07f007640ba9eaced9038603dc16283c528361e1c03f943127a9506e0ff933526e6501e120827506924f5e1ba83b2a7ab03dc9b2807f00763f5a9d8d02f052200eca2253538ece40f2777d0f703fe06740e187f902ee1fdc81747f981ee0b1404b82910ff105de0ce80f721ee3bbc0bb93d520de463c9eb810723464e5486f81b9276207fc03382c5012e09cc9a7935f0d964d4c9c853d79dde06740bb93d527ae41ba9fdc27327cf0a2c05853b1851a4ec29ebc0550162507405953d582ce437ca24918e82ef3bbc0ce8177231e3b649d841779dde067476c916b00ae03dc87b81ff00ce0b1404b906f26ca1e1c9b9827304ea0a2c0bb80b11122041c9b3d1a309464d4e25091a70ece4692777c19d01ee43dc0ff80970386040c7778ed727f642940b3910b206b070c81a836106814a2e3c580829ddf070c9a98eeea06b501c0b14eef9dae471476cc0f7058a0a34a234ed782061fde0e1819f878a07b20ced0f703fe0b1404b9367033a3b5c76c900d052203c40cf419d833a03fc0788f1520724a2c81a81ff058a4f7ca04901704e6012c9ea419d83fe0b1404b8eef1e2a3a9475382910fee4d3ca13819d1f423bc619e8f729ddf04249bb935103fe0b149f39409269e3bbc778902f033a47129b3d45527ae03fc3ce8fbb1f42040c0e183c526cd505e1718768a7af040c0e190f70f3a4d5479693d71ee6015ca31828b016a3e8408181c3078a07d4a0d8fbb282e50fc7a254178b4e0f140e181ff00ce0b1404b81b90b763ef425087a511224ca442c824109a60d24a0b546380ae040c0e181ff058a025c13987f7269e1fec1da87e503ea09041a48fa1282e3eec948941b056e02d2a0bc6cb1f7e0b8ca0b83b2a8c30ed40fa545f879e10a2a2ec0b3283607caa2dc4890169067e3fb934f280a067613987fb0fba010c0ce819f043e19e4a19545990621d6aa2bc1c303d94f9e04b93e70fee0a4480b53fba6f60a2c9fd87f6a8ab1e747b0534f858a4d3c13953d783fe0b1414693d704e5514e42c84cea89f1284251944ea8a31a0c3af544f9f7a1d9c7df53d783fe1fec3ee93d6a80f04bc1a053ff85c603a29ebc047043943de9eb917721ee501c7bf825f27fd) (q (ReplayFast.packedGroup 6 0x4ece1e481eca6eb1a0c3364f45a6060ee2044cf7f007202247aa810b1e8a433c9ba9150a6ef1af43b44f45a6ee042c03582d5059607fc04b80671e8a0c4c18d828b04e64d7c9c8849b27664f6c8b081d1203e4f3a9edc4af0942458c371915ea79f416c89980e9013606847ff53b3821601ac16a81c327654dde0da913326ee45429d9c0e9003a4a9280fc10b27753d161e19150811302240858105021e50b2044c089203e3d14a248fa0a7534d7c2519390a42f1b1c352501f9f42407c78a923303223d8280fc3c3242e3d8404d81b9059607fc04b8067203e063c14582b51e5a09cc02a935f27224ffc7dd92b18fee1d7a90bc1b905aa0b2c0ff809700ce4ac490b9390a3f347e418952b18386026c16a849b27fe03a47dd801b28b902269588088a6eb056c00f9298a5634dd49585379803a4a62958c0a325614dd6051931b878e0b549ef92188113022498d536f839a0b541e1835b07654d5e33f93538d5e19aa98dc79d25634eec40451f7836606e486f4089a3ee022481792a5003e056a94dc2cb03fe025c03388430f4a1f943ff9406a3ef070c16a937722160b2c0ff8067037247dc817521786264d7c8fcc28b04e547de035809701361f84074828b09364dd28bbc2d70dc20c5a8a1c4870ebd407e3f080b11ec201549a94f7f8072450c7bf9177203d476e159875ea2ef06448bb91af821e422e1e394569eff00e408292171efe018c8a1809523b64d848d781fd23ce4a6c8bb81b301ea063c845805501620a2c16a83c306361b8437591f923ee0b342519374a53700e48f3810524670f24a2b52318b860ad43af522f89462242915c1d1076548962c0875ea43f1a243af5217a286485ca1493bf28814866189831b0d160afa90bc0cb0071485616a81d127b540ae0e8902aa423050c094833ea41f178c3365201879e109a065c06b11d100e601c80cb243d47460e6806d26f146f60ae9187806610ba065c0390196481a8a6c3e30825441625f843687bb0f7441a502b85c64ac27cbc4bf08693dce2ee866c819700e48a880cb03224a6a065c03901964542264d3ad099d032e01c902f2536032c01c879d1f4213240b58169214a442c76cc1cd1d8f04940ae44c98ff6015412e8ed9036603ec8e28ec701a603440839247099201fc0428041087a48dc91f86050a46512a264c0fb012e0b1c03384c89d8f09743fd805503663b1c12e93e728dd3b5e25f842e8ff7063c852403980721fec8ef914d20565054900914d012a40ac1e293771f2e03b401d8197213a4e5488281b9023e4f3c0e181ff0596019c0f881ed0b8a16ec06980d5245e48c4a0d84a10f0e210c9a080830ee2182c20d83cd27d91fee01c80cb058e3b5c07d8f7322923ffc0ff829104e61fec3c581a120b64e5486791871eaa097401d816900fd461e7ff81a1202e416a7b9cf732826064412e818f1fae4e547f681691db250ba85fc6c70c893dce7b981d328213dce85f8f72a1ef4e547eb50bf83223c5485f94491fd942fe0c881651fae405e027808c9ee73dcc12c942b03224dc480b4f73a8160cf415c940914ad3b5e06582c700723b5c8a48fff226607fc14880f104e61ffc3cc9377119e3d5276bc0cb058e019c01c929b204645fc07883c526ee3e3412e8ed71ee643fc1ad93dc9ee70f140e180950372059c84a9369204600ec90a8f7311221e1c041843f087a483c908805d07be148c95a840f1f67104c34692ac9daf4ddc7c6825d01e20b1c76b90ff272a065c84a4ed7807601fc3c383c50386025403381b911223dcc90a811126de07d2065d14321ee476a01cc79d0196477c8a692011f2e3b5c8c392171f6648bc01c825b237a0cf485f4423896610ba01cd21701ea06cc04a803923a2025408f84228073041c16581ff00ce00e40209225090a02d41458273118a1fec9af860b0f164e449478085083e48aa211c2cb03fe019c03f8787266a22443b5842326b9485e0b58169213a4e548824fb381ea06cc7d991d1a20a4e5485fc18f21393ece04a82cb03fe019c08f8fb304b646f402b90bf23a200f49fb51d181021e1c448876b0936127c25183cd245648cc3138436a17f10fc21e9225245618143a28647289618843158515066e1c5a7d9c11f012a3ecc01f803d27ee46f27d9c2cb03fe019c03f8787266a22443b5935d0936127c1e68fb28eeb055496187749f67182c9f6442582ee040c9ab41778dca1d7a065c79d0196476c8a48f8d058e025412e80f702ee42549ca90ff0372047c7d9917f284205a403381fb274a00fc93487870f121dbc24d87af266a0f340aa8243084a182c21b92109f67070c9aa4177a29205dc0c7917e82ef05dc90a8107229203dc04a82c700ce026c0e183c51d9243fc0dc816726ca1e1c4488fb3243212bc90b907d8b7a07ca7d9c49b05c603a40388767242212ac90b417781ee452404a82c700ce05dc8bf81b302d64d943c388911ee7128c25092190ece485a0bbc0f72292025416380670136040c0bb8ec921fe06e40b3931a9d93070ca1f41779f66127c038921081971e749d980cb04b209747b98f5525360cf40bb42b7856e1d7a3fbc1070d37121c0594177a6a63d52065c0cb020e4ecc3ce87f702ee519a149d36b11a505de06581070fee03ec9d9869b05264e5476481690e8a41f40ff88c502ee4d3a83ec28d28d53b2602a81b3020e) (ReplayFast.packedGroup 6 0x1eac990935d04e609d4394834b0ba60a3c1bd813d103a13d445a4ec98c0a1042474c1270f3306fc0c2417d845e0cac1a0415b808a02a2065c6811ee502260c28189026a157a01cc03902fa02240658f8d02b645fc0b58169240e42549ca90fe82b7441490340cba292032c8bf806b11d2504a065d14927c240ec811408982fa00e404480eb019603d407c80ed1d92468c806918f0f32056a764cec922d63d548ce902e9ec30f1c0fa4f55a2d64924817809b03820b541e393ed03ea136c91883189d9340e492383c91d92447c0b390bb26f60ad49fa40cb811200e47b080cb1eaa44cc03580ef11d23ffa065cf610072032c81e91611f42022407593ba9ec33dfc7b091511ec2407c7d092b3009a4fa27b0c0cb22d600e2065c08900723d840e980fd22be032c7dd4f7f811200e47bf913c9ec3022401c8f61203f022401c8f7f1f421e7480f4f7f83863dfa80fd24701e640ba7b0cf610196457a7bfc0eb276502260be8089236e3dfc899816b02d2454482d9395219d3dfe8db80891efe05f401c906f22423b6480f5163839a057280fc2d522c605a480f910aa39f148429e51a782264e7a8d2c5eb2849448e2a385a4a2430b2c0ff8067012e0b5489080d1036207340e891a502d2442c9199122a34b0b5404b91a5231e448e3d283c323f1448683791231d8e0b5416581ff00ce025c8fb91a702d2447c885923322420f0c3d2889125361ffc42c807d04e623dc14586c70629469e16a82cb03fe019c04b91a5231e1e941e187ff04ea09cc1ba828b062a0ecc37091cea24741bc91782d5059607fc033809723ee497c3d287ff116e09cc14591a702d2442c1e18767062a499489151a783fe0b2c04b80670f4a1ffc139828b116e0b548c783c30ece0c548d392658d8e1a9a92fd36702d21d9c95850a5a14a1284255925ca14b499424f925ea0df42940add06f02b64dbc0978388a34b468c25091a4a14b42940b5918ea0df41bc86f816b209141be0b3816920dd47e63ff91f8a563447c2519122a2b707048ad5249a492442a925c10f03d949260b390a4a467447c2509120a45f04949cc51cf8e6a1da28dbd1af00710fae1f583e90e2d46769bd8055056a4ac28b5c3c927dd44161e49104a11715fc24748099de20de23ccc05510124ac20bec17d0f3200e407c80f52116468c8b1d18f22c30b5480fc3c31fd93c5625984368f3305f43cc8f5501d6023a3ccc17d01d600e43cc9161203e3c540778f6124663e828b0c0cb1f420b5407583c328ae3d8407e8fed1f75202615a945a8f331e644049426a2bf457c07780fd2071457e80680f32345422e0e183c701d607b2404c0eb263620223ccc0eb0196422c3cc515b878e07b28acc8b510f6152a89ed3bf1f4140f640480cb0f333cb40c78f6082fb3dfc01c817d0f3240f490350f78d6e1da281ed03d04b646dc9d5903d04b646dc1e182d5270a408c0cb9148a07b452487b903d20460f0c0c8917f220b043ca2b503da12a0f0c16a8105270a01548db81fb007e4e943c487db207943de8a490f7032e408a87bd149020a0f0c0c7945722fd43b60fd93a52656090281ec0b10516087281dc197032242549df917e8ff70c9c19f4799807205f47c685b78216023a0becf7f00ce00e404b81ff0596022416a817d0b6e3ffc01d879904b644f48a883c30ff644cc7f6915f22b202043c3937304ea09cc1ba828b26de0c5437090cf22c606d49174fed82264e9a3fdcfff0076043c94b83130dd60a2c8ac8273277202023ccc03b00fe1e1c8a881ff05964dcc139828b05aa0f0c998941a8b6f05f416a85b704b644f48a883c3270916de0be9151020a0b5416583c3270a44f49d285b70f0e06c4a0d45b785aa0b2c04b8067288e4e94145878706322244a0d93db03a245820bec2d50f3206c40d981bb02fa096c3fd91c5231e492408783c706260acc3af85b703e51fee3cc81b3037205f412d87fb036250fc7f693df279d1fee3fd91ce82fb1e640dd81b3059607fc04b8067207a40ec80691a5007601fc3c3933526e64d7413a860b02fa1dac3b383cd234e184c882919ca07740f481d879903620b5416583c722b540f681d8799239e06cc0d882d505964e943c3941b078e463a81dc799037206cc0d882d505960f0ca0d8787274a01fc01d803d0ff643dc7f647fb87860b549c290ed1d9245aa3ccc2cb03fe019c3fd8799205e40ec087940ca0770b5404b903d0f4a1ffc139828b20760c4a81ec2d520760c6c37586e1248e128c925503b878e50323ccc79901a2044c99b903b032240f299bc3c305aa025c3d288430ffe22dc3d9827504e60dd4145936f07660c541a486c7266e1a9c3709122a07b044c0879366a07740ec81c479987860b5404b831306360a2c139935f0ffe4e443cc88cf0dd61b8481c84a32079474e2508890a2b7506c3c3941c8ff7474c165915b0f0e07fc9b9827305164ea48c787fb020a4c629f6c06d039a03a29d4d15b0f0e0b2c0ff937304e60a2c08282d507860c4a8adc2d5274a456c1e191cea3a70b5416583c70386474c3c3941b04b6456a8e9c3c705aa4e948ad51cfa6c247128adc105059607fc04b8067270a0c4c18d828b0dd61b8413991cf2752474a8acd15f087a10fc8ad91590e8a0f7c02f86050826192c208851f0dce12529f3c5bb03e94f7e12d90ed067a442a9e7c1972091)))) (q (q (ReplayFast.packedGroup 6 0x252e38c894b12aa53162b79494a97f027c10d8ff1298209b48d88f6904ba46a297dc0a1003a027c01694bea18f028404f86770cfa5312820c0a1013a15e48634f4da07e3f0c0c8904094471cac97d499d92464ba450c4935a94a26dc7a6817b145a24d42bd8a06926b26dca528f4d02f628b44ce80a1013a158c2b28a230b0a13bc27e8a11126a4ba62ba872b029a04ec29a92e90a1944e6015801d028544ae279850c9fe3026c04f809d1fe244dc1489138a18f13f42b24f4d8142007404f802d29a20a2c7a6833d045e032c528826d078a414a7a6d4d101b200b4127895f019a026c00e809f013a24d494c94d31fe2431c89b8f4d05220f0c1e281692255534e050809f013a086c52180cb14a209b47a7825b227d53461c7899d064225e404d809f06f6207444c83c3057a0ae4338868f0d0a086452194bd14a1533e01d807ea99b187c38b4ec391a21dfc36742938e96027c04e837f1d860a4aa65c6850ebd532634582bc903f22ac40f48c391862342829c09b013e02747fa91290342414aa63c22b057d52563a5838d29291b56468877f0da9531650094c3819627f2a60c17b14554d4e050809f26a552fe065866d045e1c4c1a2497592ea293c33d897292eb19cc33b8974a97b17342f954bb8e965252a5ac725296952e640d8810a96f026c04e912d1ff2068482a54b586a61ceca59c78311c952c60bd94af85260deaa54c0a1013e19dc33e94a9132952b62758494a95700ec040938b119d52a6065898ea94f1e0428654a58056035c0b150018342063c80054a38efe2342918d231119552869c2850aa93f1abc376549d8e321cec46d949b912e22c437e85f2a9330b641068250a92f0b4ca4646f78dee1c0c29954958cee09b4469936b06f1524e10982150e2d524638b82150711523e04b82c50f4952361028250a917019c0fd876a8793043c1e48312a91312a41eb86130859521e08f9348a90b02642538890843b096c0fd821ca907041415480b4a90307241c28184a8ff1934141547d821e51ee0e180e8a8f315fc23c875ea8ef043ca3ac1c501d151ce2608434a8df1bac25984e8a8d70b441539469840e0a02a33c033281a49bc0a154658cf24fbaa31c5cd24fd517693e873aa8b7017c8a65457a84a03a404e8388a6ff1c64939839126fd51261c882f72511511e36894458efe2382a20c867115d40be8178426a87f19bc341846686ab04440818fd8869f0d3c37d8354a85f1524227542d904a2002a15c2d5076550a616a8312a84f223c4755425813e0b6c07454218d8e1aa2a0fc119023e3f12a0ec133102d506e3b78788a69301949a453b9a77209c2a0ac291282707fc138541180be00daa06c5e528171cdc38b540986161a4405682bca80f1824346868f01714ffe3658302a7f7071c0968162a75712e49d553f783920e1416d83b2863b0e1496f4315863a034c18a53f58726338a982c75926094fbe2e585f2a7d313c428653e1910e22529efc25b26814f6e2be875ea79f049c0c253c38f9a222a9dfc37107954ece33f875ea7570f9c21b4415913222ba206c40d004610529d4c8d10efe1b629d3c10701694e563898608a70b21ac47553838ad616b29b3c865112e17c4381850aa66f13f4293533184560d12995c32906894c6e1938342a58b101430452b384fa0e22958c86710394a6e2ee8666a4cb15ec230855ea4bf1f44475524989da1cea919c86b11c61cea918c8670a1947e646d873aa36f17842ef8036946713f42af4a298e1a157a4ffc5770ebd06ae51481ab146615fc4ff513d8afe5142522c307278527162b6913c8d731ae40744971a7060eea494c6810ebd2086338875e85471b1432d875e83570a8c3aa892910421d5c04987d1012a06aa494c2a30eaa24a44e291b70fa220bc0f08757077524a6151875712e106ae0d581df12511f2e9b587ca92a309f433442a38546254451cc5690ebd28a6151875e8f9f1f3c3e988dd135f1d6c37a873a92a30a8c4a8875e92e3025404b837d135d25464a889c5012a02641c991b70f961f4c43b897114521d242a786f30eb525464a889af873226ba4a8c38f12a1283618686ec92a31d2c04a809712a20df24b8c57b13fd254604a80991042208c43f875b0e3a1bcc506854f0af228a232cc20705050a8e33882a313fe1a0c3468a451472026404b915085470a8c45589ff0ce21a44341868d12e2291451c87470e3623441c68391135e0e644e242a38ce2026404980970eb227fc34886830d1a25c45228a390b9a196445988050546086c4a851f78e76237445751b7812a024c1c991a383c206aa8c7d38922d621ea8bfc81d22d7237439d515f896a138c07451518b9a19628a4c4bd0d8944f6279854e908f019c423935b265244ce421800f0485448604c84a91121447e04d810301d144162bd8564a1ff0f7c21748358c32229c41a50cf80b202ca84ac46b08da0f840fb507d822241f2837c42927a2020a7bfc1bf1efd416e0e2811127b140f6032852f11e24b140ac503b8bc6199a0adc0f102b540e6020843b085240be9e88080a04715dc2bf8187003e02ca026c04d0165407e16b86e3096e1b12806c09d0b3a16640748fff804a061a7ddc1c7025a06127c6c691092d3dfe2ac92749ee704cc19481849eab014c94c44f584ba0b2c0ff8063012e00f49b281190f0e1e243b5933526e6) (q (ReplayFast.packedGroup 6 0x52a41c687190e9605ec27988d310ee22844e2854d1302129c0bd89830aea52a447f838d0136024404f809d146a15fc4cc9139132a09b42268ff521920a4c05280a7037a1c1419283230cae1dbc34c9390946b15fc8b74a2fa08215f44c4817b12eb027c04e914704da2654a28898085370ddc32786fb12ea4104517829b27b6289214dc7190136027c04e856f02f60c841c6874b228e3fe414d94ae945f193c190838d0e321d2c3388a2f0ade52c2517c97506424104a5a891f029a28524bac64f0df628bc4ba8a35141644fc2b78ff6a27f09b433b8321071a44fc1494a35871a19dc8bf49758df628bc4ba8a3528a227ea4baca2f12ea283c89c89f2a27f05ec7fbd053141125d63278a2f071a1d2c2ba8ff714021c9438c916f12ea1cf27fbc64f145e15d4392838d0e321d2c89c8ff70ce21cf27fbc0a1013e027433687110aca3fda89cc0a1013e032c04d802f003a1a0c89f50558cfe4d4a517c64f0df628bc2bb857f20aa0c8413686770ad20e34a6c8292a0ab193c37d8a2f0afe15dc2b4875d1fef0c841c6874b14021c9438c80a1013e19b42e490c713e64a0c27989f8945f15a43ae83210e4a0e3438c874b0142027c50589fb0af62894279817b148e28d4065866d145e172433e9282948f0c841c68677298528fe435850a94771a1c3af49fd8b96185a37dc5730c9e0e3438c874b06ee1bec4fe87250e76236c45886710cf619dc33e8a3f26a628ea4fec5730e3252a44c7c8b111b61d0249cc5e30d7619ba37dc5731272028404f80cb071a1c643a5898f2952265445888db0e761beca4a498f81b200b412780a1013e032c1c687190e96027493988db116219c433b89750c721d7c523898f0472450249cc573071a1c643a589fd1162236c939893893fb028404f80cb0cee2552327c37712c227f432749738142027409c818f068216b438a85850acd193e4b58575071e0c84392874b0c9d1946834905503223f42327c7190142027c39d88db116219c44b48ff7119a172433689730c9e19449034ff78142027427784f3220a25ba4fec96106ee5294820896f013a242c0bd90cb029a25b249ac1ef03be44b21bbc371126a0ddc7fb89fd12c244e41c787250e9620848d4896b208225bc2b794c4a3530e3c8bfc5750e4a1d2ca62516f8d1252fa89fc413092d44e6392913912d616044b451398ad248cc485813b27d225b24fec3c313f944de2b789f8a027026c04f868f298d27f604d809f057a0ae433886910d0a1a3c10c89fd0e4a26024fec73b11b6225c50094bd13f93fde1b8893512f61c948fc837712c6026c04f88971fee086480983c30579406604d809f061a5322809c6710d0a1a3c4d994bd13593fde04d809f07860ae27bac2bf0d22268a513c75d05790dde1b8893506ee25ec7ac893b0e4a1c64050809f072a289c4d5857324e6236c45887471366032c4d6821b29393d66050809f0cee19f44d980cb1359289e3928a2713523d3e2bb9052944f289c3af857f1345289e2b78749072a252e33894c4928f12a435483c9916e1e921bbc377144e0f241e29005227216044a343c987920cf41e290048793252c06c802d049e0a2c00e809f013a44dc8d483c91fee46c21e4c09d013e44dc06c83c92025252e06c802d049e0a2c04d809f1e9e43144a58f752032097c8eb83c9032245ba4a5c0d90136027c12d894b1e160f240c88f58a18b03349bc4f4f819a007404f809d227e096c94c8f4e9fef09747b492a52025289e1e18a269fe31d6c3e981ac944f09b41bb8371126a00b41c6828b0142007404f8a271fee3fc411780cb132a1c94827c32122fe0dea513c26d0eba028404f809d131e19ac33687670e22159ca6c8581051644e497d498fa98215ec5004377878a0dda4a5c25b04b23e121bbd4a506e224d44a5904f06ee534c8278377071a1d2c14594d7131e25d4802817b2272410451289890ae653424c7d04f06ee1d7c3438689131e404c10d8946931f0364016824f131e289c8024377a9ae0a2c1368377218a5352a6bd4d728a253660bd89f8a9af028404f809d0aca158c38887670cdd5356050809d29821594820871522720d12862c0a1003a027c016822f019624b44ca94b5029a2872827c28b019a028400e809f005a0274a6a826d29ae3fdc7f8822f067a032c94c892d146a077c862904f02ce3d2aa6bc28b01b2033418b875f0d1219fc50054d58136027c04e8ff529a644dc14f83c32289534e19e90049fef026c04e8297051a3fdaa61c26d052552fe050809b09ba12524a5c371126a0e343a5875f0ce2252ca5f90050ade09b4a61899529a31c94a62c7190e79530e0bd828b01b20334050801d013e00b4065867f0d0608bc18b8ff1128e086c4fe54bf86e224d43af894b297e414c515826d200952fe3af868320cb27e4829c0a1013a16642b15005813e414c8028191032e4192802d0530136027c7e6818f2009404e04d809f202606448b2494ba272410406693bb005a0cf406c824f1296260449c80d9005a093c14580cd0d1a1a0c344898f062e52fa4a5d139208203349dd833d0642252c51394c3128e27e40bd821b1fe1530e14580cd01b21b9c18b4a27867a03349dd913920820c844a580a1013e530c513826d1401289e1908725071a45fc1bc494b85161c6406c80cd0d1a1a0c3448317129652fc51394c51475) (ReplayFast.packedGroup 6 0x4e4417e86a485e70bd417983c90d49268e4b88740933b15d44c3c13b07761434433882a92f707ac26f85c692f312f432f83ef08d125ce46888ab0ca921f6455887c92df01bc128802d01d125b646d88970be125ae2b78749064205ec97749638d6a257e3998768928f0fd449dc5cd0be1247e0e19424922f0fd49b3491188c2125a485c32d027e0d12480c6970ba219523fac0a1013e483a37dc5ef0c89193e09c8346864748f47d3843b24890a667bc91e308764792149c2930039098644f87f504c10a4e80c90130c8902968ec91e70ca647b203bc899118100e649d80390432007480c89b512f6028404f9013135a19e403b89b30d0a19ac33686950b92178c2f989b1112a1ca411c88870c3101de00e9019136a404c4d68679127600e410c891112f60a2c1bb94a50136027c2e685f3113e1fd44d18691057a0b941308265046e08cc03b80a521fa3f9c134d3d504e10296488897b029a269a01cc01d0136027c7ba401d807202944db801d06ee25ec39294a50e7609a4392871912c63d6404f809d11b62364407829311621d2438087471dca3af47628351059607fc0dc811f0f8d0a4e4da896301b2033404d809f12760c5c17a9025053247f2134c56f0aea269482089a881231c642b9873c803b0ddc01c896312f6529406c80cd01360074016824f127609a411b823913624a6431c89ad045e086c7b6901501da43a404e913b014247144d886c7120202440dc86b5128e4722134c9630142026c00e809f005a476480d8291052e47748d686e70dd608bc30284931345029601c896312f60ddc00e802d0df6029413489b1052609a44d8896301b6036406680a1013e26d449d831706460bd411c91df0196475c4d986c50ca64782191c9ad136a258c06c80cd003a00b449d8317045e0bd410d823923550a4e31f89ad045e24ec10d8239235909a64d5896301b60364066801d005a18f431d893b134226d418b84eb135a08bc17a821b099646fa052c97b294a028404d802b003a02744d38539134a050c48884f102760534974903f20923d342c285490b82158c4d44039a94a0c8c0528293007225b4050809b0056007404e8539028625ac48584f102760534974903f20923d342c285490b82158c4b7403986ee1beca52864f0a8e05ec04e802b003a027c29c8143296e17042e285bb22aa00e41348a0113ee245c136814d219109a6050809b005e00747d984908073033400e9299014200bc04f809d0c9a032c89c8039082627dc48b814d04d1193e1c6864f04da247c29c895f0afe15dc4fc495fa272419248fc0a1013a28ac50e90410aee158c2b28a0f0b0a13bc974892c8c9f00ac00e864f0afa17040a190048c9f0c841bc881d10ce414c50a85391412247c14dc57502764fa2149c0a506460a6c503857f0526414c516429392f228d452a867b071a0c840bd856f227a530c52840a58536029419183210c9e281c51b8581052651445284293a08228b42b589790cee09b48208a2d071a05ec149464f853602944bc838d146e0c8c190874b14221c742b8897312be193c52a867b130e525452849898e52174494149878142027c341866d0b92178c94187291495193e14d80a5142225cc51b857112f20c8c1bb80a101361a2432784950af628b40bd8a47130d193e344864e92bf028404e84ef09e64414516464f92f20364050809f005a1b7c3358a5104da093c04f895f0c9e18e4525823923b1193e4af89f1142225e4017801d013e00b452184130c9d261e82a8a5093071c4c19f49738536029450349359de622c2482c07d1f390c9609c850c814b0c940528377120a410449a4905864a02941bb8905126b036c06b809d142a16944c1490593ee16262bd8972864b0294050809d0b0a0c942b1857b13ed0c960528377064a285437d80a1013a027c01c854901ae033404e8a19126a246a192c0d7019a027c04e8a1512da286448d81ef04da05ec0ef912884d71b6c3b44269813a27e44e885491e6a434421f90cc814f45dc1e540a581b6035c19285a506460ddca5280cd005e027421781ef130e26240a690cb0376028404d8091013e05ec0bc896f120a28942c481df21ae3f7c86f90dd04d209ac05280a707ae4cca4c4c91f0b0e248a4c3c09d22aa261c0bd891e930f0534887498382f645524c0c6df09d51bee06c802d049d0c9619183770142027482086fb0ac615942c284ef0e2a25cc4b4897313e625cc863838d0e9626742b8832492e7036c06680a1013600bc00e89730826124424b89758dca13aa4b9c0db019a028404d868d0c7e52b237dc57b0df627ea4b0c31707951bee2bd832312d20ddc39583210df50c9638e938506491bee2bd90c7071a15a43ae90410e96028404f89f30e3a13c4475928310d617249f4866d0e960e342b4871d0af6431c475888f140209b44b98292864b4b249f443238e960ddc050809d12c20e34a548323131a0c944c4904113061c742b888eb10d6261c37d93e90b0a04e42b388ff8e2a0d0237dc74b29520e342b8871d11d621ac278844d03a6143409c818f296d193e11783f5043646d2226d4270b590c960bd898d0ad6151c4b094a9071a1d2c06d80d7013a16944c393890b0e21fc76588ea86470ddc19283230afe2602191c17b12ea258214dc377294a193c37d829b131a28bc19183259e9e2622191c9830aea))) (q (ReplayFast.packedGroup 6 0x3a66035806f1e46037c06782cf058e3ccc9c98f2487b706d43d187a50fb24ca41ed4a4180d63c9c3a28e9b00de3c8c74c81fb04060804790889511b218142fa873b14810f6e0da8249069205341b983b503cd080610182010eed0f660358e9b00de3c8c0368f1b1d3201844818a2107b201ac3b38f3287b3184c167884326b610b400a83db07b24db41a6834b0e7652963bb88d8a93b21149ad92c3108600340aa54878b4e44eaa26c8b70d514f562e686750be54de63a08932a6cf009400d8142a6a718443af46158c9619242ed86088c23037c06786e70c961a3c18b4121858e01849c887a5141e1dbc99486150c22048409182410eee051c46c873b12654bee07080cf25914bbe06e80cf03de4662974c5450a4205da964c17709d54a2e2e585f0a16348942a250ab89ce25d4528509388ea3f527acd2a1045d251612d8944934b038406784e709d61bac4c0806f241e421c858909901ee09744d2924d2155269603790870c260b3c256806d208a038406784eb0d8e037c06e8061004a009c04c83d7134a1934329909305060a2c9b18f590372061c82b524d88e205da907c48102ed481e88391fd82d2462a8f0c07100de10ec02091e5231a487416780f500fe1e3c40681e10605477e92091d7887648e28dfc02900365132523ca43148d44c6038806f23ca1bac50a50dd891a1d7a7fecffd2262065c8054ffd8342063c7fe4a5382d2465a501c75f0d1a1a1c5014a3d8c021d7a518c07100da43740b3906c92db1d7c20886710d1228c45298a3d0b9a25b43a051b58af63d2a8d8c8fd112146ae12d8908a3531184333517f80de01c40358f7d059e1d9c7dc516f8c1619228aac3c503e9451e3af913f8052006c344868708211e7e3cf844ea27725642a1513981c200a44cb50c987ae113a802c6130d513ffe0dc94869e9703747ff4f038af21d7a4ddc9bb1e3e3bfc0c88f1c937726ec78281971e9526ee0d0818f1e05265e344867f08d1262e16782c71f4e1b847c8495981ba033c035893713161d144cb89bb12b207d4864843d08723e742918a17200a18f449350c98e8a01ac0388f9f143a40fc8648a4b8a3e1d7a4acc0df019e01c4037806b0052006c5258f9f23ca40fc209863f12b20c6c50a4a4b81be033c037806b0052006c21e84391ef23e74209863f12b2181418d8a4a93771d1403580dd019e26ec0fa8921143a10f40ee8f5aa25340fc7cf4997922629244cb50df829a435e11c90f0a0df15c42d64a4d802e001c8374a318d121a0c526498b86e2262c49b8a31122643249128914a1a3010404083fb10721e22832c30d079528c6518898b126e01c4014801b122610f421f90050c7e104c91a4a319316244c49b806f00d600a400d90651ef23e74209839f1461419649b807100d64192864d0050d1224524c5ca491315419621c8f9e9fbf01ac7ce4f7580e23dd421e843f21513dd6038806b1e5610e47944a1780da01ac7ba498b8e8a24dc29e898b132e10f421f807100da442491a81670a46428a4cbc74512fe27540a689df01ba033c03681ef03be43624c8c26d21f9262e3a2806f00d63de44c5897f142e27524c5c745126e01c4035898b09963f7c50b89970c7a26442108f9e942f053450b4fdf943e18f47ef4a178e8a01b40358f3e9317262c50b806d00d6414e0a68f3ea09313c497441478292051c999503f887a10fc91a4a31946225644a650398cf2113280ac68f0ebd401649084cb125d256631f893f0996256211fd3a50f0e08fc4484a498e620db45154a3785f60f02518c63b0c7e28dc51884cb132e08e45244ff7879e40e251bc63b146d28c64c5823914613fd62c094509fbf286c4c2823912913dd63da8f751e4e01b40358fb382ca3cfa7bac06d0f6a01ac7ad47b58f6a05a40b590428f6b41a40b390d882b309243da81589eb3038406784e712ea4bf27a6c16722193cd6290875e92eb038406789749dcb033c07084eb09ce4b440bb4ecb82ce05a48394ec586e207d2444c88925c129560b4816b209524de3a2893694a312043af4a2f854e0c4a49bc53d01c2033c517863d0c7e24dc27386e524492876038806d00d644247cf8169231924de06e80cf00e2490449b81f5143a249e49389130842246249bc06b1f4601bc8f4806d221a006c013839f126e097412d9221238e0c341174a2f81c2037c06e80cf00de01b403584eb249a44348f48fa3145e16941cf8579126e097412d9221238e476c18b4937921225240a6893694973db412c8f90948f01bc0358f7923ba097c8d64a4384ba096c8dc4a3792fe08e44f24a2f80d63e8c03791e901be037406781f506362874910825d121128b6347822b272a0cfa515c06f00da0c9c1b44a1d80da01ac8868fa302d2464250ac07100d63e7c12e921c911321bc444498181c2033c4c04a118f1a211421e842700120202507c2c726811db63b6824294134c0c1dd42178e221c5410b4a01838e05724fdc1fb13f30b3c12149f7899e27c6945885c80a7014c04649b79076214a4dac4c1086d26ce07280d503e926c623d89ad87c2119a4d5c2c901e2210a4d4c559102d269e108824e934b114435288b710a923162a48180900301940de87a487930fbc38b42fd8ab64a4a17cc2cb04910bce03486130132194c0ff82f32682090c46287eb05f2209435242f385e609cc400935f104a) (q (ReplayFast.packedGroup 6 0x4224014801b1e3a3b2403e814d20f607ec1204f8f819e01c400d809301323f54859847b01653e0e037807121120b1c167909b21720f0c370860e9ee30384038809301323f544d890b29eaf09b49354f199e3216fc7a44f1981c2033c8554a139e32284c7a4c99b0ebd3c66038806b1e32148c79390a3087a429a78cca1320993be64428592942701c428f8ef914264d9c8514ef980d6147c9b38f26942700a400d851f081e15ec7a584770902051c036843d221a491c8a9852f0a92284a751c0dd019e07ba481c4ab00c206f429789031d4303dc12e82c711224d243c3800500fd25262978948943707fc9a049cd85964d724cdc0e1019e120c89f84e8930b096c876491d8afe103a369c01b14824e9a20fc2c703f60a7c9a380a9083e1e5c299c7e504850f6612c8a0e828f44ec1ec806b0da6051c2dc85c50b7e3e947b2806b0e8a14cc9a98f9a8a6701b40358f49036a03ec07080cf14aa01ac77e8faf0ebe01ac0378f83058e01c47db80df00c2009c52986910d0612247de82831e3212947c7804505224d1a0a3c6d307b201ac0a385331f8210e477e8fae8c1f037c067831a8a670f6489d86d3028e16ec2d98533087201ac48e860f1dfa3e7248ec06f00d63bf47bd460f923a1d7c24f80cf00da01ac00d860f1e823d743a281b50dee3e24179864b0d1a1a3c30180b51ede010c78842f3859601ac179491d80da01ac3af860f1e823d740da80fd0e8a21be24f806b00c21bdc7c48097059622443c9886f0c960bce36d91390dce3ec47d582f31f2521be067806b00361a343478603016a3dbc788829701511bde06f80270dee0a0c33f86810c951bde347868b0c95183e29190ae8a6744ec2d9875f0da601ac7d187450a660f4e34683d28a671b4c035913b0b763d8c06f80dd019e01ac00d900d01663d5c0c88f1688871d142a043d38d12192a0a3c6d300e201ac7da81471df21b4c03580711f3e1d1489d8fb70b763d7c1ec85410a463ea403580711f6e03748bf80fd00da3d0c0da806f1efa3e7c06f80cf00c20cf48068f711ea6012c0fd8095023e0f4c391873b11c22364453886f0a6613e427b8771003224744219329029a128c12486f70c2d0f4e499814d03ba266c1b589cc828f1b4c03580711f3e1d145108ef90da601ac0388f9f22763edc2dd8f5f01fa0f640378f7d1d4601b47a18ea100c226141a6834b0e76236c470884d0886240c48c917f0ece1d947dc84a30c1e23341e9833d1ee2012c0fd81468c1f01c403785c90c1e18dc50d50818ada44aa4c2c06b00e216ec7af80fd00da3d0c0da806b00e201b47a180dd004a45fc3b38903130a3ee41d484a3102e4db408f8f529df31b4c0358071227616647db46d3a2760f64038806d0da610fc21d93670a7215f428b8ef924c2446c2dd919f02d224cc48c87230e762364437853309ee166448e4efb867a473277cc07100da16e42e2911d234205a449989190e461cec46c886f0a6613dc48e855f0ebe294e07080cf0dca11cc27446d3a276521c1ec8efb0b7201c43698efd207e48e2369c3d92276521c77d85b90b7642042d98a5326ce14e429189190ebe24cc38c872311f603d4038806f00da018433890b724a644548f88ef908421074295873b11c223643bf820107b60b3c163925b0da61b6c49750b78ce21c8c21e873b11b6236444b886f0dee17c4492868d122942be014801b08261a34207508180e23bf4790d197087a466277dcefb1e4210f477e8f31a4b217148cd4f2180e2495477ec52326cd3bee038802500363bec79092549df703d4529806f00da018421e8f310b7e420429c8523123223ec49991171df63bf491d91f308421074391852b0e76236410083db058e423e8b09228a1030384067904d24761d140bb875f20e713a482fc68d0c954136014801b082650642074f31804a006c790925894a7009400d8a531e43148c0a14a5380e201b4790843d24aa444c2dd8a529e433c8492c91150b7605a48cc4f218b72171488b816923353b2e91c85b924752906345875e87b329041ec807100d63caca438eca94830f64038806b1e56290485a843f01f23dd485b806d208e16ec83681691e3a01ac0388f2b00da411c85b85bb20da05a4851874500de4224499854111f601842028919124a1c8c39d88db11b2225c43786f70a6617d427c84fb007e07eca0d93a49e3b01c40358f2b1eea01bc84480290036104430291ab20f5290603883d9216e16e45204a5582ee13a2520d48707b201ac0388f2b00de422407080cf09d61bac78e909a87b30f6421d94871482269452a4f1d84ba253252ac43b087a29548564ecb924201f44a64a558052006c0138a5520fe46fc3028e9b845e147c950841094ab01bc846825b129929061ec843b087a521c0368a410b72429c3a285bb20e203d452a8eb31d6a01bc84690a700da412c030891911f624cc210852b0a62107439d88d904020f6c167876721852906037806d2182423c82690af0b8a16fc8398ecb01ea3a6c2378a41217a417c25283d71e96151c2af844f0a2a214c8df878b274a420274dc0e1019e00a400d84e9082218e44934a41890a06447ed43d980d63cc4a43913b00d601bc791806d1e363c9c07080610b763c7c0da85b91e5e3dd424f843901fa1d141ec84210a5614c45208e9907b6024c04c80951dfe3cb478e855b1361) (ReplayFast.packedGroup 6 0x3be2369c75f01c2033c24486d309d126962218539028e16140e98013083e25b42c7875e92db009400d85bf0afa050c3fc490380da01ac7a084391e8d1fe60358f751e5d163e3ae89a50b8d1106036806b1e8210e42208f468a5b107c009807100de01ac7be8f791ef610e47c084418b7e1d142c7441f80e201bc20f8441087e14b48f2908923ea1d14481858f934a1d7a296c58f0ff214b4483c5bf0ebd14b63fc841f120e25b40388ea30a5a41b24b6c41f00e23b948c6490781c21fe406784eb0d8e163c2208041083e051c038806103a603d40db896d226228744c086eb00fe49148f08787095e0b3c483889092db06dc07a80e1019e13ac273807100da01844b6904702d23e0c4c086eb2172426c257825d00fe1e1ca4288912166024c849496d9e6a4d9a3fcc58f088210fc20f8071248242d419e91cd04b61fe2481c025003614840a147f980da01c488d890902d2467c3af85c11d45163e220843f083e01c43fc896d0b1e07ec4818efa92db01c485a89038e8a26923fcc441008210fc20f8013028e038406f80cf00e201b4030802723be44243728a53120606f4274923f231a1a443418489094e03d4141902d240a0b2c9a38291062e48722c7c441087e107c0a3858501c201c403680290e8a18444d2911b245a25b40de80f704ba163c3fc88fd0c96182c507868d0d02129c23490a4934b038406786e520e525b63ae85850b8e150a4a4c29f0151240e2e289748b1f037c06e80cf00e2006c01386e50cfe1a2434586db2272163a3fcc0e101be037406780710052006c01386410d1a1a0434784e908d21b142c7c283016a497493192130ff240da220c41f0026051c038806d246a42a488981bd0882494c07c84a10e8a4fac2c791970b821d7c4b6807100de47bc308922304ba0b1c4a4890322de090a4b6c07100de47bc0fd833d23952526038806f23de0b1c03087e52652210ca478093241a40cc157937a920701c403791ef01be0374067801b004e1b9c33f86890d161b6c89c9223050602d492b9251241a40cc0ff87f98ca61fe22c7c071246a1d14854858503a6150429085c6888301c4009841f246a42a42968013083e01c403691130b8a465c0b484c5246a11043a28529909a24cc266c8e10e81107e009807100da10ec21e84cd0a52107c8ef858f220d107e266807d087a10ec0a3801300da107c4a49114883f14a420f84dd0afe1d1482f875e8a53133421e843b002601b4481852912da05a4296911492db4bbc296c0e1019e14b4275490380e201b48ef91071dca47f2266c147002610ec21e841f099a1f7629789188a5b1d149744529934a42b2266c4ab01c2033c037806d220e445475f8ec1208a43cc3a288fb12661334275892f0e8215fc2e288e111b2436c3bf80f5036e249c30589190a5a14a4100833d0ebe43ac338825b141e1b62266c74509ba151429092fa883f10f421d8013028e0384067806d083e13343a285410a421f7448c852f12051f760a38013087610f420f84cd0e8a150429080e1019e01b43ee890394aa44523eec07d1292051a266c43d0876004c07080cf00e201b48ef9107099a139c2c7c1690b8a462a20fc06d208a14bc20f44cd887a10ec009814701c2033c038806f00da477c88391e309d2240c375921a883f12ac07080cf00de01b403090ad208a421c4d284e9037a17142df86eb0da641ac84c8fd302d2024c7504013803600a4009823d88221804525840e80273bf40a3858f1426133411e87dd0a5e169c255806b00263cbc50f84850b8a3bfc78f80ef12d9004e5098745028e163c266823d0fba14bc0de857f095601bc9a9841f1406121423d908d1d6a3acc84f90bb01320f5c0094a0380de01847ec8fcb1f9e11bc2e28fd71f8e02640b48ea0883f12ac2bf87dd037a1d149a98a0308de13742e280ed0076024c29781bd095601bc030864b0c9218143058e991e3201f40b49063083e418278cc06f00c23a8483a825f12113a6603780612106419c84e907902d223c49e893a49407280c84f47dd8afe01b47a4904a847b1334035858f07e6051c036823d0a5e3c6c4d2904a847b13340a3858f0956284c1f9806d0fba269482581bd1d323f64090c48b21b9004e163825d01ee0184750884300ea4d6c090842d002608f49b64e9987e626943a28a03213e18443af851f2569280e076803b00de4234030801b004e0974163841f268e41fc1458605045d1f7603584ab00da3cbc78d8a1f08de12140de8f2d1dfe038406784eb00d601bc791806113021bac7998f2529124d6c4d544cd828e163c2558a1300da01ac21e8f1b0a5e1f7420284cd0b4e4ad2266c06b143e3a640368f1b037a0184266877901e63bfc2458a028ef31de426944cd899a25b250fc09301323bfc23d8f2c92db01ac74c806d1e3606f40308ef90f4d1f762c7843d142601ac3a2814700da3c6c29780290036104c7c7851f228e287a2c7ca1307e6051c038802900363c6477e90b50e8a163c2d384cb256a147c501896c8b1f01c40358f2b1f061d140369047037a128407c806f211201842c78f7110861e9c3ee88611e3a134c7c7c6c70c953c762f7860520f600fc12d81fb0441163e2a3807100d63cac7c1874500da411c0de84a101f216140308f8f10861e9c3f288850b1e15042a1857d0a2a157ca3c807100d63cac036904700de))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c01e924701320f5ca45813d238d08ee0eb823b07cb038406785c504d3139c90784ea847709a4009806d11f61e1c3d78789028e10f401e806f00c2464488691e911da06d408c81550832107411d876e84d3004c0368147087a0384067899b120e139c24283e504d2161449b854287cb43640d08fe684d3004c47d87870f5e051c08c826923260f760de852f02a909a600981190f0e1ebc3c4803d028e01bc03088df11da06d420c852f083a1dbc8f5823b847622420ebc7870f5e051c21e843b002601b491c91070232075c2e28ecb231614bc46f41d7828e10ec03791e3087a48e43c7880d0f0e213c99a80e101be033c038806b004e13ac4c086c70dd60c8c90d84ad0c260b2412e830126ba1a94145947f2405051e00980e1019e01c4037806d028e075c27c91e52212059c1ee903f2482171427384eb13021b1c89886eb248a487416480f726ca1e3c4068303076a09a40bb43dd802601b403884f9221204640a3816700de47940eb803d0d36490407c83dd0f0e1ea49d2813d23850f7627c8147002601b4038910902ce00f40eb869b248203e41ee85bb248606f425085c1128a48741e383e50ebd2516038806f23ca018412e82c723610f760a384f900e2004c01e81d700da44240b3869b248203e403791e500c2251492181bd094225b490e83dd058e4d948d8878692db075c06e80cf1ec125162c2913a8d3701b4038910901c2037406780610b8a1a6c27384eb130240b423786c722621bac922809301da48fc03f921d059212a43c3878f112220340de830324860ed483e491d819e006c059413da37e142409e469b81c2033c00d869b08491fe60de81528baf1d14014801b237e181428f8411243e192a2c7c3c526560eca27cc1d7078a075c06e80cf03d913d617b83910781112606e80cf0b8a07ba1f2c0df019e00a400d913f06321a44347841084d3037406783e483af051c009807100de075c8c691750892461413484f909ea0ac44a2916889eb13e415a80710ebe121c24584f489f3033c00d80b089eb465c21f919e84d301c48058ffd004a03740c2837501be033c03883c3290245f49ce806f00e245d40ff82cb01da09a2224c01300e2075c03791750272051c51880dd004a4d94163878726e611248058ffd290206148be837528291126009814703ae01c48c68139146201bc8ba93650f0e1e3c40687890fb64cd4163825d01ee00f4067801b016202cc145869106020bfc1c983bb10621b1c037807122ea3b4c76a844922d20aac8be935d0e8a45ba224c28b03f6087c33c8a390eb50f76038806f142a47921a6c5a70ff1075e2c78147002605ac07a80dd019e01c40378025003606840c781d723ea40dc8ae80b1030a0a2c1ba834d26c20aa48e69213274a07ec16593b8869b009406e818506ea01c403791f5245a25b49b2878726e65204a09921283af004c0d0814702d603d403880cf00de01b4030801b087e24741a6910921ea3fac88980b30162122c3a2847b05164d4c88c910312da026424e936504ba1e1c3c78891101a075c17f434d804a03740098147087e24740c381a100e2033c037801b069a40748f780b3091a28743af434d836a004c08c80dd004a051c21f891d030e063c0d0816b01ea00f4038806112ea3abc756902d20661d1450e9353205225b49b288d70f0e1e241a6834b0f5e520446f9021012e13d43fb889109f211242eb83dc943b00a400d857b134b147c2074975819e006c05980b10d22037401292fd030d25b60388025058e0b2ca4091fe923b063c03880cf00363ff48ab8121016521be8da81768b1f004c07080dd019e01c4012858f09ce13ac36981770af6061c7fe46d381c2033c4ba914309cd163e06e802500e2004c0cf8ffd030e15dc0d0902d0ebe16e43a2858e833f033c00d80b30afe1b4a0a3c07100d6004c7cf819f1ebe051c035807101ba033c00d81a1031e3c4c7a980b30162408c95047f98b5244ea3fbc09703fe1dba0cfc0dd019e067a37bc029003615f448e441f858e1de2179c7110a4d051e035807100263e7c035807100da3d0c06e80cf0a8625640a38fb505e63b147af42f382ca16a449041478a7a038406784e712ea4892009c2f327d6038417980cf0dee13ac20f8013028e01c4037806d00d6018400d8f9f1ef23cfc7ce84ab037a14bc1e789810dd60c8c7c88613085a212450f8f0f0fee05da37bc41f002601c403586f71f3e3e7421c8fa28def0bcc9f5465d80e201ac7ae8f6308723d7a296c4391f010bce20f8013028e037c06e807100da01ac03080270b4e14b44d28a1d12da0bcc7d48f5f1e863cac2e2875f037a3ed49aa84a11e26024c02280f314a63e541638779268e1b2c14582911f723e2c32e828285e725b406e806d00d612ac3fc8f291e823d740de85c50ebe3eb49aa87451e2203cc43786f700863e247b782f30c06192a3fcc7f90b8a1d144b68a558ebe16142c747f9887212ac4b685a701be037403580610ff2240c7b181bd0a5e1d7c9aa8f1714a63e6477c8a1e94a71b9c94b4a1f81260b1c07887a6943b269420f801300e201ac7cf8f9d1eb610e42e28fa2934b14b42d3841f0026051c038806b036e26947cf8f9d095610e47d185bf140628743698f0e943b01ac0308025012603bc3d382cb1f0e0644509d4811ea1280e03580711f3e01b479f852f0956) (ReplayFast.packedGroup 6 0x1d1403791f10026059c03087ad07b6489c92c86110b661d7a1dbc1470406004c0b383b687a71124009820302ce051c1e983b687cb160429343d38026080c0b388fb028e10ec09e811903ae037c03780610b4e16e42df83d301ea0f6c8f987ad10de1eda1edc0130406059c3ee814687a701bc030919b22e606f4255852f07ca3a848c14203828e004c1018165027a075c9f5874500d615042be83db0cba16ec20d843907a63eba20dc5bb00d63f041e9c52f13ea0f4c3af43db8e8a01ac2e285b914aa3d92101c14704060ede1db85428407075c10187451265080e2d388fb027a051c009813901c201c4037806b00521ce448c89270a82106429785310afa149c39d870d0e2213f447086370efe1a5435a86bb125e24ac23686730d9e1b4426284390a5a3ebc10185bb1eb90d2e3469278827b075c3a28543027a004c0eb816506961bdc3a283db228e192a1edc40512290d2e22181d6827b075c3a2854103ae1d14009834b083e0f6c1f9813d0a52111209ec51f0026051c0eb834b083e0f6c037864f0f520f9420d89190b7214bc8bd9189202203dc09e441b8026075c1a5841f07b61d1420d441f83ae1d141a58147002611242eb841f02ce14ac20dc41b09da4de2295c16700de16ec48c852f23f646ac8ea441f83ae11243a2834b07e6051c0358445109a238475185bb1f8214bc3a08a20883b15b4279850a883724842b985b087b71d1407080cf00d6059c7b1899b120e1514275851f02ed0ede3ee89588697004c1db8165122a004c1db81a10695080e0b2849f087a0464163891d084214bc298852b04050d2e0eb8745069610142a0434b80260edc0b281d70e8a24cc38c834d12421bdc47d80fd036a051c24f843d07e60464492891908421064298852b0e76236c47088d911ca225c3f9883108360f6c023841d0696522c3ea81e703460ee21a5c06f00d60d2a20ec6f7036a01bc03583d921ba3c221ecc1fb07b10f6e037806b00c23d9c74e935304023dac16383da883723ec03082190bf2242433c8265083e098a1dbc147087a01ac1db841d1d463c1411d841a883b075c37b841c8f5744fc300864a8d371f8c12143b783ae0edc28f841d8ebe44fc30087450c950ede857802901460edc00d869b081d0ede85780290036103c26292ad25690d2e9a98f76840703f40da849f023201ac03087a5083a1eac9a28779265221440f3834b0d9a1b2c1db82fb031e0694507935d040621f47528ea7250521f622784510a9a21f432b4945a84e16c249bc55b030d24760da80fb269110763d8841d272123b61a493f68f571f5c3ea87b31122107620e81548a5b01bc035852d1ef50f9607080cf07c911e62df84ea87cb1d14375861108f104f69b287890f2a00f4054811926ca1e243d5803d00c200941f28291032e04f48b2948122491ede0da81190f6e1ecc3eb81e703420ed47f6902690df169c0da80f501be033c00d87a90f6e1ecc96187d70f1a079c9d283b5016602c426e831b056e46ea3dbc3dd211d1eb60da80f502324d9412e82c70f0e1e2c3d7933511be108420e913287cb024c1f2464f887610f401e811900e201bc0308f2122f2106c807809301da193c8b683e583f60f949d284192835193e076803d0036009c302813d045e1eb41458797119d106e86e891c87cb07ec12d809301da4e943c387af266a522c0aa841b018a090a191c5070e2d075e009813903ae285c035814700da0c8c79f843b087a441c1f28f4c8647004c0eb8167064601ac009813903ae285c0a38fdf087211247d144258a72192a191c0130c9e006c0148605082246fc28f80271eb1075e03581d700da3cfc0a387dd0646075c0358fa50b7644ea191c1d700d60c8c7d18147093e004c0368f3f0232037c06e80cf1eb623ec0da80fd069a248421287b302aa14bc7d2818f201a3d42212c06b00da3cfc0da806f1ef2018401288430596063c5098f86864701ac03681d71e7e24dc21287b70f724b0c45b886f1eb623ec0da83230b4e16e45018fa4864701ac0368f3f036a051c0378f7901c2033c038806109d626044c586eb06463e4425680fb0f4521be0a3806b00de3de407080cf00e2171427589810d8e262c19184ad2009109607080cf11da1714273806b03ae23b42e280e1019e13ac2128f0f249a21ba212c487084923b603581d7028e004c0368f3f02323d6c0da81550a5e23b489d442581c21092437c14700d6075c7d084a50132004c49b8f9d00920f3c0368f3f023201bc7bc80e1019e01840d089451eb61714275898b0dd621bc7c88f5101e206e49c8493781c2033c49b848111da4b224a2c09300de01ac7bc80df00c2009c42887950ede1fdc22881fb1f0e19347b6828305160a9c05480f11f2124de07080cf09ce23b6035806d03ae3cfc0a389190a5e16e47d247a993360384067848509ce13e637b875e83af075c03d8908847700a400d848b1349075e0a3843d002601c4037801b004e075c11d91df23d24e949b291c7244246fc302851f23b608ba11dc01303ae051c21d80e101be033c037823b23c64e949b291c124364e7c37582b308f3241c275423b802600f40eb807f0052006c4cd823b148e181452884108477266c07080cf0dd6294427441d783ae08ec27c8029003608f423c869b88ee1d7a27cc013028e10f4036910d023201bc8f487890f56)) (q (ReplayFast.packedGroup 6 0x1692813c01313d51b5617b83910da93cde1c881e31e6e1d6a811c2f50da1408617a865ca03b0bdc461501186da4c02806c8770a99402e2c286550d2a3caa802c2f70da122f644388bc9fdf0bdc17a8b769fd708641524fe9897611a27efc6950ed120de3b5883707f522ee27988ba9f83008401a840e9f7b176ca054e3d8e921d1c71e4fb9a94a4c3a7dbc2f527513ed617883b89f63004c4894faf897612f47954fad8ba21a5c32b4fab81aa169219ac333066a00da7d4c73b0e4a1c8c6364fa58e921d1c65e49af91ca26ba765cecb092d3e6e16882829f33039c2d24f9587c211a2617cc2f0cee19cc6184f939f2619dc3398c529e9b1d247a64f939d2e19ec62843d38e660f4a617cc2f1c4d21ee43d8f8f90e64b82617c67b185d3a3e439887a988f3a3c33d8679188d3a3e747867d189d26ae2b989aa9f170bc48c047cf8f9e06a27c4c5e70e2d3e0e08280b09f0315cc2b78e749efb01f40b94f7b87120b6c1414f778d1248927a4c6751e91385e2b98e169eeb15e427e805f00b6149a7b8c2f125113dbe7218c370f5a2e92506c68b141938ee2b785731c751df63be873a947f19d4a2e893a913b0fd44958a3f11393d9e0c383889ecb13cc72cc4f11cb13d8e39492ec9ec3093c31b4f5d87ea369a78fcf1f08d5142e1fa850a9eb322644154f5380be104a7a6c4f31e653d2e10d927e9e9319dc6054f4787b23f2a789cf1311393d062e5872124fd3cee46d930e9e731cdc1b44f3790624bfa2aec55d0e2d3cce38e94a09e6305d40d44f2f89ba171a796c86d0f8205ca795c72d0ed13ca602b80b887930fb41e44f2582ea1582790c6751e413c7e07380d51e3d3c8e70f867d185d3c8633b8c2a9e3f0c4c7884df78aea15cc6fb4f1d80ae02ca78dc1e128653c6612c83b8877b1f4c41881e107260e240ba91a3077a028c17282bc9e2f19d47114f1390d61442788c4b1097a1bb2784c50503061582782c4b108d13c069c285109dfb13dc94149df8026277a77dc7470b9a19d477cd2bb0be525ce3a385cd0cea25ca772c72f0c6d3b560f081dd16113b4e0a694b49d9711b425884989d9349242d649ef802627ba4dcc0131371279e00989e68e7b1c8c39e4ec585a20a2275fc679131d3ad69c6873a9d6719d48a84eaf948a1bb2756c7330bb618da753c86b11393a963998636938b05ec4e249018e4247dc4804ea3838e04b40c34e9d822213aa74cc4cb128929563a28f5a94a7044c18d4a51a55e1c5a526c0ff1f7d291e69994651a5d28c6a2c83bc89db13b43a046cd911e20c42d886cd078128862108616943f0fd496c4a1d885e18da50ac1e1142725c49394a1190460dfa501c1e11289280620a85f293f319cc74949f783be2b124fac01313a526ae0f081a893531c8c8b549a5841a0b6414441f3837e07ca4cdce970cf23a424c5c0f913ed1f3e38c87ce9303017c764497581f228422c4d0410b1125b604989aa929b03fc9ff4949837a40f24a3c4a3259524ce07c929c925f03dc93b43db871e0f6a0cec6850339010e02189488fef019c3fb48c583762312495c675128d24462bd8910843b00fc10e4925822651ba490c2d528f923de07e88f691eb12a447a48f3859a23ca478c06911e1112602f8448847b127411e491d839624da09ec1050279246616b9396922b07040ae4909825a2802480c6731201240e2b893e8919f03b446748fb8d024a6a27cc1cb09f1051e311814690fb1984971486f85b24a02426c46b08d213f41f085268fbb184c30847b7897e43fa3c0c7810e7d1eb610d867d27dd1eae16982548f530814129476d8cf217c2369d43f0cd1197636c94450e81193e38a83688c2329343b642f983fe0be22ebc38f27e916fe2df85d70cf2387a2ebce270b7f19cc33a8e208a5b042c18d452b87120a9c96a452987ea2e0203bc0770da113e609a89a8809b04040264449854e110e3028441840e08ba20fc4fd0ac1106e0e593ce87b715bc98643d38e2e0f8c1dbc5e7006d0d361ef8422847b0f44227423b8c4e26d210fc60500be08bc15689070ebe120427242038212023a0ebc6830bd2117c333419f86261a2c18d419d84fa0aea0a3c70b0e2208441698250827b0aa402c80b080c3025408f81b9266500a630989f8802701b40358061028e0374067819f002600a40f78f3680530384067802900360674273823d0279067621d843d03ae0374067806d033a01b4224848121b5075e07080cf259210f403680dd019e06760f790e08027067c0368061028e004c0eb843b087a0674101823b25f6087a11dc06d0af63d2c11d84811fd20644866423b80da087e0d08fee84070674101823b090e04f2101c0e1019e4b2486e813c833b05ac07a843d007a01b407080cf00de00a400d84e7027a43e420885ef0c0a43bc12d81fb274a1e243ed81a1043e06747f741d780c2004c036806b03ae068478041d780d60184036819f03ae051c369813d1e8e08ec1a6874526a63cf486e806b00da01bc79d8029003610443028f3904b225320cfc061028e004c10183b7087616fc2e2806d0ebe067c4cd90db03423fa21dbc20300c2075c0a3890713361102101c06103ae051c09e87450f56051c03084f9027b01b4481843b087a4452030c14700e204f4101843b087a0f4c1db80611e4216ec1ed8f3080c30edc0eb8147040610ec21e813d07a6) (q (ReplayFast.packedGroup 6 0x468e2ee8668a3431abc334441f8af2107a8cfc2390c39460e07b80828a6b178c4a844fb823213ec29a517f8cc611a28bac17b2711048e09181190a1945762ba94c4a1ab3de43098f9ea0fb077486a5039a94e1cea817c52f09ad3e9619083509c77326c10c82670575334e38b8517068928ae39b8a2a999b21742674cbd90a211424a8c68512a126ae1c989aa929b0b244a648df82ca237a659c67f22b9195633a8654993719d483e4be58aea38ea49dc67512752d3e34692c4808703c402149118d0624424cec1251229265601a9466847f019c11f49898e8e26224c9c71b207125d6032934489270194a4e449189261d74248494b8c2652249ac824691bf06d4898473d887e010404044d782d225d421e92c311be0054002902e88b31c6ca4d430586160c14074445788ae11641c78c6088b3115c1c9839918ed115e4ce845909ae21c465e856f1966115c66d8fa50e321d7c338873c8f031e0428648718aee45d222bc4d708b2115c4ce85c688af115c63b84d722fe322c29c8ca9196613c48c188710fde2a7422c8995132616142cf859d261603a46698b4f00fa2d3c1b883cb0c760b941858ccd04ca086c5f24457933a115c1c8894a88af2a740ee85391952135c22c899d0b8e166465e856d1f4a32cc278871d153a04ec286886d10ce1f4c0d780a31936115c33888caa31f017496b8142a2ff466c6598599197a13dc2c280e701a6135c4ca899322f631dc8bf8539191632a48c1882910e24c2c669863d233e336236bc1dd22f9135e64d84dd19b2135c63b86d7119220c48c7917f233f209c5a7519b8e5a505a8c7cc9b1326265485584d718ee0eb4630838b0dae23244188a9d230b07741dd46d789ae31dc8c7872d1936137466c84c50b721da434a91850dad135e64d84df09ae26544c9917aa31f326c26e84df09ae15fc2628995132645ec66d8cb30e7e23843bf918f18ed46662dc8f2aa32f0bec944518f99b249b49508be4881f01742075189865a0d028c1c45910ca21e44ce85c70b0a166465e856d083a152c1f983f5088e326ca388ccc933b15fc64d4459953a460c66d8cb30a7232a4278845918ee074c1c9899ca30b0bec5a7518388b231dc1c981d3134545fe1c583ab18c13cc60f5917a92972f943af869119351ae635b86b88e3f48cc9f44459953a07ac0e9899513260e648bd8c610b3a45fc386871f0e5a32cc66d894b0ad215bc65e8c9b08b2157a4a5c38f0e96252c654813b22fa4fa465e886d0aee15843e98f30929715f44a5875ea2ff0e64630838f0e96264c4ca81eb22f6167454e81e903a61da436084bd19a617040448563197a15bc8be8ca90a721d7c6598cdb0ce21c9ca62517d8ade13cc09d850d25ea0f6a8bdc3a3074203a28bac5990b8d45ce0f085730b5945be71486731c5545b6334886f0c6d45ae04d80a1092d45a62a490c89e9b15b47a651658f861e228a8c2bf05820c1c1444fb3864e5032359c6b322a21bb2150c26d05411ed63da8f5b1f663c9a8b1c40309fe149a8aec6ad0cd144e60509138a2af15c42d8513f81ce44fa8a8c2d105ae19a28a3c2d1050140f6068903ca27f0354189513b86520d0289cc3e1006d44ce5d282391c8944c608c8154a2570b6c144511d8ca609ca88dc3ed08cd44668b183689f6b0e447da511794862e4a875c2df04a13ffe2978ffe9edb11742474e59887e434271cce391cb23902197c737065e1c5a521d0eb1eda290c8d6511586d2444e0988716a1df0cac1968036865f0cbc88950eba1de43aa889c331006d440e25a84e6927f004c49f50f985c20942750c0671d4143d61a38345064e0dca879c90b068a0cac01b50ef84be09647bc50ed8716284a875d1dd14863e42094c12902561c5a870c7452471437616b831aa1b7132c6cf50958a0611a222bc495212a115c95b50cd88e61d7a861cd4718ce053455d50c198ee2b240a68d70a17b004c4b250bb8d961de285cd1b32392194c8e250b787be10ca26dc4db09c6515a32ac5cd0ca942d61b9833ea1671c6c75f4a218d2e2882857d38709a501de10d8076a01b403446950ad8e8a441a71cc4f309ee38e2855c4df09ae03a2854c14d1d79429618483ca876f17941db50a38e4a3d2a1ffc3ff0a4d427e02f8411213b00d41174f4b8b9a19d47a54fdf8b0a3f7a84dc05f0a4d42660a690d8a12719d4a314e8f89ee3a3a847c05f28d93bee17b877c899b21dc45d429591361332147c67d0e360a3c45888d31df622fc45086d1051a41f2147c28f117e225c45694bd052a41f2844d0890e81423607f86cb05924d8a844d27d29790a7644b8865297a0a742864e8f8e5605342c38e8ea10f0dcc95f508387ea36a2747ce8f0a9941fe03e826480ef19d417d80772979312644f8831077128060a6874522010a7609c9380851f1734368828f053a280483e4c47988e19cc33b8675189141f62e68656a0f752447bd50758e8e4aec49d50738ae215ac6d75067a79a1b62830c39105ee49b482383b8a0bf174439486971e4708e430c4e8f9d1e14d2790c4bb0b49143e82f850e9c633c847914ca5994a2bcc0a68e3090f713dc43d505f90d2226c49d4c07980e086c5ba487b8b0e21ec9c4504d90ee2252825c71b1df5263e38c898ea08f1dfc41650458e46463a81ec0e509cd40de1789266a0671a542c28f2aa05b0bec32e50298986) (ReplayFast.packedGroup 6 0x83c1a251b5895646d47ed54d381f2020aa66c43d08723bfca1a8fd2a9930a3412c8300a98f0d747e8484f887a213aa16c2cd04e650b435254c385a20c4c38a94c1854e0d12a5fc2d9297b0d647e854bb87a21a8e7aa8fd286330e0406a82db054e14ac18c864d0d7a1b1c3518fdc9437025c50d54b7869252be7e69487a7ee3f122acc05f036206dc0da81b31fb63f0c7e284b50b7201b404e812d0b4a4fec3b2855906c2082ca4354ad84b209747e48eff295752a4a1b8fd8a9535284a53d3711dfd528607f82cf04ba527621e87dc9f2b11bc7ca51b5894a127c7eb8fd9014246d2a4dc2c700ce4d043d2936303f207fc45b828b1f9a1a9418e92df0c9a0e047bd484f893e526c42788592381526e16486cb093e1aa2a48c1b102c1522e9fd8fc4a9131d9c7ee548787c600daa3fc613079e12b421646258c4a5332a3ec68f0c2951c607486b921ee12d43764d278e8e349a7fcc33f26023f9602d81429a132b9c7068df91aba1b5c68446519ff219427f0cfe1052e0a347f24fe19fc20a448734d278e921d2c693546fa40e3e724f8c0f913e247d2a33c59d21ed518e07694aa997b47d43298cbd10b523ce1a488f2a8bb5264a4b82be94070e4c5015459a692124ca22c015084d50fe0e483888b87170c9d75427820e121c881541ba836077c0ee8b76a83729a40f08a5ca82f04cc0c25415821a4eeaa09c5751829154623b85511359249e4938f0aa81707841ed52f18e324a22935c38b064252ea8b5c38d04da0bdc3c250798d1a41e289bc4f302761432512d27325e249aa505c68727b527ce51290410aea15cc4f98a35141528962b9856f226e28d451250798b0210148b54a31871628c2828c297052241e23fac6850fe925ce38d8972a00719eca244ffd81b6035c82085390b493dae2b9838f0e9607845184f0d832e400a785cffd20a13c1e7858f6b1e0e0a347864f6b85220a5c7b54a038ae6280a9e5c0d901ae00741d94f858a46104a777c09f013a3bba7b4c8f127962312785cf0b1ed20a7c7c242f38b0210141798b4e9f131ccc7c453ff8e8a43629fac5730aea3442921c0330a064414921855ea7d715cc6b353e38ade15cc6924d778ae615bc6bb53d9813e0284065419d84fa06749e9c2bf020a02ca112c5e1044a2d3a739c5730ade39ca9e8c7470ce653129e6d2bf2276016c9c053b9888e19529d8d01900394ea62ad92a8848b07ec12d824491531e0c45453a3a7a20a129cfc78700fd4e5e24290cea72703e439e51cb840e472a83ac67520e94e360b1803104ad48ce07f9232a70b09b41bf53838d0a178c334538184fa09fc1174f238e523c8a9bcc5e30d7619a29aec39325114d663a5838b251147563a591d49c770b9471d492392461d7c29e858115c94d5616f9317049e083c19f535384364f529a5c2df134d4c36314861f150142c61f6855708d92c263a491da95030da40e6911502b9106e882841b0abd248e572869115021a0c586930d161e248c8588b0914d2086c17a93d5113e20141508aaf07320e546248ac285430e3415053458e2e18dc999c21126651b3e34a86cea6670b7c1af824ea63b015405c530d8c7a150a97dd2b90c6d0a5610d829527a9248e8588b091246277c338867d0cea19e45408ae5161a2c3c2f186bb0d5a46844b1845b03a2509452292f6a5eb0cac19f50b18c764bd48588ae4a5eb1a3457252f38d763caa977c4c3097640ea7a1c06300ca01a47a152eb80c603dc16287a2a5d3496412f9260a5c7485479552cb8aee061a4dbc3d108a226dc1fd512da5b213c4975455d8aba0e22659c5e319653fe6965912d1ff14b5e093812b0ac1422e26e908a8d5b1ab481d52cb83423fe27f9c1a1031e3fca3eec4ad0fb94b160768082a56b0b7414452ad8e5244be11c8fa4a0c712cc21a47858f0a49aa804c71d0aea22c21cdc39b247d3fee7fd8197031e40227fdcffb034244ba828d0511fa9401e8038fcaa0b3108c0119298a0a341b40c89058a00f41440c890629ff3401c0c78ff8a25b065c89649e98ca627a292cc03f24b14a7601f8080823f047c0aa529ba9260a0294bc1c9070a02224d6c4bb13594a06106927d8c52094293bc5490b21498ea4992dea4c34e8c17f525d8e72192a92dc6230e2d496612f807ea4af0f5c2528428a4ab00ec04052538cf619e460e52518e4a1c8c640524d81a203942744f9589623e52916c01f24594926190837aa487072c0c2523f839e0582919c2c9263a253234dc2cb0d3548b60198410a45305947e85227812e0b14146931ea44704340475213821a13ac3ce84e50962125a16cc20d05b2093a907d3e3241b0c9c1b5805b0681468e008801726811fde34091a28d371fdc34d52038d160aea8ffc461220947f62bb85990ac147ee1708254a3ef161c9c151f5893a13428f9c573089947c638885610aca0fbc7f44f2d9e5a1442788c4bb08cd1ac678886b10ccd47be3588668a3c311942af51df86d64c028edc56f23ab0e3c45851cd86d61fea71dc5cd113622ac71d85f2a397017c89c51c9a5e615328e3c74b03be0e3c4a251c5971a2e3c34b8b90a38706fc04e81112695470607f93d28f43018c3d051bf8422094a8ddd13b25bd46d6086806b03a24f628d9c09f05b203a2142c4a507ae109a10ac2850502085433351b1837a4ec28d5c107096211d4059802308cd)))) (q (q (ReplayFast.packedGroup 6 0xc6a90ccfcb0c5252628c1c01502b9458612e9182a18b127c0aa8ff702d23f447e1835b247d055e0aa806704063f1c305874500a619247e986c702ae10e47ed8941271d1ade171806b002a042c1e190c506361adc07448f384b250dc7e447738ee606dc7e394d9002a492a3b9c43d02aa12b403482cd012e1e8c44887a725861e1c42491610ee6184c7e594970f563f241a4803f010653847e1852f288a46c23b9c097059a12b48b0806902aa1e9499487a7109210f400a87732a063f0ca708fcb11e605828b0c06902aa1e9499487a7109210f400a860b11aa540c00b8fc302c20d2412494dea23b194c35550b1859a44721b7c60b211a3f2c16987ab06360c5ca2e868f0c860dbc7e8508d8c2652220abc2031f8e220c7eb84bb014200540ab8fcf02164f043708fcb0c263f720abc60b02ae4dc47e482591f96023c04680d329ed055e1018fc729b6055c94082e50d8e182c1018fc711063f5c24f815500d201ac10c908d22c23f348588fdd0c2652647e550b181a612ec36d866321621d84a4982c10505423625d80a1093e01a400a80e9211a3f2c309902b1fb9423600a91b305c23f347ee8097051a42328b0c097051a4d8a249c493084d3d1e1018fc701f6536c7a38157a6e23f2200ad219002a45847ec94e31faa039421f950e802b45847ec80150942055a00ad219002a0254a5f401583863f1c8b08fd902aa538c7ea80e5002a3f74313928d1fa60744a838fdb0e7a16a42644015a2c23f640aa94e31faa00547e5806703620394a8382cf10861e2c39e950fa1fe3f4a0aac0f901fa0552a82c2031f8d538ea71950eaa0310e490054e3a9c614bc0ab54e3a2c23f640e18fc7093e03f426b9219a4323bfaa0fc4ab29c63f528b0d16124463bfa8b0c0151f96019c0d881c303920744a838fc71f8a3f6c07a8095283e3f54a718fd122c20d347e78fd3058e0974020933ea9c712bc25394e2a83f07247e2809503863f1c07a81d11fb607347e1941f2a0e00547e581b101c612ac29783dd1d423ffc9618fcf05961e347e693a51f920a9c8d354fda9260a22a6ac0fb01ee05567e382031dfd053e07b9258802b0054a6394d4802b4864a828fc31dfe005407a8169029e3f74a8882051f9200fc03f87870f5e06c40e494fd283e05520a7ceff02d203d40d8950b2a02544c0018005007e25d47e482c9059a3f3c0a78fccaa27541c00a80f52a024cb4a5fc1c91f89005690c8eff2a0e005290cc0d1011d0056071801500f752f412a4015aa1e18a47ee862f1faa12b477f807b002a055e0e88fda80f73bfc06880e3049e0b641028fc904be3f3c90c8eff1fa2097c1e18fce802b3f542978fdd0c1606c41a481570f722124a81842d00f6004400a8975059a52faa88c0e324f9541ea8895071f8d54460b4950f839a3f0aa86c57d0a4d541e0e095071f85542e25684a91faa542695c8fd6aa0f05a4a82c1c31f8d540e297842aaa030d24a6ac0e329aa093a319c31724f613aa1d3c2a7062d083e1a4824e829f4c541d3946a804f08347e68097040a3f247e1863305be14bc7ed81d103f2182ca7e8fdd095a009c1078fd7029e3f641aa81131f8e3f3c12f9268841f0354106820f0bce00d47c485570da642c2013cfc91f8614bc7ed81f9005a009c01080e9096a12ec7ec8fd7029e53fe94c8efe829f0f5c034803f276a24cc420814f0edd53f63148035136a53d47ea4633841a3f341028fc9006a00b401382cd1fba4a748158fdb0a5e3f5431989b4a53b0b347ee82c51f9e18a494e54bfa97e3f32a7dc2d91f995386169949704aa53847e454f9893a0f4422854f7804209420acc00d001e0562526c6cb149953d629794e58ece3f6a889c12f22254a760898fd929ea042c77f81131fb2043c7e394e51f96034c94e8fd529ee094294ec10f1f8e042c77f8169036a025c03181131fb203ac21e84d70a5e4a747ed878711220b34a4454f7806a035421b54f5893a127c7eb93ab1fa9539604b82cb04b6539493454f3a9123f6aa00c16929ad4ba6162828d25d2500413854f18a5e535a9c7c4a1271d53be7e8933d1f9153b63268288a9d701ac08580e8a9d31b1c18a54e7887a16e47ec53c9858e0b2c7e793c91f99539624f849d09463f54a71cfd71fba189c9d554e184b6537e7e8835d1f9550461f19410a7333f441ae8fc29107522c07e8069093a02642db8fcf2502220ca6d8842a4ef04b49cc51238d965222441c49d26b60a1407e806901324a048918fdb036e16a429787a31f86220c48492771f89448e89194db836a06cc7e189091f89448e94080690132127407e939110a2224424e809926e23f247a38fd529b6169c029808f1fa6034406a912304793d1e7cb860b0c5e3d1aa6dc49d10b2014c7e98439099d4a0616182c5058e0b247e68fcb25023f72a45c43900a63f4a351c2c7093e01a407f80d5098612f47ed8fd70132080c7e381b70b52224442c948b08721a8aa45c49f099d0d8ea6680691f9e03fc12f803f01061e1c99a83631f960b1c0fd94a104823f741a484c3097a3f6c7eb9485271b06f40dd948b1f850d8ea668fcf01fe097c01f80830f1e20343c3883f29b6182ca6e8fdd098612f47ed8fd7050a14bc7e18363271953767e7825f01fe0b24365949906020a347e654dba76a3f5c25e884f1fb953661e18fd0a9af058c7e154d5840a) (q (ReplayFast.packedGroup 6 0x9160338fc3006609140de81b91fb63f1425f8133026a10c2122c0671f86091447a8fcb1fa2231477f87c90c6a182c1a48065018200cc00f80250056005449085331f9e239c1e18fd90766055439983350632096c7e486210c4e1c5c7ee81351f8a02543d288b70d5619342954319806600ac0338fc3048a030431a860b0f92231477f8921069200547e885331f9e0f0c1d988e71fb205540328a1b1f9a4fdc7e2809526821e940fd88b71f920c642174533806608ec06094d50f9218d430588c51dfe097450d8fcd048a0d247ee902f293614cc04a83b5290d40be7ee80330d96108c7ec4533a9aa526c181800f0a66202a490c2d505b63f3c7e694d504ba286a47ac62f0c69231600f808c8f9300cc24d842e8f8f50947e647a3804a00ac90a479f82aa134231ac033086509160198433230e12fc7ed80671f86126c0de84b31fb2055408b80c109723f5c04c897500ca1e9499480d5003e182c94c8eff02d23f447e3862f0e8a3f2c2a1854105f2091c12285c10a023f3412e8fc90a4e11247e740838106001c120445583ea3f1a1aec25d29fd019e22a806702630b8c7ee406788aa019c16a8fce80cf019c7e58031025e04c47e8835d04a618b492d406788aa034c00f806704ba52b477f808b1fa90e6ea6a861307b252ac7e440678066019c25184ad1fb2108c7ea406780ce53541cd8455025a3f1404a8131025e030401987a52652039c16d8fcd03fe00a447a439b88aa039c069812d1f8a04c40978033004a00ac00a81bb03663f6c7e3902b0406248416f8fdd1dfe3f3c7e584311faa52847ec839b26d11156098812f00661e7c47a84551fba1f240158025002a1e7c07480eb0c6a3f2c0968fc50182184c25687c71f8e06cc3d147c781d6080c1aa94cd0fba3bfa3d1c095264e0d24a2144558f9200ac01280150f3e03a407586351f96019c0968fc5012a04c409780c1022e00cc01887630ece1c5c7ed81bb0f8e3f5c25394850a921e8c3d287a7100e4cec9948857118a0dd422a82891f9a286c990860b06921b141d986c7076a0c241818fce88ab19342f184548f931e7c098812f00661f2447ac4311fa91f260158025002a1e7c07480eb0c6a3f2c033812d1f8a0254060811700661f247ee8613295a12b47e794eb1242044c77f8fc71fb206cc7e887a30f4a24cc9b7933b116e3f5c1ba81810a8e1aac326846c8f9300cc096812f02621e7c0158025002a03a431a8fcb0c4a40bc07580671f8a025406087630e2e1d9c7ed81bb0f4e215c8b48fd70f8f197c9e4479f8c6a3f2c033812d1f8a025409780c1093653043e491650f8e3f543cf94ad1f9e3f441c4936e8f8f459431a8fcb29821f247e681ff09360354033812d1f8a02540608117097e12e42608fdb1fae3f740dd85490ca61e9c3e3885706ea23d4a5d8eff04ba3f449b78fcea2cb18d47e594c10f923f340968fc50262531c7ea84bf097213047ed85671fae3f740dd85490ca645945df54c7a98e3f6431a8fcb29821f247e6849b00ce04b47e280950182537c3cfcfdd098612f47ed8fd7037615241eb879ea9bf07fc24d812d1f8a030400f80290c261fac50d88490376537c7ed83d729c312ec7eb54c7a9821f247e6849b01aa18d47e5812d1f8a030401584b323a212d47ea8fdd1fb6184c0dd8a1aa98300540aa8fd929823bfc07b80f51f9e3f1c1e39368a98305549118fd88f931f24a1b8fd08f93126c06a86351f96019c0968fc5012a04bc060801f0f461e9442187a726764ca445b935b10ae1f247ee94c7097212c47ea8fd90c26537c00b8029295a3f3ca60864d0d4a1b1ca6c831aa98300c4a608282a9bf035446a94fea98f04b47e280950182126c31a8fcb00ce1e8c99d87a710ae1f247ee884326b6035408b801f00623f5c8b2828906ea23147ed84bf096a3f547ec8613276a53fa8b2cfd70936025406080670f4e215c32691650a923f6c25f8fd507ae11428b2c49b08a51f2624d81170062130426184bd1faa3f6c7eb8549118a0f5c3e4445588aa0f5c8b253c988da11a42bd8560a05f40bc7ed84ab22cb26d47ea502f936a3f5424f8fd9205e12947eb502fa05e13843578fe8a05f1b143b0c65f0ec21c5a3e2c02500560054075815501d212dc7ec4635a98e1f12318c6310c6a1c5a3e4c45506ea53b23e2c031049d030606082c30062093ca5e80c0818710f4a458efe818302f416181170066007c012802b006200547e582cf058e0b2c7ee8fcf1f9a030449094eb1f8e3bfc0618375066a0e147e287c5050614ac5228fc90ece1b147ed8625026214147e1846d02d23f5c9d2916511891f167e582cf1fba53947e582cb1f9a0b3c7ee86631fae193406183851f8a0dd406481170a9223143e4885708a50c2e87f8fd481873f2c1638fcf002a00ac16180c129d63bfc01289211f8e03a49e48fd905963f341678fdd019202f4019803105124b7c18583b306621d9ca6d86bb1fb604c44da8fc3205e3f52060cfcb059e3f7425e8fd709823f541eb84c31fb600949e48fd905963f341638fcf0192031406180c10586045c01886bd05060a241538375070a3f247e281fb0a9223143e287c90ee2221401f85911dfe16a4a8253c9859e3f7400a84b72791536e3b186610e2d52fe3b4870b0ccd52467958372a86f0d6ca48538f806a10ca9b1c1b7271d1ae616b86b9073e) (ReplayFast.packedGroup 6 0x4e34218c1bd27310d5e0b4939882631774304407b8262043477f82491f9e1b7c7e882f900f63f2c12e82c71f8e535400b801506ae182c3138fd50e8a192c218861108763f4c3028fc903f6090c99a878724b205a41ec4431a83e53921abc6df27423f4203dc0d30c5201ea098c4b7002a04c41ab435da9023f12098c2491f9e0b1c1ae8fd105f23f1ca6a86df096e005c00a874509d619242dc860b0c4e3f6c7ea941f036e04c429783d982ba3f0a1aec4b7002a0c647e5825d11e63bfa1abcfcb06330b84314896e85f3044436f84b727f1095e1ef823a84931b7c25b811305ae091631984e88467044c3af8691062d07ce00b918283030b4c18c41378c5e04d69c7825081831a141604067902e3f12028c1b7290900a61ab8fd0802f00cc1228fd500523f140998135002e126c25684ab094a3f747ed8fd70ab61d842364017826e3f6c00b815529aa3f643d18fce802f09147ea80671f8610c47e581371fb600a47e280250056005c0da8fc7040616ec3b38eff1fba014482d8fd929423f3ca3b83c7136501462dd80d3074207ca00bc4311f9609147ea801705aa0b6c1718fcf1f9a3f7404b81ff0c2652b45074017802e060417c8fdc802f019c7e184311f96005c7e88349048a3f5409b8fdb00523f1403280c1002a1e9c9c8882526be4234124823300a23f3c3b383c31fba4fdc1d98fcd06ea09c4354828b29d101461ec825d00a109262188fcb00523f140338fc300ca03040188a1b26823f340fd8385063a4fdc7e4946b05160ed498f8fce802f04dc7ed801729110146a538fc8802f095c2188fcb026e3f6c0148fc5048a3f540338fc300ca0304012861305f2210c993935b0fca52b41248fcf002e07ec9f284291f923f6421e805085f309147ea84311f96184c34a81371fb600a47e28033012e02640d58fcd1fae12ec2ad846d0cca3a9212bc4311f9604dc7ed80291f8a09147ea803301ce095c04b80991f9a3f5c16e855b08da3f7433286131d4a06aa12bc2571f9e034c2188fcb00ce3f0c03280c1003e210c3f282f91fba0b747e6835d26410be61228fd50182184ca56824684af10c47e582451faa019c7e1806501820b5c1688fdd1f9a184c04b932505f1083e25d93a8826f00c409b8fcb05be083c09b8fcb05be019c7e181bd048a3f5429780291f8a04d409980c1022e00c48d887b9109214b49b68097013200447e68fd7085a0e1430589a504ae19941b287168a5b00c429981598c16094209bc531026e3f3c1228fd50a5a3f7430982d500ce3f0c0de852f0182045c299815926d914c609b8fcf0a5a16141a48fd107865242296c1371f9e005416b81810a5a3f1c1e3924a830300a47e280330062025c04c8fcd03023f5a296c1371f9e0b5c3e280671f8606f41228fd50a5e030408b934902d248a435b8efe826f007c09b808d1dfd0e6e33192b48403184ca568130826f53540338fc3037a09147ea852f00523f1406080330062097409886131fba04dc04b80991f9a3f5c16e8181897a198c144818308d904de0338fc3018206f47e882451faa14bc08b934926da05a41a48fc7078a4f72098c847234610b2014c13100523f740338fc3012a09147ea80c1004a00ac00a82d70f8a04dc07494eb021e044c77f8fc71fb205a424f8fff29c904de0148fdd00ce3f0c0dc8095048a3f5403280c1093612f426184b70f4e3f5c7ed8fd9109204da098c0291fba019c7e181b9012a09147ea806501823f3ca6a81810f4e212409884bd098612dc7eb8fdb1fb204de1eb852f0186109a098cfcf29aa019c7e181b90182025403281810f4e22149c8935f026e3f441a4813100523f743b38fdb04023f342188fcb03fe09147ea80671f8614bc0148fdd0372030401980150b2a164c2a385491fae11b4233864d0cb609d41ba83b3078a3f1c3af85a908e23f62100c2451faa019c7e180291fba3f3c3b38fdb0a5e53540dc80c1012a01940c087a7110a00cc2ca85470a923f5c331846c830300a47ee82451faa12aca7241379f9e04c42188fcb048a3f540338fc3004a00ac00a81370936127c8da80e906aa3bfc46b8fc6826f3f3ca6a80291fba019c7e181b9012a09147ea80c1022e53d49b64131826200a62188fcb00ce3f0c0dc8095048a3f540608613095a00a409b8fcf0736248477f413785aa00a61228fd508623f2c30980671f86045c012802b002a04dc01480eb02aa53540748fd91f9e12d42588fd11fb63f5c1e193d71ed100a61228fd5095a10c47e5861300ce3f0c0dc809500ca03043d287a72652212410081811f9e52b41cd80291dfe005c003842d029a4cfa0c0c0671f8610c47e58fd1048a3f5425681b90182025403287a710921e9445b93910f8604dc3098117006600541e183b306ea1aa435581810d8e19342a3852d1dfe0c6c52980d51fb211b49da8fd6840309147ea84ad00ce3f0c0dc80c1012a01943d388490f4a4ca42188fcb0c26045c4ba9327049252b400b81fb1f9e10a47e4807d00a3014477f4137848a3f5425684311f96184c03381751f8606e404a80650182045c7548eab06920cc409b84ef0a661e943d3897526da4c9c99488490a6252b4124801703f6080421487ed20fd14ce1228fd500ce3f0c08b802500560054075815501d23f6425a84b11fb625247eb452b896a16e42d2443180620b7c18cd4bd049d))) (q (ReplayFast.packedGroup 6 0x5403d8fdd028e0b241eb84a5013253540088eff00c6005c00a884326b6055447883630859055616494d50132004477f80630f4e215c89088070f0e005c00a860b291a3f2492c81551f8e0d5ca00415585924da41da83030d2e11420a3c431037a535a09bc029026e3f540a3860b0c523f74008884f1dfd051e09b8fd500520b940088eff002a52347e4803f04be16543c7880d29ba0944296896e826b0b140ab40299f9e00a409a8fcb05a604da09ac1471fb23f3c0148071002a08cc09a84a3093a3f747eb82d7014203a209acfd11f9e04d47ee83c30a6504d67e78233005201c400a81351fae028416a80e8826b3f3c09a819f1f9a0b2c0a38fd902aa004477f806305a2025c3d3882522390b46119819f1f9a07fc7e88fcf005201c409a8015018e0b541e180e90a660c6c18980a11fba1b1c1458fd70ca650b2119c19f1f9a07fc16580111dfe3f440a38fd902aa3f3c014813500c6039c24d84bf097213047ed8fd71fba08cca1b81bd1f8508ce32980970f4e1e9441287ff0d4a42c4363828b062d067e0088eff04663f4412d8fc91f9e0f0c0cf4233828e3f640aa8fcf005201c409a80151fa20b449e28233093612fc25c84c11f923f6c7eb8fdd03f602644fd82cf26520e9c9a042d19fa2051c7ec81551f9e00a4038813500223bfc03180151f9a025c16589cd26520b5416880e9093612fc3d28fdb074f50dc4008fc285a33f3405089531fae1884313866f1fba194c4aa4233828e3f647e7802900e2004477f8015278a0e9c22484b90d8e3f4c7eb8041087e27c20a3cfcf0dd600a4259807b1fba005403893c51f9a0b3423c8925026a1d7c23984831fae3f4c254865307a2114442a88b70d5500a609a8fd50052051c03d86eb1fba13a423c8455046612b40088eff05a23f343af847309063f5c7e98653087611449e3842888ab0f5c1e78fd71fa60c6623784e8828f00a47ea813500223bfc7ec8155087a127c22a8fd7276a4d6c42e81471f9a53642a886c709a1051ea6c826708aa3f5c7ea80111dfe3f6421e8029002a183c7e5814706324f0433789e91fb9183e09a80111dfe4ed4420935f03fe14cc7ee90b105aa4e7222ac45529b20b5418d4551802a183c9e243a785a20e9a22ac029002a02849e08fcb1faa3f441e186e11fba3f64373875f00223bfc16786a304b63f240cf8fcd0ee63f6c09a80150aa23f4c2d990c508a9067e1688a2e80533f5409a80111dfe039c24d819f0eba18d4a6c85331fda0c6c7ee8fd90d8e18cc7e5814728ba199431686b71fae12ec7ed87731f9a530c01487168d6f004477f843d02aa4ed49ad885d09a118ce145849b00223bfc16786a304b63f241538fcd0ee607fc31946a380223bfc0aa949c8ccb0b6498a82be8c6b536489f419f81ce1d7ca6c819e8c6750b47ed865329c1165621e94d2826b04d47e5860b29b214cc7ee86131faa4eac2ca8fd90dd6249494784b3062a11e47c64595a9b214cc7ee81351f96184c7ea860b27563f5c254809900e20b3c0088eff00c6005c00a81550b2a0b449e2819f062612fc1538fdb1f921d7c12d81fb007e18cc421933f0fca0904925834928023f1a319c1b71f8e17044d9459582aa53642998fdd026a3f2c3098fd50c164eac7eb80111dfe3f342ca90b71fa5165632984a9008210fc1e889b7197a17bc85f45338dc24372249c2d5062d0dbe3ef878e826b182c1699497293204d47ec86eb062e0afc3478644826b182ca4c8fcd002a124c7ee82d312de04d47ea80111dfe1dcc7ed836f0dce14cca2e913e8a67525c8e687aa89270b4c4b780db0f5601bc35c413585a604d2108c21104a10d8e9cc94f082af0a3418040c38592210a008c0c31fba00447ea823b00460232008c0c31fba16dc7e7928124463f640aa82031f8e07cc7e181b500ca127c008922900a64dc47e98fc90872124c421935b06c6164c7e5825902ad124e04b89411f9a096490c4011a4463f641018fc711063f5c0f98fc3002e00442978fdb0926025448e8fc48927080c7e381f31f86488c7ec81550b6e3f3c940849f036a0194421935b0926297c1b193711f9609647e44493a446522c7ec401184063f1c0f98fc324463f640aa85b71f9e4a0424f81b50022522ca2c40118b6e3f3c94081f31f86488c7ec849f04063f1c0da81550022522c24940c38b6e3f3c2ca8fd524463f642998fcb295a030a2cac595013254222cad2231fb2128c2db8fcf0b2a3d1c7ed4595a4463f640aa84a303e63f0c03285b71f9e4a041018fc7036a1b2c2d487788b27127c21c945e8a67127c2db805306c63f3c7e9935b087221748e040c39faa1b2c164849f02aa030c7e594a90c263f244fd87eb0fca209440586a506025324326828b1f9a4c8c1c083448187030c405935b06c7127c0478053011a034c7e9802108720f3c128860b0851030e4a683b51fa20d649ee40839faa03547e580831f920d8c7ee94a1011e3bfa041c2c700d2055424d80d5002e0054a548fdd097a130c7eb8fdb01320f5c06185310f4a224442193290f0e4d6c21394f10692020c9a88efe8a6306f40f98fc286c70b1c17284bd1fae130c7ed80c30132055424d80e7002a1a8c77f803f06c61e840db8fc68a5b3f7425e8fd709863f6c06183d7013201a40aa849b002e00541068fcd058a14b4421935b084e53c429793988a5b) (q (ReplayFast.packedGroup 6 0x1c7e480111dfe00fc00481f31f8600a407580d500fe05a47e3835500f616541858fd2800f00240f98fc30052033c0088eff002e067c0b48fc706aa083c3c3807b1fa6001c3f587e526522124119809701323f348e58fd68467004477f802903e63f0c0b48fc706aa01ec7e980eb00c6210c40082331fb61edc7ea843d289e1652003c009005207cc7e180111dfe067c0b48fc706aa083c3c3807b1fa6017c0038fd1078a09041a493dc800f004477f807b1fa600a406780cd002e07e400380370b2a0f7c7ea420f80223bfc0f98fc3033e3f440b48fc7078a002401480eb00c6005c99a800f1122091c0dc93211f8a52047e6400f812e02540078fcd1f8a23b4120419f801207cc7e1802901d6004477f80631d523aac0a98fcf041e0ed40cf87870f1a1e3c12887d9101a3f1c17f8303036a079c33d88910ae60e5404a8ff0833f002401480eb00223bfc03f82010006067a128c3c51fa1083e0a98fcf001207cc7e1802900223bfc05f819f037a06d47ed8fc706aa08043c88861041e3f54a509488841f00a40f98fc3036a3f1c1aa81bd1fb6083c891879e841f00a40f98fc3036a3f1c1aa81bd1fb6004477f843f0f6e3f4a100c02903e63f0c0da8fc706aa06f47ed80eb00223bfc39e80851fa653343db8fd4833f054c7e7800903e63f0c01480eb01aa004477f80631122210c99f8ea10f0e1f9400380850486108430584351fa902fe0f98fc3005203ac0088eff012e025405f8fcd1f8a23b43f44153801207cc7e1802901d6004477f810f1f8e06d43f48fd106920f0c0068097012a52ba006c1f31f8600a40878fc7036a044c7ec80eb01aa004477f806311224cfc3c3804102a60212004c1f31f8600a407580d500223bfc031825d04b63f3c7e48fd10226043c1e18fd91f8e05a40da800d1122210c3c3935b0e7a067c7e98009000a25d411c88d5061500360f98fc30052043c7e381b500223bfc0b48097012a52dc006419f805203ac06a80111dfe1cf404081539fa610f41854147840a00a4069824e826f16ec1074083840a5042006c02902263f640f98fc301d6004477f8097001a3f340a9844925863f4c3c6873c80cf1814322402981063f540a38029097e14c47ed4029828e019c7ec80831faa01c409b8fcb0052004477f801503e63f0c0dc81bd036a3f147ed8fc7284a02748158fcd1fba1b2c0cf8247125e16eca30419f81063f540088eff005204dc7e5825d028e07cc7e1801500e250947e6819f0f0e4cd4990815114c9067e0338fd901063f540088eff005204dc7e5825d00f6543a0a3c0671fb2051c0418fd500e200a409b8fcb058e004477f825d29aa00540cf8fcd04023f4c020843f0f4202647eb84b9284908060418fd507be020c7ea842f00ce3f640a380831faa004477f8029026e3f2c12e94d5098212e47ee8fd70d960264219860b2935067e0338fd9028e020c7ea8029026e3f2c16380111dfe0974a6a8063012e286ca4788430c1622dc3c5807b1fa60f7c9d589b51fae3f7432986cb0d4d01ee020843f29a5019e03d80831faa12cc03880111dfe00a409b8fcb04ba535400a8201284a3f34033860b251e3f4c020819f10a61e2c3f2807f048e4c820cfc0831faa12cc033860b086e0f340cf8fd71fba005403894251f9a194c0a3845082ff06d47e34067833e3f5c7ee80831faa12cc00a8071040250947e68653026e3f2c0ff814700520b1c0088eff04ba005c4e687e326be214413a837508a6151c0bf80668403020c7ea84b3028e01c401481371f960b1c0088eff04ba535400a820114361f1a100c0831faa182c831419f8106055e95c8fd4828f542c7ee80831faa031e31394728107005c00a8083018e051a041c017002a08041a494d7033e004477f8029026e3f2c12e82c701063f640ab94d50c2200540de81b51fb63f1c7e894e722a9091e1a48017002a0524a6b4201833e020c7ec80111dfe00a4a6a81371f960b1c12e815700f63f74308843b1fa6091c3f58825040208cc4a58fd709623e5418c864d242d08ce00b801502960f62100c1371f96020c7ec815700223bfc014825d058e091c3f58825033e535403d8fdd0c2210ec7e98017002a26147e485591f8e05747e181bd1fb6508494f419f802e00540a3c15d028d055e3098154828f020c7ec814702ab01ec7ee4147828e182c0088eff005204dc7e58fc301063f64163825d29aa00543ee84ad0402004c50d852f1f9a3f6c25a9424828f3f0c01481371f960b1c0088eff04ba535403181471fba184c256820103564d049938891000e05349cf4147810601ec7ec4083882e00a409b8fcb058e004477f825d29aa0054a508083087a127c7ee81471f9a027c16e80e900da3f0c0aa88fd00c6224442187a128aa1e1c3f28007010a05341204147826e3f2c0088eff00520974a508fdd082e020c171814702aa3f0c9f6809d1f8a06eca724155837a53920a3c1371f9607fc04b849f00223bfc21e8029058e0974a6a8063002e0054448884328aa1e1c3f28085048205341ec413785be01bc01480111dfe005409b8fd9269a3f5c0aa8fd5028e097ca774155826e3f640378015096603a4017862f1e29051e09b8fd900de005422381471fb612d48d980e91f9a01ec7ee865302aa12d40088eff09d6539c4a1415580f61b943358954828f04dc7ec8029002e) (ReplayFast.packedGroup 6 0x13f47ba946c8df3166479546b9912e21942f9875527d11ade8ca911102d23e9a353c6750cfa3032352c5a30d4a07242b146a381d2168435e86a30d4b1d74a5f46a38ac6157c044871107320ea49fb866e8d371aec81d866f0d0a21ba332c735223116d62da875f284e0b02320c71b0e3a36ca31ac5e30bce0a22319c22b21e9106e230841b0a0a050c02e8055122118462e293ae8b5b01747c240a381463f847f141f5821e07d21a7c62d069d08461b482df04210d3e3a28c1717ba4afc5f683210e9618441a78c15027216b4278872b0c7e18f460e8c1f0b96224c435850d182618c62b4921e8c3b45c487881691ef118463088a7b0c5a2ffc6118b29062a0bec30e462d86da1fea30ecc1717ba508c5004611869e0dc495f8c170a7a1844338875f0afe304a308cbed0e96305427881390b5a504c1c79230897307fc34d434f827216b44b38965028229ec79a86710eba0d3c5ff8371239a4afc19f8bdd284614e428b8bed0e1e43bc60b814d18361d2c1c781df0ae618746118611089a251460c858509721174519461d97ba18f45948c1f237e435a1a7cf35069e1a24609434f98460ed429c81f114f607741c98b29202e0c5417d834f06da46021a7ca7b03ba0bec1e0882b10262f7460b9423029a439c79e825b069d0f6e0bd838f03ba0f6c3e592488c230f6c9e191f68c1f146c3af451d83e21ed2098c6810e2a13fc2809287026214741a245ad8e36307438e8c150ab2304a2c7c14d1d6d156634692248aab05ec924455190fe21e4475888b034616b2299c5710e3a14c63a58a308a5b4c0c1a8452983c2419a27cc6810261135e3a58321119912e62658c128907127c2684479a10637f222ac4f10f01013e2ee80bf0d1a04c4488820700ae0aac02744538c5247ea224c7330b3a1b043b44437872a0e3c5fe44318e3a3c0220bc1850316072c2af43a7874e2e6a051c0a31fc2439414f90fa880f0fac21743d9804200c40a143c585be48aa1e1c05d22990e9e2948b94816f040c05b4365894e50ba08ac26d02290d8e46586fd0be10d7e89788a91e450d7632b881f06f10d663458f0286af46dc11580c886ab049c0c3431d82060c6602a80b2826b08ac3ae8135272a0d12185d0db1c250c0e33682bf097a26c216bc6832351075e01a8281050e0b740eb42d388c24d5a168cf91244210fc90d42cb870a13e2163c031003e08ba153c68504fa0afa13fd2cb0ebd09d6344927884a30774509424f8e561c7a123c40707c9090e37e927e848348348e6423f83ba268a119c6f90dea15d4918421d8e8205b43df88e2841b15d4106420f85ee13d482386d0841b04ec9184201814212eca3a41f3a21a429c0b38fa2833f072c7904181a1f219a20bfc4210c39056613684212409055e2f181558bba19020a9c68b0d2213a2041c06f0105051e1658a1a826b100c205852521e504563398fac81931a3c30440c3806e17ac13f80be818305047ba932a817f11849ba408b845205041a2404f8162034c08392db050500a62ba85731c95009e2478497020e02c200bc2e328f5005607d80c28023432c0c88fe6801f013c045400d81fa474a004c0592271001e341903a800b00241a4800d1f9607cc7e180050052001c98a8fc9253a53ea003c011000e0014007802880130044003800500520024007cfcf022a0b240aa4009801a3f2c00281f31f8600a40048fcd253a3f241028180801300347e5800903e63f0c0088eff000e3f1c0b4802901d6005c10694811f8a4cb401f8fc9267a0a9c8dd400d9fa2003c0f98fc300223bfc0038fc702d200a4075800d1f924e943c487db000a0b1c7e783c3062a0a2c10e400f800a0b3c7ee82c70dc23f3a006c005058e3f3c1e182cb1f9a0b3c7ee802901a60a9c10383150d5e0a0a004c00500223bfc0048fcb058e0b3c165825b1f9e3f747e68fc91fa20f0c37082a70629002600280c90011001e0028029021e4a047e74005800a00347eb800702ad003625484a729e5001e25684ab29e500160038fcb000a0026a5e81f31f8600a407580d300223bfc1278255262e3f2412f8fcf0226043c3178fd91f8e3f5401384d6800b001c7e581f31f8600a406980111dfe005400281691fa23f1c1ac933d0b1d00160f98fc3000a05fc00282010f1e20343c3883f03e63f0c0de8fdb03723f140038fcb001200347e7802906aa003c1af8365017e3f540a38fc9026a3f341068385063a03044d24135805203ac8918134828f00a41aa80d3019e033400b820501063f4c0ac8592817f07cc7e181bd1fb606e47e28f971efe18c2007c029000a08043c3937303e63f0c0dc8fc5000e3f2c004800d1f9e03ac06980111dfe005c00a94811f9a53bc0fe92e8800b001c7e5800903e63f0c01480eb00223bfc031933f000a00fc4ba8fc90692051a004c017002a025c04c80951f9a3f5c7e2820d070a0c744d288170d0a15543af400783e63f0c01480eb01a6004477f8017002a00240038fc903f6067c3c39373266a09041a48fd1001e054c7e792e91f9a02fc1e28fc724d202541ae40bf80223bfc00a80071f9207ec01480eb01a600240cf8787266a09041a4800f26e6054c7e792e91f9a090c0f98fc3017e4fdc11f81b91f89003e0f98fc3000e3f240fd8009033e1e1c99a82411fa200a407580111dfe018c0b482471f8e22441e2800e833f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195e39987690d2a0de4382865683ef1aec4af40dd872615bc80640cf8d1207da037c5991a9501b63a4928480d70e140c44025a226057200dc5e30d0a19bc4378ee4802701ac0378371002627540358399003601bc29c89df12b2161c03789590b0a037401281850026107c4ec401b80de009400d8a490a7a004c48989d312fe13c40a680cf13a6244c0368025003617040a1875f227604ec338899f1d620e3c10649e38ba228824e7c3cf07f126e62848142927f1bd437f903880e313c43e2406f927e27bc7d88013137225fc03789f524e6236c432829b13a901be009807100de273a038c01300e2273e91289ce80e3004c34889ce80df19c400989b912fe1c94038806f217a278c4f5927305ea23843d588a70d2a192c34089e720be3ab44f249e380261a1c33f89e32146279a4b2c96506893ffe520822e9d4f0e3c3e14149829252d211bc321046e0d423b6cea70ed926e61cf806b80d61d144dc89ee945707741df49b980d61d141b98013137228ac4d1838b0752267a7f8c579266d3f8e301875e945726e40ee8fb0942f223c8b949658e2a149a493c67325051d5e39086730d2e1eaa37bc0bb0101038610c932a81bf0e2c92440cf8286285a035c06b1372004c4f78fb1072607740678a1312fd033e00989a30eae0e444b28a2b0ff608ac4f282191e82278a035ca4901be033c035863d063626e40368fb1002624fc813897f13aa0bec0a6910080d701ac07089590b0a3cac36d8fe281c33ec406e80cf0a724d9c0f68a1680d71cb4036806b01c21da42c289590a7216ec7d893670f69038632280df01c21b143408fe30d0214e49b385dd01ba033c03880250ebe09fc37b85c10afe182450b8f1d124d3f8e39680dd12b214f42c294051e6a44ea14ec6750539175634a895e8ba7174c2ea43878e2e0e1c94d4fe18b0e3f2a7efc5a1083d3f76333866d05ba4a6a7edc2db13093f663a291b89faf4ae447d48bd917a1b427ead12f29664c3a7e9c93b082b105432a4fd183a2257a7e7cfcf032e06448384fcf800a063c8074fcd894648ca150c80505413f2e27b87c28aaf155c25d911a80a316a40284fc985e20bec6294fc78e361c747264fc5893a133c9c380a89f8749bc293447188e243327d9c5050a0600da3efc7df23010fb61f68fb29f5b04a40a14f9597ae2ce417b8b7e9f1b128c36584d49f0b122c8674f7f81ca119a7bac4e30dd917ae6a981e11bb909ee34285eb04f619a23fec27d0ff9224e44985c69edb12f48bf4f69812a50ea028c49d01fa0144a294f6783923dca526c5751bfd118e23186a28b2f13f428281428603128c5264273a0a200120f9c5770b2e158a0cdc341065a4c0489d8f672276429c7ba81d31f0a026c0818f8d24424c041a3834100ae3dfc78e828b05563db490491531ed23e8c0f980f7058a3bcc77a931723d207fc9b2825d0f0e1e3c9b9880d04e209cc18082ff071e19cc0cd94329f1b3e149b083469f0b40c48538f752276065c8a9879902660d027bfc0571efe02c27bad0a7232244ec1a38341034240c404d80571efe02cc7b68f749eff040c8c880d1214e0d047b98f75831e454a7b6d41712de03742bd894b21dd3da6080935080ff00f407a816b00fd3d9e7dd91531ece063c8534f6782c607048c84f59812e0b144214f47822613aa79ecf31079526ae4d5857324bd3cbe20386369e4322b49dc452d8a5a0eea78dc1df22f93c560f0817b10313c0638d867923a93bfe7a292ac9d6f4924755d4b925593aa638d9074903320649244ea18b0a45ca65ec6bb2075280e2658a0294a7070ca024a338ade35f2518c57502f613cc517d1c92491287607694ce943715cc78d4a0f8ae634d2500c0ef015127ee18d82b893e3505c972818493d315d49f549cda42612624d8c9b1162a19d458e49b5839250124d8c6790ce62c4a4d7c8011b0607745864995961e0784565497992f2157a4c2c70f0e2a53f24bdc12f02bd1b4e35d86d292eb105c2b2496f8266062a4b3c67b20091a6e2f1869a8f4304443d049558ada44da4a9c4ab2a05142e2b8850a9297117492142a18cee0a824a4c09725d5250e25191c08d6319fc3584941894a4322497c49f2a01249634892fc87ff16041ff49218d12422a488c0ed24a923f6186920291eb00ec96248f38cfe4682478c57f12f523b62bc8a328d5b19fc356418d838e0632473c107272d235e0178994843f081c10f43318662445246ac68b22a10a3e3a3828e8a1f19d428748cd8e3226ba36ac67b0da923163978a1c80c3019403048a98cf64082449c5771ecd22162bd8f6c8d6719fc359488387be0fa4293487f8966184224ad2b9069a12520cfc55b033d213e02d9306823f06e408f484780b20f8423d8410902f0b7433186588c9f1c34327480ba252490216fc2df04a920060ef81e1159113b627693108fff160495047ed9f5e1b123f5c8b10996222c7618fdf0b5517562e585d5106d08760a6821c8fd34df439f47e58b4243da3f1d389032647da3efc6cb23291f763a291908fb71eb47ac92fe8b6b16d450647cb83c641ba3e4c72b0842467a3e3c32114451f1638e92308f8715bc0bd900c8f57511c39d420d8e3a08323d2c13b20711e8e1ca867b11951e8625b80168f3f0c84a5847818726465a3b9c39311951d86511880f10c511562ba813b08a91cf62bf8f2e8e3f) (ReplayFast.packedGroup 6 0x196c795839f0b0a31f47b1854a80db4074819806c8e9f1cb438b86bb26663b922a9c0c3298908c632082311272532c6cf8cf31b52366c6098da31b4a19ec2b6838d0aa6368c33d86410186234444d87ad074d154e061841d10d2219c44d928b19fe307c1c688ca84630b6c3af868525361cb42a0415182a20e148ff41518d0611843b3866a81c34994388865e81871d443a3899f0aa635440618ddb01c207841dd882f111e05447508f2a82a325643a385530186376c1d48c8b0462267c6a887010dea1d4435a8de703c214b411c8b8e81871d1c2a989590752322c1d68231018636dc0a885990aee3c240ae8dc515ba28ec90f814d1bc210347ae8ec08aa72564070815104621abc795863f06524ecc2a983890e8a4f3232fc57b08c20d8e05f92970ac503863a383630186054411880e11bce1ccc35a81570a7503863a383631bde030c6db899f1aa225643a786ff0752322c93988db11c221943f9850d027203846f0832926564cc410c8c21206e2e3a070c13912b21d340708f4086c7030c1b1853a8bef004c7d991e1006d14d62bb85990e221c2c2af865f02ad0d8e0a88577100109fe39684fd1e56107c476865f1ece1c5a061c151104a004c0a884fd0af209fc293904112b21d1c061853522c60cd41b18def0e5a17f438b43638e8e2b740a8827f0e9e1c0437a874d0ea2233439d878306c61cd46458a231b8914d63a38de10e8e2b740a884fd0af209fc29383f3133e256437a874d0dfa4cac10c85f71136238439d8def0a7240441d6877d1b8a322c0b081f11225030e0a88579125225640a884fd208215e413f852701860f8447685990a861cb429a40c3802610448ff818301852096060895886c715e482084fd0026236c44b88dd0a4e0fcc4ac874f0e8e1d34378875106c637848b1840b0bfa0cd438b427f82a22564060815104fe14e44ac83ad0e5a410427e83290e2e04fc4cf81f112b21d1c0ae87cf15ba37143be8eb9029a0ea4645427f8272054427e899f0a8647f40ba88250e9e1d1c3a6875104fd20960a8857910034ecc11847cf802646923bec8011bb514d619483e284ff35446f78add03ba1f3a118c99f04fe08c46aa874504fe267c4ac83a918ce0ca41d683410fce2aec75e814d1a8d08c639c899f04fe25641d48c670efa1c0437a8b6d0e7623644078351046208e429a8d4e84ff1df44ac832902a209fc39c8825117a1aec2f181570e2e13f429d48bd84fe1ce4324482584fe1ce4399864884ff1df44ac83ab0752267c13f870b0e661cb43b182551bd6323c6f88b9312a208e417d83151dbd09fe3be895907521c0437a875104fe323c6f88b9305f60ee4415881306a208c411c8deb0a6b1aec2f18ea51fae192a13fc77d12b20ca40a8899f12fe20945c8827f0d76178c31d85350e2e378c18a8c2309fa11e4178840d1dd509fe5c88959075232343be8329075a1c0437a87511bd208e41a8852d1022204c56f87cd1056078c7da827f184520960a8877d12fe2b3c0a8897f104a1d4417d83b91056204c4ac83a90e0231f45118d9c84ff05444ac874f0ea21a149598f0302ea060c13f8db103ba04ec0d4482582a225fc5c047fd8d7614d23bec9590752267c3a387010ea235446458ded1b8a2e3c17d83b91056204c5118adc82af16643b4415182ae20ac3a481511b96267c6a48751062707841dd41578e92055c6e989590e021bd446e88130e76375431e83a9170e373c97c8c8282af1d244cf8d490626055c795877d0e921d1c6e8895905ca0bdc60c868504fa25443af87fd0cd617a423e8f108efb1d2418981571e5616140a88dcb133e35243a883b90d63285c41741578d8e0c4c3a481511b96267c6a487471ba2256437a8dd50e762394418815712a230640f084f486271d244cf8d490e8e37444ac86950d761abc6e78dd3075222f20a8c7490e8e37440a8872d1baa0c4c34a86af13aa374a189c9590756004c18987490e8e37444ac81510e16254460c899f1a921cb46ea89dd0dea1d441d6882501d2374c271867f0efa1bb2189c7490e8e37444ac81510e16254460c899f1a921cb46ea80d5104a374c18986b0904b1bd43a88efa82a31d243a38dd112b20eac0a8859d26ed05463a4899f1a9225644f28dd3104a054448c8dbd15aa0ea4641944321512466009869503a61d243a38dd112b224644378c190ffa070c88f486f90de13d2412c74913be37543a4882515a922f66418b870e9a1bf417d88bd1e4520963a4899f1a920774355c7451da10546009874913ca374c4ef8dd513ba3cac2cf80e901d61d244ac83a9190636f44cf8d4913a61d244cf8d4913b6275c3a387010dea1d343a883b9105620b4409877f06a60d4436886d902a20b3c25187a7170e209411c86aa93cb004c3a489df1baa267c6a487471ba227744ac87010dea1d44357867f0c7a2e1c1d483ad1b9e320c07482391eea0d441728f4493bf004c3a4899f1a921d1c6e889dd12b21bd43a889df1ba61abc33f83ad01d23dd43bec2e50ef9277e0098749133e35243a38dd113ba256437a87510e76239441889d50d2a1da40e880e907720b9417b8c190d0a09f43fe89510cd602b44ecc5e91e21275637a8749133e35243a687ab13a70bec5c3499f873225663a587471a021d2467c895912ff1a0c97e49598e9633ca489c14d1d7121be416877f12cd)) (q (ReplayFast.packedGroup 6 0x158c9fb80be8f070bec5c44777a49206541dd4751888e25ca356c38b1a8516d6009844922f50d8e2cc857b0ce63784230853506c5143e00d85b50a1e006c35689a119e614f40f9c0130af6166447883a322f63ebc04481f28d5b33f46818cf519be0e4c33c80c319ee2a9434dc4f10419143e00d850f0b6b33cc34492fc8aa70c9c203450f9a0a33f400d855319e6143c1cf8c568a1f24944bf8bed0a1e34022a9ccdf19fa340c33c8d0519ea006c32080c319e6154c62b85b519f615c41c98ebe8b6b004c39a89a102ae249434a82e307622fb410790ab03a621c22a9c67919ea1c9439d88db0186153e1c990088a6745d482687ac89c3172c270401b803614f2298cdd91e2a3222270c3210e523bc492444d98e5a294c39e437d8e260cac96f88f28333004c80c830d0d121abc37684e109b245ea00dc19904ea006a0edc67d0cea30820d7c5e322d9066600d864103b6066467a8db91b6619e41c78daf01860e7c63f81af182a0df46d890730f3d0df619080c30afe51446d68db709ee154a0d7c39f18fe0e3c06186910a9e1d7a0ccc1db0036066456f8d031ba606bc611838d073e154464641af8d2249e43bb41998c82006c0ed81990a62494c299839f01860e3c1be8c1919062b5419085b51ba21a0ca2892790ad2372c09d81df11a2234c47587c511364dac3e887030be60de414b81ae8b6b09b41bc881d113216d49ea437d873e15b41be45538e56173413688088aa305ec4aa92b1249114ce1cf8dcd071e321c190817b06f64dac431895515b114c69298cf917da0e5455284f3018608320ccc199003513361c780c30f3e3a9c642858719010df61c784f3018608343cf8a8e83331a4493c853c8327161c0cc9081260a218c0c984cc833306642a888ba83b715040ed8db91a8a36cc33c801b19ea36bc3208531182a15bc1be8d448a630e3c06186910ebe15a42bf88d311d636c40bd936b0fa2502c9248139202231fa0edc541003619040ed869a86fb030ca2443258d0632f20edc53303b637346e98d4918320bdc33c85750a62077456a42a185424f520edc38f018613cc2b686ad064a354c611867d06fa3234190926b1bda05ec51892490b0a20749798de90b96076a1bec36d0ada13cc06185530f890c9619286790ada0e3c061879e864b19e42b684f3071e030c46888d311d6226c3bf936b10d605ec3e185851e561a54368837b06fa1c142f9828d064a2f72356c56d0186378c6a68c1d24a65122299c69124f21ab46e68dd31a92372c33c81e10a662e1a356c69124f21ab43a887779bba3c6c56f47518d221d7c2b4838f018619e4469875126d615523a8c4f30d221d7c2b49279071e030c475886b064a319c6428b3f03c214ce17d85328d5b375c78d8ad88d3733f467c8d0319be19e42b680c3072622c4414869b28922fb234dc3930d2249e467d81e1146e2d5a192c3252021153e2b4879e8a1f428c5ab444b8efe19e471d86d084df0bec5c5423181863afa00dc641003609bc3a882311b4e367c6798d9b1b46143c2b684f31002153433a85cd01861a6c394844b0d2a153c795469b8ba21a6a118c72d0d5e19fc82a8f2b07460e841fb823129961ab42c1475184de006c3208d9f19e6366c6d18d4309e615b43bb8da70cea1e0c40086750ada1d42412c7ad04360bc4150c2a1113d1e0e6a18cf318fa1e0c400c63d1b491f2e25f84068f070e2c3bec32113111dde3578f2b03a20fdc16d83b300261cb44e886af0cfe3cac0e883f705b608c435685a501aa51c4a35862c8ea30e2c06188cb11324fbc10c862c8d5b004ca33915f1d5d08c616d82150462498a34dc3210e5222d48ac88af201516d610d8b868aa704e498043f7a6ae2764479426f803619040618d9f1b5633cc6cd8da30ada13cc1378d430a9a0fdc35a896300da0e7c2c28da718fa173439291590a9f17340618777112a22d440e844b27aa194c10c8379071a304c345830d0b691536190850f873e31f2225c0c3116a1ddc457889519364f54133826d043223f460943f79b5636943908da30b9613cc1cf8c7d09ae3cea137cd9f0ada368c6798dab0716191c0368da70cea154c3918d9c80db1ad439985e300da1ab20eac67f0bc61ab4977929303aa119a0edc7291169075601a8f6080db4a4c11893448037190400d85bf00da367c6798da71b36368c2b684f30d36350c3a8877c835b13cc2b6813b0a1e0fdc0bd85cd210245f4434886310da076c0ea889b115621dc9b587d30be6153c2a681ad0436112c2c2934704de195a3bec0c3209608641b88347027248c23a8c38f19e51a6e320869a8e9f1f2c567469b9b360e2c06184f30ada48c409d8ace87d70fac368406d803616fc3208d9f1b5633cc6d38d9b00da368a1f5c2fb170101b6061856d09e6263c2e6838b1a860e7c63e872509ae47e200dc06d0e1a1c4438a864b0462191497986bb197a1a6c00d83eb097e2312118c70d2236155c9bb406d80da1d7411886450bc632f4949874e846301b43ae82310e66178c35d8cbd0a974a4c9a2423180da15a432080c31b3e36ac6798da91b36368c6d284f30e4219e42e594c50e4215a41c58d43261e40e446d813909ae477c63e406d8c82030c11884472526192c3968faf08ce0fbc38b831f0e9e367c6798da91b36368c6d284f30ada19e42e594cb18260e340368d430ebe) (q (ReplayFast.packedGroup 6 0x118419249d599fa0e2c6a649d38e221c54797420f9aa6268c6f840779346083c612401b80360e6403b464187b20d120f9c18706aa0b1c995407783e635144ea8db113ae36cc03b801b0c82030c6cd839313a636dc33a8a1a93b316cc79549d78a8a275603b81f304ea366a4e9d21f0af61a244e847db9bb22e2456b8c1b03ba1f6a4e8c72d07561abc82a820d1e560eb44d4c5a501aa44fc48f49a19bae37046e6899f8726078498491f683e707cc29e401380263f0a4c3c0131f65213e009884e92e7004c79e4131802604c23d0c0130f4104d6009813486af004c1ab4201802608021dbc013076d2566009934c8013004c00440178026005a48fc01328e10cbe009832e9233004c8db491380264b8a182c013060923ce009917a91af004c79848cd8026470a457c013227121f600990ee900b004c85544db8026136a3e8c01321e51eb600990a4866b004c19a43d380260f4a3adc013123d15c600988d68a1f004ca3b45058026509223cc01328ad1156009911e8897004c815430980260c22218c013250d03a600980e8806f004c01b429d802649ba106c6af12a209f4389870b26ae0e240cf876883e708346a384f11a9a07cc03b8abb0aea04ec286886911360a742bf92a10c7a2ffc6a787ad16d90a766a1820d841a006c03b81f304ea367431e82750aea0a742c283a9159e412463e429d89e20ca479583a90d2a1abc5c08da518fa369c2e5829d11463c8a106c01b0aea2b6409d81dd041a3702118c8ad114508369f4886d0f8205b40a683a9190d07ce03b8275159e36ac22a8d9c80ef19040f98db91b6601dc6d885730cf235141188ad080ef07cc6dc8db31a8a006c320820d15a236e433c82310ad215bc3af8daf1b361a0c37c92a11b6e1a5403b8c1484630e4c06188b1105222f45c1420d9a8a36ec33c820d0ad215bc3af8daf1b361a0c2cc92a11b6e0ea460a8c7f05ee1c943ab87ab0baa36d2106c393046107ce00d86410a8207cc6a68d530862352c55d81df027615c433c80c31a86112c24c820d11d6264c27784f30fa216146a481a90af63c92225cabb1a86077c09d86790d2224945b68d49210221a4436886511361dfc3e0888b2622161479586950da2112c0b98d5104be1ff4a328d4e886307cc6a68abb0aea04ec23c8bff1a8649e43418d471aa24fa4434889b08624f5223cd27b1a8510c610d8b6c877b16bc8198ec283e707cc2ba8541003619042828de31bba17ac56f8393065204ec21884790ce2118c287892504fa374c1de886d12a911e609d839306521cb406189ab23e608340ba858509de13cc1c48f2b0e2e374c492887c8863030c327847908611416282867903e615d432080c3072622c4414875b15ae297c0f08a368eb70e4c3a7c0c30e9d14160f985750036375c6d18ad90652233409d867124a619cc4928de11b9a09f484083bd10d907ce00d81f315be371c09d81dd0aea4fa443687c102da0ea40a68c8c83e723cc00d864103e615fc95088af0aea19e4061875b100a22c44148329122629ec56982f709ea13c428249138cf2030c458882911d621ac0ee813b09ea4fa460b41f391e619e4320857503e62b3c09d886727d23672479cad9119a19c493c8da2919b0e4c061900910522e2c45ec2fb145522ee3a2910a915f4a8424c48ab86e644ea3f4c5870fd1227e0f091f713522232327c6791b51143e33a86791bd91416918813903423fac1a2449987260e545ff44638cfa19e461143638b3249920f9c0c30ee6350a00dc01b0a0a006c1b1854108c614f47a786f90d5e1cb43f2859903e6258c35286a288c7118c00d84990af6366a24cc4631a8a36cc287838f0a820d8c00d86410186193c6db84990cea286c6d8464f85a6366a231c01b08c614162bb853c89b3379c52087ad1841118e00d83630a82118c29e849980261cb43f285992336258c35291fd0d46140c282868909ba1cf426c89150386447c3a284990c9e53dc20946a58392061428289f08d4716648fe90950ac5118e351850f06c6006c2a082d30c7a118c520880088c715d41c786410186290423146a38a1e15d46a6838f1b8213c456c81dd130d118e60988cb113236943d683a725150b4e00986890d5e415423082d308c621dc3528277148a4bdc35148778d121abc23082d305b60852404ccbd0bc64bea231c01301ce03540728462900319f460947c38cea369a29aca2902ad0fae35781570a6a1c3439a88f327ee47f21b1c01b0a820fac3e183630a791f4e262926c86c70d8c6dc8d451b6619e41f5854100361be434a8ad103ba24941078c1480ef01dc5c14363803615041f583630f8714f42a6cf4f03e50d8e29e83eb0a1e15041c7801b0af6166437c869506c615346a98adf1b8e15d40ee813b27d221a443688ab0fa606a40ba8563088e118432a8dec8a9b150400d83eb0a1e0d8c32085750a991d86136835c8a9b19e41c780c30a9a351c569874f83ba50ca2a6c6f90d2a13c40618ec3098a21c40e99433041a2aea1b1c38f0186378c6e08ad906c61a6a1f5c3eb0a1e15346cd46ad8112158a2a6c575073e3674567854d18fa04ec3b093e887d736a41f585751b350fae6cd8d430a1e368c00d83eb0b32161432080c30cf21ab4458888b0e9e36821f5cd430a1e15046d18f2b0d2a190435680c30cf222c445f83ea8f3f16642bd84610a6a) (ReplayFast.packedGroup 6 0xc8438c80c309ee05ec14684cd0b9a09b412844cd8e32030c6f384738b963ee21b1c06f04ea33ca036c06d0c8d083e2a1806f04ea368a03bc36300ee2b82106c67100de006c9ed9225041e200410687c2841f006c338820e86c7150c1b1806f003601dc2be93b315ba2b4c3918a4114f63d2c52f436380ee2b62146c9630b0a3a9a13fc17b208901de03b8542841f48946d1407780de09fc107806f003615f452087550eb209d49d98da300ee304c6d38d9d1a861664391873f03ba258c47688db1d6a369422388ad1e820a34759420f841e006c037857d1482126413a88011a861c6c3a7427f84ea36aa128ca110e11083e0618d4d1bca37041c98723298a006c2be882080df006c037864b06c6083c2b4834907320dc429c944314521e7c9509451264615cc6df8ad71836376c0a68990841f006c037864b041e2b7c13f8ddd03be27b41b1834907320dc468194431b8e118c6e982510b4223cc185c14d06420e3c51190d910222054081881b0f7e3f9c924819702d909fe212801a841f083c1b1801b00de192c1cc853904fe1c6c2398321061615e41288585099a2b3c950897f14f6525456e44cd871e030c26681df132513366df837b9e0220443e3430b871e1c6c29c80c306162b4c56a8fe115ad0c2e190838f0e360d241b894430a720e6406184cd238e234c9b5837b02f60c2c2c092a11fea3064a4a8dd0899b36fc6e5814d02f60e8c0c490ca88e7192c0378363003614e41cc8aa519f633dc23982510b0a4c44446881310e64b843838a2288e733dc3278cf9262213dc444427f8036192c03785390732083c1b180c315b2375c67e8dc103be0e3c2318dcd04a21614988844d111a1bcc7c7425189fa1cb4795827f083e0944352446382f63a3a1b1c01b00de192c1cc8363041e14e4239839f151e315c64281df071e3234642871b01861334641899318fa13f42c2897f08c63caa266cc57190213dc2664473873e321a1b1c363073e27521b1c39f0ad21d7c51b8c7d073213f48fe859911da11cca3c88e907c909be44a88a11935083e00d8671244a277203bc56f1b3d01be00d80771a9a354c03785391a8e2aec6a581df0ae6083c33c871b018611342c285871a863cac6a4869501c223b43a88d50841f12643ff8d4280df354c2a18d550e82236c45686790186169c6a38723041e53142b78d491a8613f403788ed24ca111c6a889010caa17546a7420f8afa12649508d4280ef006c03b820f06c617ac29c871b01860e4c1378a1b1bb909be1c9872d018609bc4f08ad70f0615a4514856f2542372c27e8329018225fc38b907b03060edc3ed478383ba19e41c9871b018650ca1b1c54307260d8c6f88dc715be1cfc0ee897086c7083c3c1856f00361fb43e9874115c237546d58c2503ba166427e836310de37bc34a869712be37aa3e9c39311c223943bf88310776074c0ee8ad514f61f4c43847ed8afa0e4c9508dab047e2b3a3c1c679003615f41c9871b01863afc4588ae11052077427a8c25254236aa2c7c733076e1c5a107c0770036378c10789e70b1e27743ff92528b1f006c29c8dd715b207746e083930186286c76783ad06da05842c78c86841f1e0c1c9820e8f0737941c98de3003615f46e08ad90e46077475a82f7183a4a846d140778036030c4fa864b0a7201dc6a68d531a8e2aec6a5871b0cf2077c8f985850b0e3cac6a484fd04fe118e20f87ed04a33d9c31240778036192c03b89eb08c60942367cc810b0e320a327ccf70b0e33e2231c71b0a7227d406184631bba286c2f5c671244a193a231c71b0a7227d4061867904de2b5c0ee85eb0ad228a43c192a108c509be0f0857304dd1b3656b8dbf190a077484c4463862a4602137c6790e3650ca128c01b1bc6368c2c082512542494a128c01b0c9614e46eb81e113d601dc767857313ea17aa03bc25106da01dc2a1420f818637946f18d4d1bae1d040f0857311c62394366898e80ef094439a89f513d6030c03b8d4d1aa6355438d86791d7e1d042b788e11a921dfc4388157098a1b3a03bc01b0afa27d4137807708c64a8432740778e3615f439a8a090ade01dc5708acf15aa1d042cc84fd06c6055c46d88ed15ba1a54790407783ba268c1078dd51b56055c950869500ed2826061898f11622b84414918484df37946f18dc115b21c8c0ee826f1d6909463a282510a8527562b98c848f3f15cc67d425193aa006c2c092a113ea27ac128871b1412118c5108a3119be35547d4856f11b6352445685990f3e23b46a8844704da3aca518c9f5144216049508a09149216645188a370642291417b945101861e141dc826d1052476c6e84a498b02171c2628a4908e61d7a524ca31146e0c848308a459be2371c7698ade946f15bc6414a318ade33e2510c0c31196263c4098d0515c237243e38c8e84a327d46f28d4d15b2094464349d580360dcc29c89d50e3627745108a298ae63682510c9f51a8617ae06188b110520eec94485eb05f6506a50bc1d11f320eca504c9f517fe30945ee825114f527d61c9838f19bd27be2e3924d280927ae00d864b13cf14e40f849e58d8a277e06a80e503d927763278da2852f3f9c874829721f911ce2cc887108e623b24edc53900351fb6795919b0fda23b24ebcc1b17ba305c2308a7a93ab33f46a68dd713aa321c6e08ad908c3078c50487c6864b)))) (q (q (ReplayFast.packedGroup 6 0x12661db8498942315cc7234a09847e2a0a1adc7330b3215041948eef0afa03041ad8f09076d27d638a83ff048d135e27b84d693e313f42cc89b523f927ae472883105ee0ee2123c32b03ea091c43e4479875a0eac23c49e79c6a053457b47a58e961bd437f87471a261e9455a49e18ade38424eec5731c35276e2b9898c93af49240ca8a1293ab13fc0fa49d1871e0e5459249ab871e0e4c67549a9844e19024d3c3212709268633892250b7d264e25a84b712bd25e62ba856f1be925d62ba8dfa92e315d42b98e4892d7401c7f98f0d224d24063a5874716cd2286a6287558e421d523d6c3930f5922561ca838f17ed22267b381c9279e0d0243bc575152521362ba8c6a904b15cc5cc481f802205b2353c6a71e92362a40ac05b006d200619f8341058e3f92320c32b0c811fb62ba8c908fd315d45ca47e58ae615d472147db8aea15cc5d247d386421d823aac7230e4a32c2385c5770e1517ae2f582ba8e171c2c3aa47c388060cac0fa47ad872a302a3cfc56f1c19195e2cc86568f0b004c3c1c57d0a851d56388859912f2055a3a8c2bf05761d3e08283188e7f1fdc06587078d7a119a379cb5502f62dd2367c74b0e8e33b2366c67b18591a964c3855e8c9f2c7433b8a888bab177c2ea460f97a62cda2cdc5770b36171a0c0d499030117ae78e82bc8bab17840fa45c387260e3c1ca8bea8b4700d42b8c023045d159620f84bb0a61085610a866a8a674734120822e8a6313f42bc84e192ea049c2b244cda41e083e107836889330a7438b43f78c1e1c5a1b1c5170e2d0d6e27e8716869f015446a4309804615c2107c32706b64e6c0ae41f5828207d2106c127031507d609f803683b704941b440b783c21fa2037c127028501b697d903a8037076c1cf81db073207d403781db276201b4396801b06e23ddca2183a326aa0834991820f0fca1c7c18487ad068e080c05b834f01460c2c5218a5f029a2e12185ca43167d083e037806d0036076c7bb83710a7228a41d1863d28860d8c1fb875f0a4231f46d08cf3041e0d1c9b8830a841f1c6c56d8ad5041e2b4a185c1df0f6a4b3c1858d9c87ef1b6c3738f2b07964b1c2d2436399fa321c6e68ad91bae118c6e0420d86fa4ecc290834083eb01bc0ed806d00361a2c9ed8f7714820c341b890650a424b3c96385c3068e040c5068223057a1abc95a41db83b60ea400d806f03b601b40fa85390af2290424c904109fa1cb41d5832901821c7c4d38f77041a4ecc38b834520f607c4485813928460d3c0ba83b71b461c6c1b18b6d1a96430c55d821b03be434a1b1c0c313560d8a0fac1f503b601b4396806f00360ca41d685eb03e60fdc96a907b0a2e4caa1fbc67f13a107d60ed83ad00da01bc0ed83ab003618f412a8a410b0208342be816103ea1c6c6a181f101860e4c50d83639bb22e246df8c8515ae08e40a6907c83eb26846a641db803601bc036872d03ea076c27e85a306c61c7c1b68327263618f409f815d0421076e036806f03ea17ac327836313ea18f426681db19be351c6a48d4f16da352c2998bfe83b7076c38d80c307ee14c450d84e08a63030c5c48b87170a506c2c391f2899b1cb4357867f20aa3cac1d883af13510fde38d80c319f62d5c5f68aa50f3e19f479b41f58c9e0d8c036872d00de006c1fb84fd0b461c7c0b0863d237e07d46a78b6d18ce430c5ff82390436438a0fac01b00de01b439683f70c7a0d8c32785eb0b461c7c0fa94050b0a1c6c4fa84cd05a6076c2ea86f309c3306c6ec88251bb51336037806d0e5a17ac00d83f70b4613341b1864f100205843f2857909fa1c6c4fa80c303e227c42b291f1109a1c5c19c8a1b0d991336a0286af0cfe0ecc06982d522061bb20fac16119be33ec62b8b5717da2a9467b821b05e2078c0a690d303ea439a1fbc06d0bd6193c1b1806f13ea1a941fb84cd1a9214c463344cd93ea1a9438d83f7099a1b3c0ed84e10de73dac17889d689c337646e584e119091b3e3578a171e551a9638d80c319be33ec5ab8bed19f219f4178856b251113365c3817b0999193e1b1806f13ea01b46a68cfd183a2e2c17885eb1bae193c6438ad903c60f04417888f06da07c498891810b0a1b84795464f85e20ee43c2882b04ce09b44098de1255a32cc6ef45eb93b601b21fbca1712c50d8e00d806f00da0d8c1ac83f68bab1c6c0618b8928362e3c2b986750899168e2d181c9083d14c60bd853109c2133226cc5a528090fde1468a410b0233cc1fb852120210fde38d89f5018618f41fb87c309b2352450d8dca89b31f0c298817b0e36133427084d88a6314c46a744e182f63ada26cc0c3190a1b3c7e58c80899b1c6c0618b3f170a2e3427b84e087ef1abc79581d107660b6c1fb4363803601bc7bb8da2851b15f452042518af21592107c5cb0e5201de2c384f712d501b6036806f00363ddc6d5406d80ee0e64037801b041e094433e806d051a20040ed887718310a361ac8f771b3d01b62a3806f041e094400d8f7700da1f0a128c543041e0d8c00d806f00ee15f41c7839f04ea4ecc1288c7d1b3a0c842be8a41073e0a3426c826d099a0c8456a8a2329720de226cc57d073e49449d98dd10b32258c39d88db112e13645c744cd89fa16648fe88ed02ea111c1bf881f1d650a369288c1917ba13f48fe8175209d0946520839f24a20e3c6098c7d1b3a) (q (ReplayFast.packedGroup 6 0x8fc04887470e720dcc38c897d019e31e43a0867311b6225c0b892bf067e2b5c62a898f161231a4637894b048e21320b8c21904564f5463940cf81221a2c067927918d1033e048873906e60d3c63986750e8e31c45a787e915ad02463a3873906e61c9439d88e51062033c0ca81710c660c5404884dd0ce60e4c5a7882714d20d2c53044dd8e4a1cec472883111b6200c5388a890c9e0bc497f937f0a9e24f42ff877681231c9439d88e10efe229c46e87470e3229745658ae914f22b8482f82f50f46024456386d10ade1ccc34a8157158105c60ca89a702e218cc392873b11ca20c426e88bd0e4a1cec472883103ba13d449d4171934e19cc0ca80cf0e4a1cec46d88ad10361ce41b9863302e222144df88d527a2192449f856f19c629f432b8d64910b1c944f489bf27a105c618a86730e4a1cec47187bf11c21dfc46d880311ba1d1c39c83730e32137444286490bb605c445482f50f461b4434a893d0fbe16ec4af493d872a069c0d282a5204a425c10c80550a46501a0b8c72517fe01f4602814d02de05c40d181a527a122163a3893d164e1e8c5b7856f0d1a101410e8b75044e3fc40fa89071109269e4d38633019e07749388a12934f033c31992710e4a1cec47187bf11b6206c6078b7d0e720dcc6a9807d1ae605340b781710272063c89d89a719dd18ce0ca873906e618cc39c8a3e8c6708ac3198bd3145928fe8098a09845618cc4ebca2d0f871f0c19f49c19616132c56d493b86962caa2a7c54f15f11dde392873b11ca20c446d881b257e0e4c55b877729a10d5e15f8ec50581065639c864b019f1c9439d88e51062236c40d87470e720dcc067834f138213741c9893b138606541ab867725fe3d5ca6881d3154e15bc39e859915590656392873b11ca20c446c880f11c2229c0ee92ff0c7206524e1c68727b6235249dc3930e8e24ec13a8b2a93831ce41b980cf069e1c943a389c1137e270c53c8abf0cee45724e1c9c1019e1c9439d84dd11b621941a58a3b0aee355c4aa8d5a9383033c50584dc937f170c46ac9a906524afc89d88d51ef524ee33b94d10ad228ea46ac22d00dd0d3e809822b0c6628b495f833f0f860d3a3d6c40310f9137639c8542832b06545428bf70f8e30f20cac5d104724ab430d8bed08422fc2067c0cf09ba06543d687250e76239441882751aba28247da8b9a832b033c26e89f70f5a284c0ca44dd8e4a1ce4067873b11b621941b9868b09ba23549ed893b148215dc2bf8d08869f43d4320834f242124ee89d8a4104ea04e42bb8df9210208fc58148d5819e137439287390e762394418837313ee1fa44d583ba8fd31a2c89d8f350a7d137634587250e76236c4328ac5032a4f6c6b489551af20c3e2bb8a40832b26fc4e089c3158a2de439287390e76238c44787bf11b2203c363837313ee35fc27685730b6212840ca8ceb064208dc6ae814904b204e409d834113ea35a212cc1731efa03e47df419596f244ec09c8f7d1a99033e39287470e720dcc33a830f032a49cc51f909311b60fcc10c88ad257e170ca6888d504b21fa434480cf09ba248422386550d2a1bb408294288fd31fa410d854f184d096612c93f491ab1ce41b98725147e0fcc46a801b157a0c3c39c83730e4a06548498219257e170c93988db10361d1c33a94d113ae08fc55348d58e8e19d40ca830f0e720dcc392909304324afc2e194d113e609649f188d51296091c85a4259a4e6239441888d9101e1c948768fa507720964a0d48d596b2086c5f74195861e19d439287470e720dcc39d88db112e22b49ea893b04320fcc95f85c3169e23540ca8c011242111c759900914f90656392873b11b6225c9ea873906e6086495f8194957b033c26e89210f3a4ae4405843908763e8a0cac7250e76236c44b893b07e64f543a386750b862d3c46a88ad1036263c2b78c071fe214c409c8141088e195434a81950d12033c26e8f830dd9065655e819519c12356604821b16ed0c3e392873906e61cec46d889727aa086487a833f257e0cac46a805524220c3c05989858b022902187c68b01a60c3c4c282ba98032dbc10d8c00969f15cc4c7493f827615d449f900895d319dc3398c0e94fb338c1368c028123024456145d5829a2bb44f18ae8843b2d3c83c85d505e506561908c011ab209b40ca821c86af09d453e423f872608fa064c90b06ae0324389808a93ef3b544fb8d7e848f1c5412344618716118260ac38b1d6d15361cc854c982703fc7c646f58e423f52121c6f5048501ae0e4806a981719e494540cf89ba033a4a5c57b129525ee38c8fc687030e047ed436186c225ea1ffc4ff07fd0c0e181866886bf1ca41af4bf980c64cfa377c573238d106e2bd841a84671bbc1194beb864e3fe23a6c63928f90c06164830084871d34121400d836e00320cec685033904c69ec8130826b404c09a4357a0260d5a4f1c72713c52f4e02e921082bf508c8c4815e972b0e541c78bf897170e441c58a7695ab0e4c56a4ae1872a29e256cc39517b52b5e1c78c5495ab0e3c5514ad387260e546064ad187260e3c6704a8387260e3c6764a498e1a274a51bc3f5146e3242522c98f127e38f251bcae3029a37ca2b2c53108d203949e785648f4b1e944c74a318e2a3d9c8fe4a2987ea2b8a510cd27131d12663998498942f1b04479437f900a171a0cac19506fd) (ReplayFast.packedGroup 6 0x16c46d392250d1a006a123c39f0b6200441b8874307320dec19989dd1ce616244a584fd048e0cfc1a0813f109d0dee4d085f10bf10cce19986ab00220dc41cc815f06f616c400883710732132c12485ab0cae0e3c55a465780fa195c1e585b70f6a3e8c29092a109c9195e96382031d3a3e8a2d5c38f16cd092626583710732195c1e582e511121b6445f88c7111e16ac2c28f2b083e092469389348d570dc4008839907422e54353837b9d022c346638d3106f6397a353c4cb0cae0f2c17283170db2044c45f8ef51269195e26592c70cae3a7477a433380220dc42d8815f0c7617c49aa8399172a0a4c1998ebb0cee2c34663814d1cbd19de37884cb0cae3bcc1e5901f1225195e0e992c71d3a132c7798e988bf319c49128c2e8be328b429181348b9f0ca495f913b0bfe0d8a2d8c0110a790cce5ca85b109960ccc5378ab5150e1d2c7db45b1998e3a146988bc923aa204495643338996077c377894516ce34e41998c608a2328b411584df97a60d1a248c71d11a2226c1fa85f10e063cca22bc4cb0ddd0b3e888910d0d964402008c539059e12446fd8539059e12441b8814502be1bec70f89a904a60e6422b82930746222400881d311ae17042dd8203078e1d7c7d786030d5a290c5df8a6f22fa2d9a008c3cb0b6e00445da8aff1cca08e430e401195d61ed40a690d90e9e0042248c34b0c890b3e1b88539028a057c1678af7195236dc4f38ba900fa3cfc2db820307950b3e31d84910b7e387c1b8863b0a7212442068975028a057c7ae90ad09be3d7431d8539081a17142dd820321c248ec7ce84a101f2381c0de860b25b214bc434923511364ae431786270be217e491b91e3247a173c04c82cf27bd137e7ae83cb0b6e3e749038aea892314e40a2844488db01f482944458afe0dc431d872f0a724a8422483991002007438a871312e623cc26f810511e21d9c9a292b921fe12420a2c37123be0c9c3988beb07b204ac09283690e2e188c875408d9b2e111404685750a7235aa046c4450a7211142368ac91ad604ec6a88b7b00fa35c49f4886d0f8205bc0a290c106da0c9c39883690c7643ac01083d9011a3c9a236cac91aa236546c586790a7235ac48b83f502761eec2888869113617e410c8b7b00fa05bc31690c0888b35446ca8d83099611b432b8d8b16f6360c2b989af159216c403e888d0f7a212c7be8445027204ec1f98d6b1fe2004a32bcd511b2a360c26586790e36360c2b98d51135e2b240f885b10dde222c6768917065235ac32b8ad30d56251232bcac91aa2022c5bd808d00fa2952236cd9509ca35446c184cb135e07c43ee42f38ade38fa112c92108da4adc4ef873c8027004c17940579c1e15ac70c4013a0f210142c0868d22c63b2c02b8013044a02c406a810708da4b72327c56f1a3118ce2b78c288be70ec439a8577075216640ab86ad097a11a4351854f80660612276c73502ad13762b78d64878315d46b1423791da107c22393cf046e3f4a1adc56f17750cbea0683b7065d08ce11994c486a70e4c56b434f8aea2842199c2391dc50a963ce8f78852b3c647d2427982f6037a12cd16312ca102c3e8424f83c243b2121c56f1cdd08fe7d08fa70ca63e1a11bc3f31fe106a63998a310e2d069e2cc895e832b10147f84135826a404c11580c92662458c205887c82eb0ccc13c8149871250fc1aa40cf880221f2048c091019e2a7411f8c76819f0244392873b11ca20c40678ac914de05247da8a86829302440678ac914de1c9439d88e51062236c40d839302922ad406f90ed077205ec4d782fb160a0c3c58e41498122033c39c837302922bdc2ba913b0272093c57f41498122033c39c8373125a1c9439d88db112e0ca495f913b011608641158223027e2c4c0a4857d10424fbc24c8b1882931ce41b992bf04320244067822b1626090c564839302922c344d88b4e819f08fc067417180b61102067c091019e33b419087250e7623644078170819f02445bd80cf15a61c9439d88db181a1f3439c837306524afc89d92d5027205d49fd8195034e270c18a8d9521820bd488041a7935e360c2b981a8832b024406787250e76236c39c8373257e086446c880f112e362c35385f30e0a05c68608352819f08fc067414986e61fa2067c7250e76236c43280910e720dcc06786cf150633b40b889cb0e7205245048d8a82931c9439d88d9101e2dec11b83210292365433c8b4f1b0649ec6af41498e4a1cec4e489cb138e2dec471888f0f7e1b1c34593db135e360c2b984ed0b6205242508d5f04b204e44fa8340819f0244392873b11b6219406781719ad60a6c6b840cf81221c9439d88db0e720dcc95f822b1b1608a4111821922760ca44e58897027e033c6ca94650932363a067c68b1e6902463a38091019e2a3452c874111b62394401883102e229d41c8867705e24bfc14a898f153621dc0d38a91054a086410e41718122033c546874111ca20c446e8a590e8e1c640b88a9f0ce60bec81684c507261dcc5a783c10ade2a640e98871152d05c604880cf151a1ce41b9839302e20d3c54d41718d161d1c33a898f169e21dc9ed8a98819f08fc06780910e8e1ce459e8bdb15b219dc5a78c7102e231e44c782f50eae21342b78c7518de1ccc1ad89f082e302440678ad90e8e2cf45ed8677169e31c414a8c73131e1a1c9ed884c819f))) (q (ReplayFast.packedGroup 6 0xe841d1888926aa01e405386950ece107c0b6829302f228642b98039049105e63608371142e0c14a0483cb02060ae41118229053a189419d819b099638020b6c16d1a3a2fc4327828e82db0e3c0bc8e5b175e05b461d41798ae61a9a03cc37100ea18ec32b823102e605641cf815f06f60e641d083a311124d5405386950ece107c0bc829300f209440a6823700730e3c01c4293a56a0e042fd425186e2195c1cf8079029a08dc4c689db049108de360839f06e2285c18294090796115415c822304520a74312833b0336132c64a4179a64601e40a6817918ba2f649f1828e82f305e42658ef308ad05e65a48cc302da2f8a053cf2b04a23ff41bc407584620dc40b98159073e057c1bd839905260d7432285f1074222249aa932300ea05e434b80a7072905e672e88951a3e132c2b986770ddd01d699180750d2e278c21085ab11463e7c0a688ad00fa2c8c08a8b3a80eb01d462f846d16c901d603a814d169a331403e84cb1d3e1bba03ad109219643f479f90f1083205e403a807d097108c61b8817302b20e6411886571246132c7d1819b0a2e04fc2908523247210ec92092b90c42189c317841707460942118c15906e20dec1cf83990e8e0a4c1ae86450be20e8435582370462029e36280d5258e029a118cef7046108de34b8237161622543a98676872b3cac9058ef70b0a1d1c2ea8d1b17e2132c2b981df072a16ba2eac26d08ae30ea2d5d1092196444421086c50ece3ebc7ef84b7221e22ec8868549099639c22a8c71307e108c679592450b0a108458589c1112a08c211bc7470d2a1a5c7958b0b138222542c282318ae64eda0acc371073e1cb41cc817302b2398465a8d2116022edc0ef807d11124d547bc8f511eb608e40bd83c71cce395c521863b0af21c7c9508e0882b30dc40b9839f073208c40ac863b0aa205344cc8ccf16a2318c1bc807d074622249aa82511ea21a543b3817b046e32fa2a8c3710cae0e7c0af83991e7e443403e843d12ba44241bc86270c5e0e8c444825082b30dc41cf815f07320d7432285f126460562118c37106f60e7c1cc8931161e2a7c55b872b071e0e8c4449355046218ec58a871b0b9a0de412886950ece08dc03b8b0684a31cb47958ea5257212fc4e982510b490de638985e50bce0a6e0fa8340846319142f89323046105660ac814d21fa4424210829a82b3318c66a815917cd0d767cb94731e550a6e69d8c4a84632c0454f8ab715122c6c190826d0ba210841ae92050d2a3e5c79541458a7a05142a04147829a2ee203cc60b1e7e43f4865910d221e01e403e84c7087a06ec0a391090c5e43c20b6c2f504360a820a2c16d06e205140af83990462006c288834b0c7622241bc8445053615365c28cf719020d7c6e1429b8a9a32245ee8c570536510408a454d829a0a6c09d886d20861f0498e881e888b2b6c5478a5f06be2a921bccc7f170636d41af8cf484630dc41cc816d028a057c118817306f215342a8863b088a1bec70145518c8a26a4288834b04a6324c2d58b5d13a20c842a845ab80fa3de411c8e048aa319cc5d98551165d15361b88399028a246c2ba85d50c76112457d88d70a9a04e42d545d58c8a1444355437986e205cc1cc814509e20de42ea863b088a1b640a687ed113a325a2eac6450696175414d8869114e278c64c45d5829a3cfc03e85d516ca0a6c4f1888710c517563e3881110ca0a6a1bcc4f106e20e640a2870306f218ec2228ae686f319144d4851106960a1c5538a91071e0c84382826d06f243f42ea881c8e0b295c1af8a848bab22942ea47038aea227237dc57502761532355c67315fa29fc54a8aab0ba21a5c1ca87d284630dc41cc816d028a1aac1188ca11a1e22245d0817326aa01f47bc8f51047205ec7198e2d088a1124378c5770d4508c60b686ab06e20e640a2815f02e61bc437d814d194a144431d82308df73cfc03e8ba716b626a4288828713222cb2378c37102e605140af85ef0c8a111420686d9029a28dc4828b428db310348838f3f00fa0e9a118cca718b22f844f1823102291aae1cc814515262aa453186ab15e618ec1af8af48d5705142f78645088a2b8a2a8c5d10d2e1d822a6c3f51e2624aa0b6c371028a057c0b6801b15be32346e3863b135205345c88de921d6435a0b9d01726e20d1a0b6c37107320514355816d160232d4690838f074622242a8854d1cad05b636c8371028a0e6414d813b10d2218c43687f3101e1f040b681d3079616ac44482e50b6e05cc03e82651ea208640c8921100aa3c3a0b9cb690f8e2d420b6c16d02e6053403e8b508db313c42ba889d162a0d2c57646ab86e205140af839915f232ac71b8d15029a0e8c44490cb02f638fc2a6c5770b3215343568faf0d45195e4c98f471d3a0f2a300d03f08723e721afc5d10d2e0d7a2d5c5ab079517ee111833e8bf30cfc1a0805b254516c62ba874b071e1f122d5d13b068e22249b086508b1318143e1408d811a1516008864b0a8a150c9ed868d1c5115162a2834b1c510cce02e85ad0066050a197c6030c0217ec19f92bf068e0cac1438141280e0a5a123c5f10c9500461238a4f0b6200448e691df04820c9c28b813f0a420cbc3af86030c8900461b88e6b00223a2458e81df149e057c66c814d27fe4b1c71385812542313c1cc83c711e64c8c880810321fa0a447f34247848e) (q (ReplayFast.packedGroup 6 0x191400e807500c24ae431392630cdd0186389871507e2196c77240398072004400b867f27b6150c008801700723ddc33f93db051a18fc03085a30cfe3c0c7bb93b30e86144c290913b06821c4c3598fdd253647bc23340618d5e283201cc039002e004403086050c961914098851f29950186008801700c2192c340822e828b0b6422987f680c3005c008803900c204c432286810ebe15f40ac84351fea13942b48f030e86173c1188acf18fa36846798d9d08c6367a098d3170bc618ec29c85a302b21aec46240618072005c342822b0c9619142f1872f262e012e35d806c8073004400b8039064e192c32481311f7900e619391df0e62148428b87170416532c2ee8532802f05f41a380110a4600440bb817d0afa1d7c00b83cb0b7600e419f870f04d500e60be91cd02ee005c1e58011007200740f585390b6a192200bc01102ee15f43af86e7007205f48e6801d067e0e8418b80eb02ee00442be92bf0e2a091c14983c70b8e16743b38a310a720d1c0a0832b00ea0a1c389815f0c9619242f7821d08d6005c5c08da702da42e4052825b18fa414c6ce401782ee00440be91cd067e14e4325821d063e005c715874111b2203c64e8aed1446382200bc177002215f401c817d239a4afc19f8715048e0a4c00e83c70b8e167451885390c96087423585ef0c920e8418b80eb0ece25bc172875f0ce20d1c0a0832b00ea04e41438713063e005c32e8741098e238446c88e30efe203c3df86d100c2051485c80a50d32012a030cb41172e288c530404b83f60f340b6825b02de3e747a8804b00c105164f081448527105414d424782fa0cfc38a870f239a4d2a107c43d1ef105f601c8247002205dc2be820f147605f2107c24702ee00e4008857d05260cec09f820f003a0c14505801a860b0c1428b85390afa28ec1d186470c5608c2107c011048e05dc2be8a3b002205dc29c8039241e083c3234305882a0c1200eceef00390a6e0898492848f00440bb857d1fc610920bbc011048e0d1c2918247062200441a385430a4218f431f817706ba08c400d4247848e150a146c6e50dd640f420b83ca848f0c4431e80390c7e168c2198311007218fc1238011003618fc0be8230848f004437593bf258e3ddc9d7417d80be148c0be4039802200e4222828d0a72091a146c039088a0c4201cc01105360a3401c429b844600e4186868b20ca070c19792c703de115408882bd28721bb201cc0390456191203ac87d053500e61148223002201d401c90190d16419414e93db03861a2c19792c703de115408882bd0dda0e0431243118a861ce400b42cf89962bb2149c8ff0a4d08be9ed854280eb0c3401cc22b24ba005e1da8039011900461bd82930022005c03a864106f219fc83283cb067e4afc3709147045d01d603a8293802e004433f829280eb004400b83790cfe41941e586e100ea44ec1a0946b045f1c4c334407586220f6402d822f059e0e64a3540178a82005c008837109be13e432283472422008c29e833f0e261c543a191cd0d7601d221ed1e5087a47a2185d2b90c4e23ea00bc399002d0906334866b01421f3a00bc5410482005c3018292802f0dc400886450a7a17040f594cb002d0b3e11591770fed09060088241277e192c32489a904564b7c25c4241802251ac26682d506e222241859361002214f43a1854d062e469c12080d5262e0b3c11686050bfe18ec7d684350f6a08c452f8adb151e08e44b542cf8c8a1aec167454da27a1d0c1b8946b0d0a08ac11489070c8a10342f193831f5a189c3da8231159d1336325864909731aec3fb445788ae295a236c05d1f59115e5998b350df62cb2222c8fd07020cfa20cc63928e5105e948943c8023105c00885410a7a1d0c2dd826b0525105e1bc80110a7a0f2c373875f0dc227642a044158dd2241a1d1c05b04161c5c42785df045d0e763028376872b487490d843b1f210dee0b9837986e21502119ce97046639420a2cb95144100460a280110a8109061b891df04820c9c1b483d9045e18ec87542338aea08ca1bbd09d08250dae019802302850d8e3158406865f034c07181ee847f1a5c368416d879a0fc4313823f02da42e412d8e5923c50c2e0af83270bf1083e1ce83270e6e083a182c5c5079501d69a584491189005e397807510021c5438983290676005a167c31710020354389832b0ae2231215cc41527a90a5e2458a26802f4c5c397817d003a008c14b801711890a5e50b895f097e4d12149d3f30a790a3e01e803b0009095602e805f068d09461b58eef06ed02e62be8fe28073051401c80b88493112421740b9817219243258543046e176c2be875f0c06259419c873319a508de2be8a3c8173150c2be875f0c960d2c80a8603067e1fec95f83470656057c14381410172382c5778c33193e053414b4231901618048eb8fa282f30dac3e8932b06ed05b692792470ca648220acc0e702f100e629c80390a720dc41cc839f0036057c2f8863b074209540ac81790d8a05b42a6417981aa4b1c4b0416d873e0e641b8801b0c76057c1d0825502b211140b985f11e5605b41e387b50d6e148434b875f1912307c0a6832e82db0f2c963929f25520b3c781814d0c060c2a0accde915be32346e390df1721029e1948079a2760de41b14075a39a0c9c1ce84cc80730dc41cc839f06f6056403a86570c76) (ReplayFast.packedGroup 6 0x1c4c340837d065a15949ec843108ca062c01a8f2906760cdc0f8865086fb00d4186837d0a76024438986490d0e1824503833886fb0df43244035861a0cb420b833b006a024450384310a8205f62be9162806b105c794830d066e0cb4518818b0e260df4340856527b61d7c2b4817d0ad2179c2f68755062a170c01a45e78eaa0c542e180350bcd105e1868a31082e02445cf86331ac1105e3898681082e13e22cad3d9067213e226ec1f12836051c86c430d861a150a208c09119b619046cb430d8c8e0044208417d973e05f43178c1082fb08bc5cf831509ba3584178902522963b9c0c8830c806b00d439d88d9101e05f432b94c50cb616520becbfb18964ab45f34035888e170c39d88db10f200d43fb86950be2531430a817c8be3195c7098dfd138a342a208c34b0bee04e42f884110d0e27fc0f54411827210440f5c09103d517c634089ff0d0217742f885f7067e15949ed836b006a1cfa337cf030a7d199e7bb853e8a43148473b817b1a6d19762b785751745196e17d8ee88caf1b3433d8bdf0dea2fba2f3c5e71739194e6658e87182a34d2327c09118f6364c6cc905f1b2d19063208d3e8c6718cc6868c9f0c823d5c7558e248c8339ec30c8e948c672ce4317cbe9189a2ff430c8c408c4339046568e4f175a345c30cc17b1829185617a87aa8c0327fc29f45fb8c0627fa1e4c7630791137626e8c328bef0d042f8c01106e5090e2b982428bdb274445087490e962d7a2f3c67b1655137e77384de8bcb14cc66e8e6d1d2e39542aa832109e21cac2e68ef08bc30e4c1c78cf083d707ac57745df88921ccc2cc8577136a1a8a2eac7490e962ab22e7c99b0cea27e2128c5751ca505e61288178888b0dac1ec844486470c8c30445c78aea345a2aacd4119ba155473e41779b322c840ee817687a70f4c60845b59b2e34fc73d8e530dae2c7a2d7d32305b6124a26fc5c309bd16ae2b78c408b3b466c36244938d5e124a2c4cceb03c234b2208c5990aee10442b0870d0b1116563a4874b19cd159633686670d7e51a2298c565079214c22c4c5770b3215344f7430d861a50ca2b8d23f280915465258ff089b7136c44943d397d20f4c622454d8b76294a299c74b0e8e34fa293cab916422a2c5508acd22d62c7a26fd00309be50ca290ce831cee398c58b887b19a114666a08b211b32337473684611d150f6e6a08b211b3233741ed8e7c89c307240c44035a5be0b6c1d980351efd137e0ee8a8a89bb19ec71544cd825200da263c19d00aa0a9a25cc68505ca19b433480230e0d124e9158768803b007456744738c66263a231c03f0b29117e139907686470f8c19144178e2a1c3c7ee83e11462119c4d680e52809015e4c7879f13ba105c02b4377825615dc1bb44458bda294211bc23703e910f644388d285370a6c3a044258b96186220bc72121250bce2ba8d688537170c20b829b084a27ac2ba82f2884b15d42b78c3482db1d042e1871902da25e420bc8dd11961d243a5817d19ce27ac5f94415876216642768577075e45243564411a79e23a4926887088171d5438c874b216631e46bd8d911ae60c8427b847288070c842e594a487e316642bb828d0bed0f4e5fe8a8b08c230fa1e5c28715990f1e0718283287d0e8e96b8142871b3a447498b171c9a398c6c6867307261a6a1bdc5230665028e05181671e0d0de674990031b190cbe58b8e4d1cee34dc36b8d8c861b0cbc1864377a5ae3fa427043718a720cca19cc40b0f59033e20480ce84d73d6c135918a865f0e341c88cf0862339540388e6c861b2ff41c58c10860b1c542a842e5a7a60aea167c5750ade390214dc57509b90a4e8638968851b15dc784428783be07746c3426b887646320f5cd0d193e38541ed8d6083af0ca443e81d703d5096638d8ef884a34f54a328e94848f3d943e2423788ca14c2117c7490e9634aa0f5c71302de21f20bec7490e9634a20bcce9720963a4a0bbce55164239f48be8d4082df117c9ba416d82da19ec33c8c2a82db388433e8c3082bf148c8c7413180be0dda030c399225500e678589bb08763fec00280390322415a01cd06b087641b200bc0330825004600b825106e20044030833d026200e20accf77082104c61138605045a1e1201cc01700c20cdc01c825106e2004409881591482004401c806102623ddc84f415980be191c2c08519245a0f4a098c011002e018419e83710c8e00e409885270e1a150c3af86db28ce4cf44e94131802e00441b8878280c30184008801700720dc42a185230a2a08dc1a2870f0e2605b4098946721fd04c636d93450c8d018601c8061006a004400b802102f20dc4195813102be191a0a3ca73028e2d4a098c6870bc21822030c01706e2150c00b83710022094401c80610c8e242c09840618d0e182438985df02b100e600b8039002e0dc400880610042192401a81790656057e28b8f8880c3004400b815f00c105b6525801082bf09441b8864b0816181420181f502f104c62be813112c905660fa834480c30044030890b002e09441b8864b0c9218543ae82590263050419c849880c3005c01cc3710022192c05c8542802f05cc00b401d859e2b9200bc017002200e41a3801d0a424eca00ec039002e0d1c008801d0c964f642c484f8803b00441a38141067e0cac389870f0e2a4afc8e6934b0a46148427c94cb0ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x5f6014801302f249ec0a280ab00da388a055c68f045640543a68fc122560afc17280ab1f090516009927b0052051427e870b03510516036801324f638ac036801324f605f4014817901ba45bc0a28e2282fb15bc70a41458052004c0bc927b00221c6c29981fe826b1aec09a81451d5905e693d87330bc61a1435d81f7197a27fc2ab854a80db004c014822f0e66178c34286bb0cd20b64036414782761434434889b27aa086c4bb8c41035a2ff209ac30b0c95004e009854080ef14cc17a900300ed02de6298d411d2e366473e826d02f60bc48a2407799e2365c05b8d7c802700442a1801300521ccc4b1859909c215f40e883b305aa039c06983c5279618e435a807706e6510c4e9808f026a290c2d182c70416213c84d8036826b2dac5e1814702f6432a009c011002500d610d82588027004c01a8077062a0dcc0f8851907a6149c09a82f5050e460209acbcd16a62dac5dc846116fd004e008864b00521ccc4f88449006a176c009895f078a18dc217817d02720d2c0f540138d2a01dc01a80290e664c8c4f884e101be0c541b980131f2614cc09a8a330b56259c8238fb4826b10dc09a8c1105f6137a009ce2b07b604e4009413585ea1b4477394a281bf0c5459c8bd516d63e545e180b784da05ec8a24077845e00d600880290e6600d42d78cb2806b00a435d87330c961a0447d92b9035d00a60088035016e01dc014853b0122065493d830f03ae38e438e80df193e34347128d610c32385206fc0910a662f545e88b5316d62dfc5e185d1064205ec384882301bd00a605b8091032a14cc2f08077006a04d401481e5046e25ec2e7827f1162228c45f864f02f2335c66d8cdd05f608fa0bcc091005214cc2f081790485093e17d8528848734fc68b8d410e3a19cc18641e5832a14cc5ea8bd116a62dac5dc8bad17ae174419084f10e3a249a09ac077016e00d493d8135146216642bb8373067e0d0411483a2826b02448b78a4d032a14cc2f081d71c721c7409a84111c4a327c2f081e50642178411c85d1106a22d434b881d0aa908de1b9851083cb0c1469e413581222f545e88b530efa2daa03bc011006a04d452085790ad21a2c9ed8f77046e065405b853301ba17840f2824f08223c5c121871b00ee173418f829504f232dc77e8cc0852b34f46328d231a5613dc4c44243848634da127cb6b049e2f3a0bcc71b0b9e22c446588111052228c44c864f052a05e2186c5331a7a34fc50783059a8210f482f427f84fe34da129c2530f524bd213fce911d263a341af8cd0846f02dc117c011012104d601a864301bb404c09a822b00220dcc4eb40b7806a02dc34286010c92037405b803514821abc2c18647045623ec23b84f883ff35843c08b9e83af18846b640dd8c8e00d489e822b0bba12e413b801101ba1c3c249864881bb08ac85a40b7802202dc19580350d0a037482082370aa1037605b831f006a075c34293db01ba08bc0ca85e103ca07fc121871b04f232dc6608cd709ee45d42e592ec84f306547c0835102f609e42018d7484f305ec27b8587145d093e0ca8b5306fa2f0a121ce77179e3a3466886191b1907fe2f081951a7a2dac632833919e1079619b8d3481bb00d434293db0c9a0a2c12180dd03fe0794127827883cb1d540f2830c83ff09e41278b5516be227c5ae40dd8eaa03740ff8353060903763aa827f169102de01a86851e0602da03ac08b067e088c03a40b7806a075c34293db016e148400880778e3608bc01a8313066e01dc65b8cc118f613dc2c3817b01ba19e464f898519b901de0ca85e1066e0d4438d817b0806364c03b8d748807078440c437d8e362f445dc80778b9601da1a8c3211cf235f45e183398472078429643379b0e39d45e6817b0ca50c4e69e8b6b18ca33c469a823903c20dcc0f8833f0f5245c205bc035048600443aa868527b60a2c05b8353060a09e63aa873b11b6239443c8831062609e4636917518a90c4e1a9831318dd0c363aa8b47167a2d142b581e10b0e3b22182ccb90e9215bca628679192a261466440b78eaa193405b824f8eaa07fc39d88db10f20c14186824f0ad60e3c8ba840b1eee3562186c24f1aee0e3c2058f771ab50c163aa81ff0e76239441888e3111e236c43c93e3060a1d241868ce50fc642cc6778f7719c10c363aa873b11ca20c413c430599ce09e61c9831283ff1d5438c873b11b6236440d880f03fe0c1413c8d811ade172c26b4305a55a39c20ffd3e31a4a33a43a48393216634cc7bb8d06816f09fc0f28b5f27c62d5405b8b5c83cb0c142b5874b0e762364472880f10620c341c58a2521da3e941dc90b303fe07949a7430d8de641145b94305849e2dd213fc71917762d845d78bc7261e1d2427b8402848700d40eb868527b600443aa89ab04fe090c186832119d616245094243848631cc1828cc2861b26ac186873b11b2203c1a88239142a3622186ce7f0dea34b2182ccbb016e32ba13fcbbd16c62ec413f8bc483af08ac00883730b2a0cfa0cac195196e1c9c66b41958e521cac73440358c8e00441868035060a0cec116834b03ae14ec009c1950025075e9ec81d6860b1a34196832b0e261c3c38a860908121004457887d257a192404e80d7146a441426c4035861a00d41be83370122192429d8687065a1c3c7818a071e3e10c419c830508323e5c3b44337861a) (q (ReplayFast.packedGroup 6 0xec41ec912b279e01dc27686950afe1664356844703a602ac299897b026a05c41bc821b011902ae2e187411346236c36788ad030a0bcc1e086550e4630340ea823280ef25ec18a829b059e01dc06f409186d6106c95781488073004c19393390026473405b8027017204e439a8039028e02ac6fb816d0b7e2b443d28b9f0a66358418882fb012105b634781558bb611b430440ab8026009c05c81470072473405b81390be602ac0aa85bf12f2349c0b685e102ee358470582fb00e22eb20aac5bf12f625e4693816d26ba35820a3c013007247340d480270172055201cc013239a02dc01380b907b20c9c96f80390a7e0f6496f85c306d617cc9578fbd028d00e601c8148816f02e401380130e6a0c9c05b805b067a050c2fc812b0421079634881e4816f004c05b8027017207ac29f8735064e105493c868d088907ae05b80b90d06079693c853e816f004c05b802701720c9c0f2853f07b21cd42f9912b088a1a3c3a841e5802647340d4802702ab0dac19386850e6a14fc1d8875f13fe16cc957876929b6065415d8105057d02de0138013239a02e405b8155185e170c1b581390a7e0ddc0f2415580261cd401380b702aa04a205bc643004e02e41b5814300ba060c6178013239a170c09c853f0be6079203bc0b700ee05c20f2cd2712f229141238dfe83af07740f089228353027c04d80cd01b227ea0c1d3d9086213e205cc013064e009c28b86491f7a192a013c0130752009a045c6b512c61f2c75240578b86015a025c2930305009e0138542807307dc2ab8938804f15040098027064e4cc404585131482192a013c0b9004e022c0d4803900961502046c6b50d2a075c299808d04a20ae41c6408d988e25ec09a817106f20ae474b886f0119075e62385c313461b3c0c283c105e61c8c8448c0d1b2a075630a8b7a830b311c4c7404b8b46112400987110096477c27e85150da608943254039804e06a416385a30172022c00980390a0e17cc2cc81f68073009c7948013076206a416381850e6a022c05c8449064e14549b884070036192c4b185bb007106a60138603035102e62a18027017215020d6d3d9032902e605c8646828f17cc0a340579a4e38c42398d271c62015c4c788250436385a0c1cd2702fb27cc4c78a0682f3349c2df897912f605b42f08ef9065d05b6568898e828f38c4693897909c225ec0b6832f1c7216d457780df25764d4c0a38c388117022c2a040dd81a23eaa045c5430116004c39a83272a1a0f8c013820b00be3a6a045c013064e1cd438b91df0bfe43d2025c0130752004c1938345040e44ac009832700964cc41a282070452027c045829d0a7e05e4323408b8096004c19387350e2e09dc31a93310c8d012e00983a9004e081c96f40278026477c87a401380260e640be853f009603742bc8a4103aa088c013801306e644ec045864282fb004c777804b03aa08a406e8223130e009c194830f0b320a342c7864282eb503c15f80ad0635012e01380130652012c0ba417198a2304462980c18e8e1e02025c04b004e004c06e90870e3e1ccc7bb8642812325ec9448d608097004c194802702ea004c06e83ad004e075416381630b464c5c02580910652030438f837308821ccc1d587651e0623b4349899701aa44fc4ef929909b61374577861d1ac207747c581d68097009c06e80130652012c9598685030625fc0be822902e105f6263932a8097004c1948027009605d61b988008097012c33f801301ba009c0ea9317065213f40a486428097009c0ea93170096191c35787331011012e01381d5262e190c39985e3009505c600983291dde4e043e7866d04821d8c2ae402781ba004c1948eef03aa08ac116817125aa060c21881750af61a3422e8401004d05d600983291dde03740ea822b02e24b540c1843127f602440be81e50d0e06b40ba41e582fa19bc06e41ad84560c542bc9163067a2bbc6b081f109ba3f240ee918082fb07542fd80dc82eb0dcc46a417180260754116822701ba3bbc1f886810cdd05262f186bb25823a9209acb39175a2f5c0be8b7e81bb05c406e82750ccd037600981eb02e2037409a869102ea49e4045853e81bb0374321413581ba004c19481eb029204d40f28207210d04d60098373279903760f580130652192439980dd026905c6009832903d605240b881d5055a016c0d6873302ea022c7d6861f0a7e1d7c2d9895e81170ca4777808b027e126206ec68f0456176c06e8129064507ae4558012835f09bc9ea4171835a004c19481af029204d40b881d5a10e004a09ac0130c7204d484341af835a1ccc009932b03d618e44b186b5075606bc0ea92d283d704d432541e5865207947bd413580261ccc19485db044e1c5c09a8f7b078e49d20f2c3c703e5075e626823917d106be1948389287e07ca0d6c01306e619240d692bf0456191a0d6c01306520dcc95f913b0292016c22086870a8606a69ed8540832b1afc35e80e882fb1c7480141458cfe527a036c5e119e2286c69a4029a92644aa009c029002601b44b186b5148207440a280110765051634580d3060e0b6c2f582bd090e1bb2036c543002600a493d817900da00442ef406d80da004c93d8145071e34320a2c029002605e493d814500da02ac4bd916f1a1a05f40ca854524f62e7c6ff8e15140a06b45774195949a14cc8b781ff0bc9) (ReplayFast.packedGroup 6 0x145420940058146001422f40bf8cf6408a036c1ff0025015e34785dd04fa13e403680bf00ad07fe00d863b0022354c5c881ff1a060ca4396801b13da37a414a92bf2276086411582270bfe180c09c8c230e2e1d7c1d482f109de27542b48c8d24ce36e428688650fdd07fe1ba80111722354c14d8c8d054e377456f81dd03fe308c17883bf1056204c3e3828e83ff00446a98b91003640542bb863b03fd0a9e0088d53053632345c8838b003607841dd882b102618ec9568de88537006c149c36d0c760a4a147c013051e0a561b681ea851f006c00980111a8e2e141478dc30c7e371c17d829519020b7c11c91dd062a08ac95f8242852b006c147829382da004a147c01304f718ec00d412b86da178c39b930104f604ac316805b09990a3608c87f885130a3c040408581ea0212143c63f002509fe0348099094a210a13cc0fb053e077417f427583be07746c240e38e5a038a122c3911ee108860098745068d07ee1b6931a828f4ae483190b7091d039e06980d10765038e0e6857081c3039406880e30dd6091201fc0e7003600fc5c480e1170900fe29c8a5f170600fc09d9068807f18fc31d8147202e3d6c8b38b8d172217bc00892bf16da0e4c01f8177062a2ca417b9180807f2db45ab803f167e1ca4190852d048607ec8c0822106de45820a3c5ff0e862e140708b890a72297c5c1813b20d2016c7d640e780722e4a070c14701c209dc8ca801b0c762e3421a91c5231a1fdc309949922e103863a181470ed2161407380d5096a464413c91951d9e3b4436387df0d922e0418b892525422e1c2b48581089a03845c141478b4e09d425e84c32326051c476853c84f32e4413bc63f003509d63b39193028e006c8cd863f0c761b142ee865f170109ce24e88f884df10e4241426d8706507212cc833047909463d7883f0a5e12aca2283dc849b0104040939301ea45e2123c24714f20bec1788a88848f0bd41788aca848750ac120c2d501a20c6a11fc2b30629009e2dd8799004d064e5e08b7d03262eaa11bc453078a3caa119c0e7277908be1ac871e84532cc45978b23164e11845924017803e005a112c57514c505f60be8b7884471c6c38e8ba6842b2d240a68bae842326cc74e420d81a23dca105d1c503e5076e0ed83b2840b295c52e886f14e107fe6f48c8d1a0618646e941f397222db44378b2883d700449ee41e5967a05345b941db81ca167c0ce41d59f2e51cc3b4416f8e1a05ba0d4d1e5095647aa0bbc22b0ff505b63988327260205b411387fa827f0c9c3988177260204fc0bd87fa833b167479541819f9e44d47e7900120b9051e5c28587170d036e202853c81b3131436a40318e6200c40c0833081af183c33d8673166900b639b8146805714e4820802d064e036c06c80d700561cc488c85a524fa3caa0bbc32702ee4c040b682230ff5064e36b8b68830b15cc2ba8c3682fb2dc41fa8b6c82ef0c9c0bb8343058e05ee989911882f329c452d874b140505de1ec816da1d6076c88c4005800a09cc14f909082a305b41fa815082830fd40a041758e961d1c55a41718e6205be3888715150105b633c84908283108439392d9225a21a42c288a702821da20aad2b9092a125a0a8c6fd0dfe030c3b6850a8293116c10a41479e72049488c41418d2a27f2095c68507da40ea07fc0ff01ee3e8a01ac67d006902be341827d054e02bc056812b01360cd4a1f8479032a116c33540b98d5e0b4c16b8711017104d62b9835a8097012c1ab412b8bd205ba070c7490325037e39b930c819303f49b140b982a2038205bc5e30da502ae2a78f0481230b2485d408d915e1a92045c0f31f89012e02a804a80ef349420e8d1080db09f41814057833a0164153404b85ca0c64069828880731ce400940278aee1582009c0130752009c0098735064e00e4025805b067a015c0a18fad0bf204ac1b486230421015e19e805b075e1cd4193813f1eee446403b948d040a0ec4298896306124af42d2857d0c723ffa025c54100723ddc00983272672004c01c804b0c720c9c013873500ee14c46938141027e473404583b700da170c718817c8097004c39a802700720c9c03b806d011a14c410691cd0096015a036c14114821a2c172851b0051015e6938e3100ae388c70e871b0b8607c450d806d18222dfc1e58d7d043605ec892404b80260c9c39a80770a62050409f91cd1476146c2928717019224642e1804a811b00e49ed86870c8d01de0a0813f20aa19fc3e783f68073009c0098735017202dc01c805b02863eb409585c90bc6176c1cf946d03ca086429f85f302f100e605b80b9004e004c39a8327239a00e4046824d0122269403b869102e901de05c853f011a02dc00980770c5213b203bc02700260ec49e78039064e1cd405c80b7012202ac623808d134a473403b40ab8d1a0552048c36b0bc6106c528408d8072004c8e680b7004e02e41ec8327012244ac0468691281e0afc05683af0635023605c853f016e004c1938027076200e493c868d0ce24f3c2bf83af01720f64048912b239a01dc7a7859906fe004c1d880390afe02e48e68327004e02dc04883d922564f3c93c86710d1a01dc2cc86ad088e47f427784ed0d2a170c09c81d3015614cc04682510b8e0e3432a88b310620eec2d88d6c811b004c1938027017202dc01c80910272473493c86710d1a))) (q (ReplayFast.packedGroup 6 0x3ac666807b80e6074c0a780d1054d01468f6805123ba042c7bc810f22e201a40a7810723d2034403d81af11ee2174153c78b05c106be02891dd021e45c40858f79020e47a4250814f01d61a74666814f01a24d6c3c5895312220b4c878407ba2e2024c08391e90942053c0758065801a514a028c09300d2041c8f484a1029e03ac16486cb1826032442d885922e21e544488f69021206f48a08f7921e200ec16c40038002479403491eb029e041c8f48105020647748b8800323ce026402891ed05921b2c0644051a3ce0f5c0819171020a47740808f7900d2041c8f491eb029e1a54028806523c50146250804104e6262c42e885b00a2097c41d8851058a0fec0d794f880cb479c04c810322e206dc08291dd02023de4034810723d2053c06a80d300ca476416289330192182c36386c50196006a032c05923ce04140808f79020e47a4032806b0556110a035cf791486118c8d6406587ae041c8f484a1029e03ac06a80d101a61e1c3c8883f10c24ed421384d50c1614bc36386c521e21d8c33080248007000c3c8886100c9000e08391e90942053c0758003099d01960a7810723d212840324003820645c40808f7900d2041c8f484a1029e03ac42c8003020a477406a82c9058a47b48ec866300d60f24234406b820a477416291d9059247b40808f79020e01ec8f44001820e47a48f584a1000201ac8f383e7054e406c08081051ef2477416482c5043e47b48ec885d1eda1e2c03dc0ad08f6205c8f18a4300f50a9e8f5810723d21284153879b10c2087a153d1eb000201ac8f383e7019a0a9c7bc810b021247748b882c9058a47b48ec8f6d0cc64b3402181a10af646b484292d7040e2052153c10723d2128415e91dd021e45c415382ba857b053c10f885d0f1623d417388ce854f041c8f484a1029e03ac2648073029e0344153891080d7041c8f484a1029e034410f885d10b61e2c428806b23ba0414087810b05ca406a153cec70c3901ae08391e905920b148f691d900d6095c8f1406b847a151c2a4806b2281000608391e923d61284000901b0202040c10f8f7900c645c408391e90942053c07588590007000c7b482790c39087e0a7810723d2019607584ce8007018c42e88590f16003400180808003041c8f491eb0942053c0758093000243c403281bd2529000608391e923d61284075800122e204247bc8063043e3da413cc9092281002e7bc803b00c6477408391e90942053c07580d30116133c4c5828b0522216452191d91ed251a41c291408003024c08391e923d612840a780d3043e20cc00680630002002c7bc810b23ba4ae48f3808b08a20a2c14f82910c9a46b432c91d8843f053c08391e901d6514a0add0850606479a0a7c14f018e053c06a91ed02b6087c8f1928d0c561da210fc15b23d6041c8f484a301d610fc7bc810b020204248ee901b22e21b2c08685a9215d056e08391e90946053c07580d501a21edc95c91e323ce10bc21f80990066008c7bc92a5021604040ae917123ba406c878810d059201940da9342829f041c8f4820f23ca10e4088c05323c5043602193712359041e0758113020e044408691dd203645c47bc80930076018c0ad91ed04f20b3c0a78081235a0bcc36f830723ca0a6415e8605043e1e5432591d9054e0b148f384a527210c1e0ad8305818e47b2167c15b23da04340889171020e406c08991dd01d61e243ca82cf034242147bc803b018e0a6402e8043015246b414582910c0a11048ec430383224504093893685ff205c8ec42fd8bde006a167c15b23da04448b881072036068484280c7059d0bce0db876723d50b3e8f2827902b647b406882ce85af06448a042cf8f0e1d9c8f582511d8e43c213cc10d1ef204448b880d105b5056e0868f79020e406c01d811122e203ac167827923d6056c14c82d7010205ae30e816b245e421216bc15b23ca12b413c91eb02264774164810d1ef2018c083901b012604448b880eb0f0e0b5c44881b32281056e13c91eb059e478c08991dd059204347bc8107203604448b880d501a23e5c179842f0a564ae430583cd0a8e479c2548191089e450442a885705ae22dc3cd8a1d0d520bd40ad4279820e406c0889171057604448b881b7020e406c0868f79095e03ac08991dd05920b3c031896d0f160344172829904f2108c83183e906764b02179c10d0222035406891bd0c390b967bc917105c3244416dc61d05a705ac16942d78f121e543c3811323ba0b240868f7900c6041c80d803b012604448b880eb05ae22440da90f105b304b405482912902476216bc0d101a6033425684a923ca479c17e855b100a0372167c34d23ca12b408991dd059204347bc8063020e406c049811122e203ac16793910f2a0af413c42d39d8e421215ec03b0c0a0af42d1828b015109e60498f7900c62244403803b23ba290c8d6827917f10b3e0889171036e06cc0da91eb057f450493b90f0857b16b415dc1a121090ae68b88f790c3a05ac3f39084855b078457842a1a4563caa095c0130d0a4bcc9bc86bb0ffa4bbc0958fd101ce14120c2cdf70ad20614a0c87e4830b1f6c5f28df7124a061410d82ad12e20bd43ac8a390d060d3c15093d527ea31241cc89e8855b18c46fb427584ea26520d6c1ad0d890a9e23784e50a72103214dc605081909f631482e1291907fe2ad8f108147) (q (ReplayFast.packedGroup 6 0x1568a0818f2109012e3ce901a804b00247bc8001010d002603981d30c3a073403981d305b5000e389870f0a4611b2000c0d100020154001901b02020094001901b02023de4031810523ba00248f5805522e206dc08391e90b52012c2508001029e03ac068809723b201941558a43010a1e1c3c687910fb2218413681e711ee45041778f68812f018c0db85a90942025c16289491eb203243ec878b03ce0bec04240658002034c109816a80070194842805522e2012c06881910005019602a81a122e1015606a80d101a61154087901b23ba01548428065021602a60cb914080cb01943cb80d101a6035422a901b02123de401d80eb0151019602a908501a2034c06a8455203604247bc8001029e1e2c488816700c90156000833b01a2034c06a8455203604247bc803b021e47740a780eb148646b447a829f0f121e54054404b8012000438a80ad228215843ae857b0096406c0c8819722e24214084810f23ba015402d8a43235a0b0414f8b2a80ab000405691410096406c0cb90850012107c389870f1f59012e00480010e2a02b42b0857b0eba159c8a080cd020645c40c7908500aa4c7419d832910fa0cac232804a815b08340004065a1e201460978914804b058c30e400b91021642004c00923c6053c083815b015a00947bc824d0f2221848f4800b203604148ee806501ba169c609805080cb002c80d815b22e204348a0818f210a0154000800923c602b40128065029e041c7bc824d0f0e20cc8f480cd0a8e08f48f383e710f9043600491e3029e041c0ad80ad004a3de41268787106600048f480d10266061c48e810c801700248f1814f020e056c05680251ef209343c3883322e200048f480d10322002c8a091e70266061c2a3823c815b056c05691708013056c8b880091ef202b6080901b000203440c88f732281019e0da836121e1002e0d0800a802b063c8a0400982b645c40c690f1036a01cc01280630002041c8f480eb0f6e479424f8067020a4774056878b1eb247641098015013202548f391410266002200ac07302b645c43db91e500ce04148ee8063031a43c40da810723d2127c01280ad0f160052056c0730002053c08391e901d60204035803d0159063600080d102c704bc1938162804b056c00087130e1e0344012861c82b70004389870f01a204247bc815b23c6063401290f102ce16ec84285230a79063606680d501a6143c8ee80d108aa406c0848f79029e24443c487950002034ca31804305160a448d691d9041205ae194828082b7056c8a080d101a6035422a901b020e47a404981091ef2018c066850f23ba0004389870f029e009487881b9060201420adc0d101a6035422a901b020e47a4066850f23ba04247bc810b119e1e4c41985bb01ba067c086c5470219042e00087130e1e1c54069828b0522042a086c23d23cd042e1c391d8815b0cec842400b86064212001c35522810006000800b2036000c08391e9021647740a7876723da250c42d8795021901ee17e83fa8007002c80d810723d2000c8f28001029e035406980cd1ef2019c8b8850f011602b403d91e2815b086406680d501a645c428791dd020e47a424f803b029e03ac1e780ad0f2e1e6c9ad883b10c224bc2c983fb12861344393842527c25192056c0cd01aa034c28791dd0b76233c145829123b207c41cc9468811747748d6806b2716010a03dc6050035019e80d8f79020e47a424f814f01d601ec429885d099e169c06e854701a206844a0815a8017000c8f28001029e041c8f480eb020204140818f79001601948f1805900ce01ac040803d210a148c14d80ad0739019e08391e90002000c8f281010206002c03291e3093e053c07587870f1e1e44406886100ce13540819171020a4774080810723d2053c075806d0ece47b404591e7108e181401c863f222d022e1648069224207644a6801b0c0a290a033c001020a4774083806723d1019608291dd02023de408391e923ca053c075804101021e443c5886100ca019e365805080cb041c8f4810322e204148ee849f00d2053c07591f509aa479c2d3819f228202540d98015802a01463b391ec801745c40b58f788007000406a83631f2d000606a800100064794063843514924b02001d1eb0006479c06880d301aa041c8f485a922e2115480d81091ef2043c8ee84a100160a2c14f8291235a476440b865923da193416486cb128e50c442f400b81a2034c06a810723d216a48b88455203604247bc803b00c6043c8ee84a1029e03ac46787970f364d6c3c5886111ea01ac26886c705da4d1c2c5892f0856478c30580668007041c8f485a922e2043c8ee80d101a6035422a901b02123de4250814f07ae000c46787970f264d6c41982850b0e113a001c10723d2053c07580d305160a7c14891ad23b21964326845110a620cc3c5885911ea0bd42684001820e47a48f584a1029e00048f28003203601948b88109021e3de48ee803b00a2479c005808b05ce262a028c1091ef200ec08791dd00a2041c8f484a1029e03ac267898b10b6290c3ca88cf05160a4417f4065812601a408391e90942053c075806500a2041c8f484a1029e06bc7bc810b23ba0b148ec821f10ba216c9ad88510f2a0a9c8f383d7050a0d94227852f2282151c878838503190a9e02191ad040e0e6c1c282d6835f041c8f484a1029e) (ReplayFast.packedGroup 6 0x6dc2d4804d01663de4011939308ce002e3c38547001501560378054812701948b884b1012e0f9c21740658126406c03284b108ea1842032d1e901c2002406291e301523de49c9879110c21e1c41f878b01f2018c000859300ca43c406a81c102c2450404a80dd037647ac1d7820081bb127c06291e30142000442182c301d212f48f6869d04dd019624f8065001203148f180a91ef24e4c3c387af0f1603e4031800107ba47ac2dd819f0402450416180950372210a032c00f210a045c08c80648153012c049c00f210a02a4049800f210a002406a90f1023204dc8f581bd01ba233416192b923ca06a4297934901da03c47bc80eb8b6e477206ec0d521e204dc8f5800f210a046406291e3001247a406e80e1a572479206ec439093e031e1ee852f0f72212490040c5801e421400480c720364ae48f280c523d203cc0d0819722e24504a1a8f79041e0a243c380d521e2094409b91ea81ab04b448a40c5a57212c4062405d801e42140e081c700b9034e9d1808081a31204273857d0819033625f81d10b49031e000847b219d031623780970c2245c204bc4b1000203147bc84e7012e013480d40c5818a479400790850012000403980c70f0e068480d91ab11ce156c14c91eb04a243c40e38fbb27f60e944ac40c781ea003c842803d00e612c4004800100fe020414c84e907c226043758a42818b003c02a40ad8342406a04bc08b0b8a45c2045c00f057501be29780ac808b01141ef8249216d01ae0079085038a072c02ec01522e101168f185a723d200040228009011601069c993ad04e500ee0a1805b257d003e007804100de00ec8f1805d0a460f7ca25840f0afe1a340aa403b8002003c9dd8f7900de406c01d80ed0126018c020800900d647a42e285b9096645c48f581b7012e479c25383d10322450404e80c710a6215c3c5879b018a1e9a063d1e7089e151c0e48354818b287450082c305ce03a407091dc8177031c2dc895f20c5025e95c804080d7010400093bb1ef201ac24e808ba572479a037c00f00020c642bf92a126310106000800f27763de42d3800923ca01048f4820f093e03e403591e300de133c42e878b1222406c246927880df01ac8f180f9001e169c0048001219e406c2648910808301048f188e72036148c02e800f0b8a45c403782d68083003c2e291710b7247ac00093bb1ef203d48f2800908760104040878704a23b64878406b801e169c0049393275a23e2029d1ed05924772007c00f0a79010e02e8142801f010c8f4852323c6003c284800900024eec7bc804127261e2441c82fd07f9003e0008439087e47940078f788087000402184e7220612dc028cf2b0a85010e2c08509001250542918f7923c60104021805123ca0a644e7883d0f222444040901b01ee46748ee405189663ddc74e4043a3c650547bc800122e2010c14c84b32591010e07a8041001202043c48839139e0fe48f283cd084500260049171008647a42e280968087010c0049171000201442e081ee80a300240e191708087010c00491710116034c0668f7901a2000400491710116034c0f68053017603141da8043019a01448f2828b0ebe0adc15a91dd1486498403540d380861e740049171038243c40218f7902ce421418e927b26f5014e0458043001245c40f480cd1ef2014c068d37b27fa421400f816702ba43c2029c043019a3de407c83b500a2479424f8069056e1d7c8d682af056a014a066c04d25421f82045c0430f3a00248b8800103de070487880431ef2059c842831d25424dea029d1dd1486489c8ec405180861e7402184c5001245c40008f7900a60144842831d26f61a4404580c988fa1d7a04bc01103e1022e9bd831d25a2500a028cf7900a6478c004917102ce43c40e08051122a00cc0b0816f087e10cc7de801a80a7010c004917100a642140b390f1038201440b0816f258242da029c1210639010e02191e300a6039487f808b012e43c4004917100a607148f584c523ca083c297828e812f010c088408580023d52029c00922e2010c8f18085011643c40298f7902ce4214291805d012e17043af81432422181c15982c6812f00248b8800103dd022e042800922e200048ad40858002010c8f18f551ef2477480d80850d9647b412b91e5012e43c40b3908506f618140454097801245c4043c001010d0216000804323c63d547bc800922e20214521860506f642140b390f1010f070400881ec810b00248b8800127e247ac250804323c63d547bc806323ba406c0798093098a021c107825723da0b2404b85a70ef206ec0de8084815b2424878409783de07c40d883b51f99021e01d80f329a61e4443084d080870004021843f008b023c7bc4043808a010a042c27921e1011600491af22e1010e0128f7920364774021883b004a3de48ee901b008a010e3cb885310ba233c021894305160a448d691ed23b2081c40b82dd0506479c32694f8808b47747bc8045012600248b8935b0f1623d4521825f010a421402d8087012e47944ce806321e202b41808304815b052c1474097a10a26e44e74087a10a018c0198117024a049c878914103720c048f6823b23ca0f3c24f8429139e24bc1fd87270ba6109435c88a2810b00248b8813902ce40d48784065922a43c2012c001011d002600080091ef20094878816527764212012c909004a)))) (q (q (ReplayFast.packedGroup 6 0x7e4030800722e2071400093e6802b002c8f391e521e20f5c252800d001e421408c8069000e45c404c8009000244c41ee811f036247ac8a09351235a011c00a845110a61dc40fe91d90eb60e142d08188802b000404e844b0016193405282cb070a1d94014400da1e2479400591e7001e42140048f79007a003401180150509008e006802f001e42147bc803d21e2046400591e723ca0f5c2528069000e45c404c8009041e0be48f6806523d606f41ee87750f621ee40fc885110921144216864d014a1a7c9a480f701da477480d82a91f3500360178f7921e2002c8f391e5094a001c8b8852f23d600341078421253e4aac363854705f2014c4a091ed289a2152006c00722e216ec0e2800f210a00f400591e723ca0f5c2528009001a47a407c80810f0e1e4441f883310c2495c4a0845100461342006d1e5000e45c400591e700124aac0068547090a250480d88530f162442017c00f210a3de401e90f10232002c8f391e507ae129400391710012478c14c80c723d616ec01791e92556151c4a08853107601ea017c00722e2071400591e7094a00249c980f90f0e1e447fb883310c253e411e91f500471a5c2a3902923d9003600391710002003200ac84510924b0c3c886f7226100362de9102800f022c80d800700c60a92003c015000e47a42d480fd0016479c25381b70132003c84280090096003442193910ef21f543d9935f031e06940d181e7228200bc003802323c647a47708ee307be00dc878804d23da1b2c3649288806f0004045901b0046478c02c80b10516026c0968fbb006e0dd41c281f904e24762025c02323c6012c8788055005e095c8f682c900ba4772017c0070116406c8f2802f0f3a083a017c00b005e479a02ac0070116406c01191e300b2026c00a91e90b5203f40db85850016479c0079085001200043eb885d03ce4a9c0c782ef01623e148a091dd05520ac40968ea3011a085c2af404b8586001c00a91e90b5203f40db80090002012c8ee80550d8e01748f6804d0f661f5c99781e6809b003c84281190046478c00a800900990176045901b0046478c02c82cd23b20484a414055801e421408c802323c6001c045901b002a47a42d480fd0016479c253800909a6217442f87b3116e0f748f290ff216e04f4260860b23da0294350404b801e421408c802323c6005400391e90b5203f400591e7094e06dc04c8009012247b402584d310ba1ecc026c3dd04ae4792025c00f210a046401191e3002a001c8f485a901fa06dc00482ef03ce095c3eb91e50f660f72011c0070116406c00a91e90b52002c8f3800900820a92003c00f210a02b4026802323ca001c3ce8298800f001c00a81b70016479c035827f005f4d6c0258284804700042118023096600bc8a180b2805f12240a993a6800f000401780071ef2012c82c91e4809700540078054800f01cc026800b0002012c14c84b3086a014c31384e90c5647b40038407059a0e048ec404b809a003c8f180150002012c8f284b3084602ec27383ff0a79012e004800f210a012405e80810f0e0b0c00591e7094e00047fb82510c1643c403391dd00ba012c25b86e3035a006a025d1ed0d3a014c036402f817a003c842804d23c6012400591e70012012c878806f1ef200bc8f2829901a500be16180010966108c01793ec80df012c87880eb00cf000416282c923b247b404f91d08097003c84288df00ce3de4045804a80cf4b0c3c687b30fae02f4161800f210a01348f18049002a06dc004800100e6020403f82990966014c27585a703ce0ed41758fed23b9014e37586df00a5013600790850342239c80d4015a3d6013400a80670116012c1074067802a47ac026800f210a019c037829880cf47ac032c4b50b7200041344015a3d6003c842800100ca005425a85b909ce121405640158012003c84291eb010a3de401e80f501021e444308787009a47948f4808b2036019c87881b5002a024a033d1eb00ca022c80d8059013647a4147804d23ca002c8f384a507ae00240079085010a3de401e80f501021e1c41f84290e4e1e444308069013200047708ee3039e024c0d98067228204b49fd844b06ce47b41f1860d006e07e43b5811b023a21d427d40938136002c8f384a507ae20fc21480690132000444882c301d2130c8f6869d09a10216042806580ca01ae07780f5054a406a032c06b096a002c8f3804d23ca12941eb91e300ca003c84280690132000404a93910586024c04d80e9002b072c00a4093801e02b4842406b8016479c02691e5094a0f5c8f1806510b601ac2148069013247a407e91f501264e4404ac1b3036a0afa049c6c70c16003c84280490016479c161869d23da130c362864d003617bc4db406f8342012a035c00b23ce01348f283d71082019641c800f210a012403d404d8002003c0268045097e10bc0118f970002003c02691e90f6e478c2a1863b25323de421f801a809b12fc2dc84e709d610bc7cb80cd0af6220c019c63d0a75002e007908500ca45c4056800b08fe0322005c06522e203148f1800f210a0024000809323d200cc072849b097647ac0db85a9031e013405991411ef2007c9c9800b030d00ce037806522e202840079085000201ac0c791410ab607fc235803300460fbc0ca818b12a202d2037c06522e2024c8f480c523c6002400091eb0942) (q (ReplayFast.packedGroup 6 0x2974002804514d61c6c02480230cf21cb429c8645009629a43a4874702f2299c53792bf0ffa1c7a025c04514d6008c33c80050e36280c29c8a6880930a5400880050c7a299453684210e5a14e40ea81f128364632023c38f0726296c1cc8a5c808b29841a5853d0ab22982020c1f10a4609aa01fc63d00670db409f402380222df40198b5114e2008c0f88bcb03c22edc0f59443213100ce0088b7d176e008c5e581e1072600e45eb836d00662f041dd8829105e219444791730b0a0ea41d8930100462f2c09c93cf1206107c5d540338046267c5e54023973a29c40198b5100222df45db814d288607740038bc10b4e256c4ab857f25422cdc18a81eb21b244042dd8023040603fc174910f221a12842c68778807b1fd4095403b800e062a01bc05f073900ce003801100260ea453885390325001600880130e8a00145c48b6d03c207c401f4005803600cc00980c3000a0a1c5c3806d0ade14e452f8b8312aa1c74433801116da1b5c3b987a316ae19cc5c08b29015e2e3a019c01116da086400d822b1652009c036803709ea07cc01988290d2a200c3fb8267117100de0088b6d03ba297a019c01304f6082a013c2870035008e2e282108043094c012400b804200dc0198d3316c2002c67d82fb155e01f413287f3105a28aa005c219007234d40088ce907262d840138185001e33ec00583f3155e04ec03e81dd1e59002e005863b1a5e13e46988747004e003c38e8185001618fc5b08d3305f61a5c01140278042009c01bc63f0015009e0138033802233a2013cd0719f62d84557807d1a3634cc17d800b0d1a10142c0863b1a5e1084013802f0f3a2732017c7451f21009e1da88ef046616dc21a81dd1ebd002e6968b610022004c017800b004d00be0088ce916c233ec1b68aaf03e2077403e8f5b26e2405c0fd402986da1cc419382552299002e5b08c5b007234d431e8d2f0e5208e42e5800b1146186c67d84211a35002e01c8d350c7a002a013c0131a6633a417d81eb155e316c68d8cfb029a01f40718f3f0b6e4402010c0391a69002e67d802104362fd469788971a0e009c6998c0b07ea1ffc00540279a0e21944928f77001e0fd403b402198b634bc2e58021112e291c2fa8d0707ea3ddc005402184721fbc131807d155d001e0098005800e069c36184490e663d3c29c802701d200a43d081091462101c002863b00360084199836d046100860038733034e112429c8f4f0d86009c07480290f4228c4002863b0036101c084836d03f6516c1184005800e15dc008859912c6069c0fb85391e9e1124361802701d200bc01481d30e661e8422a81091462101c01b944303d61a54361863b0c52189400d85030462028c2068f5300424a845218457040a0a0c00240299e9e001c22481a70d86009c2bb85390b3207dc43888050de21d1451885f300523c240198340805f043c0898870804f001c2cc85770392158c0e1859b12c611c492640079e9e16640038871007600bc009872d233600f436e86e309c6247c0e48026807b004c003859910e215dc01d819d1252191201dc5990aee12c425b8534804f00442cc83eb0e7a1bc2003c007004e004c01bc5770b324b5c008872d0a72070ca02803383d600ea013c5770b32001c96b83a9004e165c02d862d0025001e00990110aee001c00992e70df1001e0038644805f16640194007850e00442cc8577005e158c2af870d000e055c9fb80cb13c900be2cc802f00673cac009402f850e15dc25e82a30b32466c009402981560222012c2390001006602483d50ede006441b85d90f6210841468536802b05647a9400f802a004c61b800b06da05dc0088d67001e18f409f401fa1aa3e9a007ce49002a30dc005801306da05dc7218327067e08645d28185072619e422c8829104d002e008800f1c92004c31e800a801f328c6b3800f1c860e4c0098015186e2e9417d822b0c7639141dc8eff10563444452805720be391a007c015186e06146b38ba505f619e438d93591a22003c00f87fd0049003e0c28d67174a0bec33c871b26b2003c68840258182391a011c6731185007e65187a9226600340004015802a00446b340158026007c7248ba505e20054651828b0c7e18f47218e452266086c1308f6e803f007c5d28701002a328c1c88e2f104e20ac4098a2315e1007e0c283910cf61b1c1da828b062a0bdc57881f1145607744148ecd1161005600a8391030a1d2c00f8e490cf60bdc01192f11c95008e00f8e4905ee1d2c1da828b030a0db418a8ee72005007e3a58013174a0e440c2863f0c7a390c72285cb006900561d48d10801f4afc006c7450025002e651913305be07ac0004009a65602bc263400785c6055a000c00923d2003400f842f07d210d400a800722e2003c00085c510fe13ac1f280328013002c8f3801523c60f440128f79001203e421f82fd21a1007e00a91e3004a3de4006800b23ce002425984bf23d247ac21f939300820a3c3c3858704b1005600a800d04ae0f7c21784bf00a1005600a8045001900561a6800d800e45c404391e5000e45c400090f1001a14bc9f891ea801b003400591e723ca00543d888511282151c01191eb0a9245040039171037e061c00f92a480471d9c8f2800b23ce0f5c25290f1002a1ec442884510c9a00340079085023201a404c8001014a4d448d680470ede) (ReplayFast.packedGroup 6 0xa4c01740418ff600c6009836d0c760c9c39682270bfe43ac540402f80a2004c02382df076a012c071800b0082005401780e7011d00be3a28a43045600c4026802f220205a48c04051876a07c2023c0130c76002e0098745001500b698d8309005a092c0fa400b801601040278923003601f411081d7008d002e020804f1246006c03e804b00160e2c10c937100a100fe00a80130466090411f8f03007d01461da801503e23d6c13a82fb104e1fc4132404f802a1912025c0150096003489d92bf0c8a180c8e7875e809b0bec1788c428097004c39683a90a7a0116777832903d601e2020c53d008a2d240208bc7129e004c3968baf03d6012c053800a809700e41da838b0f8e204c415941b077501160208bc7076a0054011801306da0c9c1d4800b0c761d2c1c58bc50e3619e406f81f1283650cc1dd8825026a20b4492877f062a2cc43ef926c8083004c305804116920db40b6803280830ed4a0d81f100720d240099443042a4ffa00ac0130e8a005201fc72d09b100a65cb8b59173211845a0401582e60052012c01301c6508c89d401f881a00e41d3946e802b004c31f863d0e5a00440148015007e0b7c020801f0a72510c1b8854d00961ed4022401f80261cb431f8029002a0044020801f0a3e145429180e303e229043da8039211e290a00fc01f098a0514009872d0c7e00a400a83f3004a00442eb81850096290c5d38ea9175100a600f84c5002609dc11880130c7a0d72012c0130c7a1cb40ea8509002618fc31e872d0022009400a80430082012c16f8a430052510c1b8854d0f6a00e2025c01f098a004c39680110c7e00540218041028a1034098945b14820e0414b4043864e0f0ca2d81fa8053004c284872d002218fc0128015002e004c021802901c6147401c40418dc20b5415040258026007c262823104ed007e02580130dbe3cac25a81d10dd618fc31e872d00224da4911803305be48fc00f801501ce0344520837b0f6a00e4521804d0261007e009804b2446004436f8f2b03a24da42dc863d1f2e1bac13b82df247e010401286b728de007c13580112835007e7a1807d1eb63e4479f8f9f0572007c0da82c901f60534256947f03561dea012c0132446004436f8f2b03a24da42dc863d1f2e1bac31f82770072290c026804f004a0fd455f82ad04d500960128b10809f0e54000825d1f390106009863d05be012c91186df1e5616e437580410072290c29e804d80261b7c79581d10c7e1cb4117852a8083004c36f8f2b247e18f416f92230e5a00440e893690b723e5c375863f04ee1ed4026946f07ea013c295822f1486506c020404f9686329c03e801e809b31cc66181e304d5012e009804b0c7a09dc0268173046101361ae8012802b0ca495f825507c60052025c0130c7e1cb40cd852300060f0a023c011202e00f60f88f5a806b00347ec82d1072a108c831863b0b4500660098035001600f400c871d008d00f601a800b00222a8c5c5927b154d006601a800b0026006455b803d008f14e4554403d806a002c009872d00120a1c5588007155a15b431e8ab302822aaa00cc0350016006433d8aa724f629da00cc009006a002c0038aad0baa00f4554856d1196219c43988a5006a002c0038aad09e615b42ea80130e5a243c4868aab143e4b640388ab10c762acc4f1842126161c9c29b858502461da434a803902fe185c3e48235003100f601a800b0a72004a01ac047006a2adc01e8ab50ce6004400480391546132c127403d807a011e0088ad4807b2a9c01e8ab10012169c02385d5009613e47fa8035156e15cc009872d15521c743f5867b045629da025c0130e5a169c01e8ab1154e011c2708aad006a2adc00484cb0bba0fcc2028aa908da3d3420e867b10ca29dc44591572996074c240848b0301011e06d804e807b00d455b86790e3615cc009872d00122a9c3f586830012004c2ea83250af62aac0a38ab308421d147764035954e004456a80130c7a2acc01e8ab50ba205d42b980390c7e2ac438d8675006a232c53b8899148200242c0892b155100f600986890b4e02e43578f2b03a2161401e8199074205242d2403d95462b540f086b1077500c654c863b161600e411c82df004f0a5400040098026002413b806c8013004c008803114f600245478049003500260138add007a2a9400d822b001100f655d803905f6009c56e838b1dfe00f456d4031957600e417d839100962a940188a8f1dfe011a018c6c7004e2b741b6827b0c8a17743408031064e0db4398817b0c59012e02583a9151d012e363828b062a2aec0138add009615a4494801a809709ec1a4867b00720bec0618adb04720b7c76e8244804f0144547804d0072009c036804b14f6004c05f88c1114a417c023c04700350146028804d809a006a028c0130036011c0258a7b0072009c03680bf119220c445f88ad022a2a941cb8fb51575012e008804a809b009c03680130d2e011a025c01b004e01b401c8abb05f619cc009863b15b61a5c36888c1114a417c5478049845618b2023c63b15b501165218039808e00e431e80128073004c536800500720894531872d008a29ac0a08a64808f00e41128a63008e01145358023009229a40a880048093008c01c8225008a29ac33c8a63000a0114535871b008e001c533874911d621ac50f8a64807300e453982950022))) (q (ReplayFast.packedGroup 5 0x7a003c011257e002480b8027002a0c54521800d1306000400a80130c8a112429c8223000a00e401180110e5a15340049017004e510c00383d906d6197423692df000602dc462946f0462349c22b869501b205f2006c009202e00440138015062a290c00292bf00170024009872d001a04a4000863b03aa004480b8539002a0dac23681830015003600980010e5a18ec0ea80110012405c00a85fd0bba002e11881db0b72466a004c34700260004008872d22761534a218539002a08649b887b5007200240058315048e00dc01a400b802600043969443002244ec2a693710f6a002429c927b04560d0414d832d00762b9c3da8a29231642840c7914e8007189c76b8f2a8003003429e8029004a00840098003003a18ec00d801100160054396804500321d2c0f88ad5000209d44fb86790e3615cc3f54001804e00047ad825b04ba459c01f9180805300940098003003a18ec00d8011001601f40ef803c804b14f40058013000618ec00d80150046132c01c80210022009439680450056078c016802f029a2ec40148b5c805f004c39680210006011431d8b4b00522cea016d10d04224ffa014c015004619e438d800b0072004c0108003002218ec012801b09961cb4022802b03c61d2c1c583bd20ce15a417b8229254200a2015c02303ca2de45aa8ebb0cf21bba013c02f002500769b890170441000e02780030ab214f2001c011002a008416f802702e6002c0128003005608ac0f8833b0f6a3d9c2728f29003a0602015ca43062a404c5168347019e057a001c71302e60ca40f8802300720014a0d84cb0f6a0cec0018a2d09f218242e180d712021a3427288251db63a62013c0130022008416f80150e5a009c18a853d03aa00ac1a1821d202e148c2728a4304620012015c01500261cb43028227045a17fc38b84ff0a020a7495e81831ffa0672013c22b067d0086009836d008214f40098033064e0db4015802d00260c9c1b6872d0066037c1d8802b008e3cac007801b0b460b1c38f8ed70cca020c2958230801f4dc480b931a80170054009872d00160084013801106da36144de8d7f15862ddc019801b00fa003c023831518123fbc10d8f9126e246e2023c32726020c2403a400f86da003c02187fb07ea4dc47ce40278022004c02382df0016009a023c0130e8a002c023801116ee00540248221257e405c1218a428093002c0088b771246008400d807d18e200949b88f3f029a35ba023c01300220034017c237262e4afa013cb7718e2360411c80268043004c31d829300261d14005801116ee31c40108d808017005400983b50096002c01783150092090a017c00b0026) (q (ReplayFast.packedGroup 2 0xa5400187fb0002004c001800f064e14e439680310066006c02184490aa608c42dc8f2b04fa05c431240038012001402d80010026405c3968539002a0dac7d681430bfe005c322801b0006187c8cc8230800b004400a92bf04860004009800724f6004439692bf0a9a002480b8027288614e452180050016) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39927 : (runProg 6 (evenMask 217) (s39927,get4 s39927 0) p39927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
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
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h84 h90 h94 h95 h100 h107 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,Z6927,(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R Z4540 u38 38),Z7637,(R u1 Z825 1)⟩,⟨Z1744,(R Z5236 u38 38),Z1744,Z1744⟩,⟨(R u116 Z2598 116),(R (R Z5718 u38 38) u107 107),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z163,Z3750,Z7092,Z163⟩,⟨Z1070,(R Z4777 u76 76),Z1070,Z1070⟩,⟨Z1961,(R (R Z5445 u100 100) u107 107),Z1961,Z1961⟩,⟨(R u126 Z2803 126),Z5839,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z361 71),Z3918,(R Z7238 u28 28),(R u71 Z361 71)⟩,⟨Z1205,(R (R Z4873 u76 76) u107 107),Z1205,Z1205⟩,⟨(R u121 Z2119 121),(R Z5528 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2944 57),Z6714,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z625,(R Z4328 u38 38),(R Z7434 u28 28),Z625⟩,⟨(R u95 Z1484 95),(R (R (R Z5127 u38 38) u84 84) u100 100),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2391 126),Z5633,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3337,Z6813,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3595,Z6975,(R u65 Z22 65)⟩,⟨(R Z888 u26 26),(R Z4614 u107 107),(R Z7692 u28 28),(R Z888 u26 26)⟩,⟨Z1773,(R Z5254 u100 100),Z1773,Z1773⟩,⟨(R u116 Z2642 116),(R Z5740 u38 38),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3784,(R Z7129 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1098,(R Z4811 u76 76),Z1098,Z1098⟩,⟨(R u7 Z1986 7),(R Z5464 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2846 u63 63),Z6001,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4022 u76 76),Z7280,(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),(R Z4901 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2175 108),(R Z5556 u107 107),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z3020 57),Z6734,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4376 u100 100),Z7471,(R u14 Z663 14)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5148 u84 84) u107 107),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u127 Z2441 127),(R (R Z5656 u38 38) u100 100),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3385,(R Z6842 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z7038,(R u1 Z39 1)⟩,⟨Z938,Z4686,(R Z7749 u28 28),Z938⟩,⟨(R (R Z1839 u44 44) u52 52),Z5290,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5766,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3828,Z7164,(R u7 Z309 7)⟩,⟨(R Z1128 u94 94),(R Z4830 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2022 71),Z5486,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2868 127),Z6203,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4143 u84 84) u100 100),(R Z7322 u28 28),(R u90 Z486 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5091 u38 38) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z5584,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6756,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4447,(R Z7523 u28 28),(R u71 Z736 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5169 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u108 Z2493 108),(R (R Z5674 u100 100) u107 107),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3439,Z6875,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3696,Z7068,Z88⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4757 u38 38) u76 76) u84 84),Z7824,(R (R Z992 u28 28) u52 52)⟩,⟨Z1905,Z5427,Z1905,Z1905⟩,⟨Z2758,(R Z5799 u107 107),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),Z3862,Z7197,(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R Z4847 u76 76) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,(R Z5510 u38 38),Z2072,Z2072⟩,⟨(R u116 Z2911 116),(R Z6409 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4196,Z7385,(R (R Z544 u76 76) u107 107)⟩,⟨(R u95 Z1379 95),(R Z5108 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2344 u125 125),(R Z5606 u38 38),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u127 Z3254 127),Z6787,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u14 Z774 14),(R Z4488 u100 100),Z7587,(R u14 Z774 14)⟩,⟨(R u65 Z1692 65),Z5212,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z5694 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3498,Z6903,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z6938,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z4560,(R Z7647 u28 28),(R u65 Z845 65)⟩,⟨Z1757,Z5240,Z1757,Z1757⟩,⟨(R Z2611 u122 122),(R (R Z5722 u38 38) u107 107),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3758,Z7100,(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R Z4781 u76 76),Z1075,Z1075⟩,⟨Z1966,(R Z5449 u100 100),Z1966,Z1966⟩,⟨(R u126 Z2812 126),Z5847,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z3978 u76 76) u84 84),(R Z7250 u28 28),(R u71 Z365 71)⟩,⟨Z1217,(R Z4883 u76 76),Z1217,Z1217⟩,⟨Z2136,(R Z5536 u38 38),Z2136,Z2136⟩,⟨(R u57 Z2948 57),Z6718,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z649 u78 78),Z4340,Z7441,(R Z649 u78 78)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5131 u84 84) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2406,Z5638,Z2406,Z2406⟩,⟨Z3352,Z6821,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,Z6985,(R u65 Z27 65)⟩,⟨(R u90 Z907 90),Z4631,Z7709,(R u90 Z907 90)⟩,⟨Z1788,(R Z5260 u38 38),Z1788,Z1788⟩,⟨(R u116 Z2646 116),(R Z5748 u38 38),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3792,Z7145,(R Z270 u38 38)⟩,⟨Z1105,(R Z4816 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5469,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u63 63),Z6029,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4031 u76 76),Z7295,(R u65 Z421 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5061 u84 84) u100 100),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2200,Z5563,Z2200,Z2200⟩,⟨(R u57 Z3033 57),Z6740,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u14 Z675 14),Z4392,Z7489,(R u14 Z675 14)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5153 u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2463,(R (R Z5660 u38 38) u100 100),Z2463,Z2463⟩,⟨Z3412,Z6856,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7047,(R u1 Z44 1)⟩,⟨Z943,Z4698,(R Z7756 u28 28),Z943⟩,⟨Z1883,Z5300,Z1883,Z1883⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z5771,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3832,Z7176,(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z4834 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2038,Z5491,Z2038,Z2038⟩,⟨Z2881,Z6271,Z2881,Z2881⟩⟩,⟨⟨Z499,(R (R Z4154 u84 84) u107 107),Z7337,Z499⟩,⟨Z1341,(R Z5095 u84 84),Z1341,Z1341⟩,⟨Z2310,(R Z5590 u100 100),Z2310,Z2310⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6761,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4455,(R Z7530 u28 28),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1649,(R Z5174 u84 84),Z1649,Z1649⟩,⟨Z2507,(R (R Z5678 u100 100) u107 107),Z2507,Z2507⟩,⟨Z3449,Z6887,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R Z7072 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,(R (R Z4761 u76 76) u84 84),Z1025,Z1025⟩,⟨Z1920,(R Z5432 u38 38),Z1920,Z1920⟩,⟨(R Z2767 u125 125),(R Z5809 u107 107),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z3868,(R Z7205 u28 28),(R u71 Z333 71)⟩,⟨Z1184,(R (R Z4854 u38 38) u76 76),Z1184,Z1184⟩,⟨(R Z2079 u100 100),Z5514,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2920,(R Z6495 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z551,(R Z4212 u38 38),Z7404,Z551⟩,⟨Z1391,(R Z5112 u84 84),Z1391,Z1391⟩,⟨Z2348,Z5611,Z2348,Z2348⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6794,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z794,(R Z4500 u100 100),(R Z7592 u28 28),Z794⟩,⟨(R u65 Z1700 65),Z5220,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),(R Z5699 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3505,Z6909,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,Z6943,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4584,Z7667,(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),Z5245,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2629,(R Z5728 u38 38),Z2629,Z2629⟩⟩,⟨⟨Z194,Z3763,Z7107,Z194⟩,⟨Z1079,(R (R Z4802 u38 38) u76 76),Z1079,Z1079⟩,⟨Z1972,(R Z5454 u38 38),Z1972,Z1972⟩,⟨(R u126 Z2818 126),Z5858,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z3996 u76 76),(R Z7256 u28 28),(R u71 Z369 71)⟩,⟨Z1228,(R Z4889 u76 76),Z1228,Z1228⟩,⟨(R Z2162 u44 44),Z5544,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z2961 121),Z6723,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4350,(R Z7448 u28 28),(R u14 Z654 14)⟩,⟨(R u62 Z1515 62),(R (R Z5135 u84 84) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2425 u63 63),Z5644,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3359,(R Z6829 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R Z6996 u28 28),(R u65 Z31 65)⟩,⟨Z917,Z4654,Z7720,Z917⟩,⟨(R Z1814 u100 100),(R Z5265 u38 38),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2655,(R Z5755 u107 107),Z2655,Z2655⟩⟩,⟨⟨(R Z294 u78 78),Z3806,Z7151,(R Z294 u78 78)⟩,⟨Z1114,(R Z4820 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z5476 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2854,Z6103,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z428 65),(R Z4040 u76 76),Z7300,(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5066 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,Z5568,Z2209,Z2209⟩,⟨(R u121 Z3048 121),Z6745,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z705,Z4404,Z7501,Z705⟩,⟨(R u127 (R u95 Z1598 95) 127),(R (R Z5159 u84 84) u107 107),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5665 u100 100),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3424,Z6862,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,Z7055,(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z4716,Z7797,(R Z966 u84 84)⟩,⟨(R Z1894 u38 38),Z5308,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2726,Z5783,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z320 71),Z3839,Z7183,(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R Z4839 u76 76) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u38 38),Z5497,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6311 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z512,(R Z4171 u84 84),(R Z7356 u28 28),Z512⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5099 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2323,(R Z5594 u100 100),Z2323,Z2323⟩,⟨(R u62 Z3183 62),(R Z6769 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4472 u38 38) u100 100),Z7554,(R u95 (R u71 Z751 71) 95)⟩,⟨(R u1 Z1666 1),(R Z5185 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z5683 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,(R Z6891 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,Z7077,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R (R Z4765 u76 76) u84 84),Z1044,Z1044⟩,⟨Z1952,Z5436,Z1952,Z1952⟩,⟨Z2772,Z5818,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z337 7),Z3876,(R Z7217 u28 28),(R u7 Z337 7)⟩,⟨Z1193,(R Z4861 u76 76),Z1193,Z1193⟩,⟨(R u57 Z2086 57),Z5519,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2934 57),(R Z6547 u28 28),(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4235,(R Z7413 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨(R u90 Z1433 90),(R Z5117 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2360 62),(R Z5621 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3321,Z6799,Z3321,Z3321⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4508 u100 100),Z7607,(R (R Z807 u76 76) u78 78)⟩,⟨Z1706,(R Z5226 u107 107),Z1706,Z1706⟩,⟨(R Z2581 u52 52),(R Z5705 u100 100),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3510,Z6918,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z6959,(R u1 Z18 1)⟩,⟨Z864,(R Z4596 u107 107),Z7677,Z864⟩,⟨Z1767,(R Z5250 u100 100),Z1767,Z1767⟩,⟨(R Z2635 u52 52),(R Z5733 u38 38),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3778,Z7120,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1084,(R Z4806 u76 76),Z1084,Z1084⟩,⟨Z1976,(R Z5459 u38 38),Z1976,Z1976⟩,⟨Z2829,Z5957,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4014 u76 76) u107 107),Z7272,(R u1 Z389 1)⟩,⟨Z1232,(R Z4894 u76 76),Z1232,Z1232⟩,⟨Z2167,(R Z5551 u107 107),Z2167,Z2167⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6728,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u14 Z658 14),Z4360,Z7463,(R u14 Z658 14)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z5141 u38 38) u84 84),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u127 Z2430 127),Z5650,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3378,Z6834,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7022,Z35⟩,⟨Z926,Z4675,(R Z7743 u28 28),Z926⟩,⟨Z1819,Z5275,Z1819,Z1819⟩,⟨(R u116 Z2693 116),(R Z5759 u107 107),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z298 u78 78),Z3824,Z7157,(R Z298 u78 78)⟩,⟨(R Z1123 u94 94),(R Z4824 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),Z5481,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2860 127),Z6175,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z440,(R Z4132 u84 84),Z7309,Z440⟩,⟨(R u90 Z1317 90),(R Z5071 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2280 108),Z5577,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3071,Z6750,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),(R Z4422 u100 100),(R Z7512 u28 28),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5163 u84 84) u107 107),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u108 Z2485 108),(R Z5669 u100 100),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3430,Z6868,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,Z7061,(R u65 Z68 65)⟩,⟨Z971,(R (R Z4753 u76 76) u84 84),Z7809,Z971⟩,⟨Z1899,Z5421,Z1899,Z1899⟩,⟨Z2744,(R Z5794 u107 107),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z325 71),Z3858,(R Z7192 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R Z4843 u76 76) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2059,Z5503,Z2059,Z2059⟩,⟨(R (R Z2904 u52 52) u64 64),Z6327,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z519,(R Z4178 u84 84),Z7371,Z519⟩,⟨(R u95 Z1372 95),(R (R Z5104 u38 38) u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2334,(R (R Z5599 u38 38) u107 107),Z2334,Z2334⟩,⟨(R u62 Z3193 62),Z6781,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z768,(R Z4482 u100 100),(R Z7568 u28 28),Z768⟩,⟨(R u1 Z1674 1),Z5208,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2530,(R Z5688 u100 100),Z2530,Z2530⟩,⟨Z3472,Z6896,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z159,Z3735,Z7084,Z159⟩,⟨Z1054,(R Z4771 u76 76),Z1054,Z1054⟩,⟨Z1956,Z5440,Z1956,Z1956⟩,⟨(R u62 Z2783 62),Z5830,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z341 7),Z3881,Z7222,(R u7 Z341 7)⟩,⟨Z1198,(R Z4865 u76 76),Z1198,Z1198⟩,⟨(R u57 Z2097 57),(R Z5524 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2940 57),Z6611,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u14 Z605 14),Z4248,Z7418,(R u14 Z605 14)⟩,⟨(R Z1469 u31 31),(R Z5121 u84 84),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u126 Z2380 126),Z5626,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3326,(R Z6808 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z811,(R Z4524 u38 38),Z7622,Z811⟩,⟨(R Z1734 u38 38),Z5231,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2586 u52 52),(R Z5711 u38 38),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3519,(R Z6922 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z6933,(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R Z4542 u38 38),(R Z7644 u28 28),(R u1 Z827 1)⟩,⟨Z1746,Z5237,Z1746,Z1746⟩,⟨(R u116 Z2599 116),(R (R Z5719 u38 38) u107 107),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z164,Z3754,Z7096,Z164⟩,⟨Z1072,(R Z4778 u76 76),Z1072,Z1072⟩,⟨Z1962,(R Z5446 u100 100),Z1962,Z1962⟩,⟨(R u126 Z2806 126),Z5841,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3939 u107 107),Z7241,(R u71 Z362 71)⟩,⟨Z1207,(R Z4877 u76 76),Z1207,Z1207⟩,⟨(R u121 Z2126 121),(R Z5529 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),Z6715,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z644,Z4332,Z7436,Z644⟩,⟨(R u95 Z1485 95),(R (R Z5128 u84 84) u100 100),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R Z2396 u78 78),Z5634,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3339,Z6815,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3596,Z6976,(R u65 Z23 65)⟩,⟨(R u90 Z895 90),(R Z4616 u107 107),Z7705,(R u90 Z895 90)⟩,⟨Z1777,(R Z5255 u100 100),Z1777,Z1777⟩,⟨(R u116 Z2643 116),(R Z5741 u38 38),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z247,Z3786,(R Z7130 u28 28),Z247⟩,⟨Z1101,(R Z4813 u76 76),Z1101,Z1101⟩,⟨(R u7 Z1987 7),Z5466,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2847 u63 63),Z6003,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4024 u76 76),Z7282,(R u1 Z402 1)⟩,⟨(R u57 Z1253 57),(R Z5058 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2177 108),(R Z5557 u107 107),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3021 57),Z6735,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4380 u38 38),Z7474,(R u14 Z664 14)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5149 u84 84),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 Z2443 127),(R (R Z5657 u38 38) u100 100),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3386,(R Z6843 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R Z7043 u28 28),(R u1 Z41 1)⟩,⟨Z940,Z4688,(R Z7751 u28 28),Z940⟩,⟨(R (R Z1842 u44 44) u52 52),Z5295,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z5768,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3829,Z7166,(R u7 Z312 7)⟩,⟨Z1129,(R Z4831 u76 76),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z5488,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2869 127),Z6245,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4144 u84 84) u100 100),Z7326,(R (R Z488 u76 76) u78 78)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5092 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R (R Z5587 u38 38) u100 100),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6757,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4448,(R Z7524 u28 28),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1637 95),(R Z5170 u84 84),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2495,(R (R Z5675 u100 100) u107 107),Z2495,Z2495⟩,⟨Z3443,Z6884,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,Z7069,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4758 u76 76) u84 84),Z7826,(R (R Z994 u28 28) u52 52)⟩,⟨Z1911,Z5428,Z1911,Z1911⟩,⟨Z2761,(R Z5805 u107 107),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),Z3863,Z7202,(R u71 Z330 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z4849 u38 38) u76 76),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2076,Z5511,Z2076,Z2076⟩,⟨Z2914,(R Z6411 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R Z545 u107 107),Z4200,Z7387,(R Z545 u107 107)⟩,⟨(R u95 Z1384 95),(R Z5109 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2345 u125 125),(R Z5608 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u127 (R u95 Z3255 95) 127),Z6788,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨Z777,(R Z4490 u100 100),(R Z7589 u28 28),Z777⟩,⟨(R u65 Z1694 65),Z5215,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),(R Z5695 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3500,Z6905,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,Z6939,(R u1 Z11 1)⟩,⟨(R u65 Z847 65),Z4564,(R Z7651 u28 28),(R u65 Z847 65)⟩,⟨Z1758,Z5241,Z1758,Z1758⟩,⟨Z2613,(R (R Z5723 u38 38) u107 107),Z2613,Z2613⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3759,Z7101,(R (R Z190 u84 84) u100 100)⟩,⟨Z1076,(R Z4782 u76 76),Z1076,Z1076⟩,⟨Z1968,(R Z5450 u100 100),Z1968,Z1968⟩,⟨(R u126 Z2813 126),Z5850,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z3984 u76 76),(R Z7251 u28 28),(R u71 Z366 71)⟩,⟨Z1222,(R Z4884 u76 76),Z1222,Z1222⟩,⟨(R Z2157 u44 44),(R Z5539 u38 38),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2955 121),Z6719,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4342,(R Z7445 u28 28),(R Z650 u78 78)⟩,⟨(R u62 Z1504 62),(R (R Z5132 u84 84) u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2408,Z5639,Z2408,Z2408⟩,⟨Z3353,Z6822,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,Z6986,(R u65 Z28 65)⟩,⟨(R u90 Z908 90),Z4636,Z7712,(R u90 Z908 90)⟩,⟨Z1790,(R Z5262 u38 38),Z1790,Z1790⟩,⟨(R u116 Z2647 116),(R Z5750 u38 38),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z285,Z3801,Z7146,Z285⟩,⟨Z1108,(R (R Z4817 u76 76) u107 107),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5470,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u63 63),Z6031,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4034 u76 76),Z7296,(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5062 u38 38) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2204,Z5564,Z2204,Z2204⟩,⟨(R u57 Z3034 57),Z6741,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u14 Z676 14),Z4396,Z7490,(R u14 Z676 14)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5154 u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5661 u38 38) u100 100),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3413,Z6857,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,Z7048,(R u1 Z45 1)⟩,⟨Z958,Z4704,(R Z7758 u28 28),Z958⟩,⟨Z1885,Z5304,Z1885,Z1885⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z5772,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3833,(R Z7178 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z4835 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,Z5492,Z2047,Z2047⟩,⟨Z2888,Z6281,Z2888,Z2888⟩⟩,⟨⟨Z500,(R Z4160 u84 84),(R Z7343 u28 28),Z500⟩,⟨Z1355,(R Z5096 u84 84),Z1355,Z1355⟩,⟨Z2316,(R Z5591 u100 100),Z2316,Z2316⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6764,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4456,Z7539,(R u71 Z746 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5175 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z5680 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,Z6888,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,Z7074,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1028,(R (R Z4762 u76 76) u84 84),Z1028,Z1028⟩,⟨Z1921,Z5433,Z1921,Z1921⟩,⟨(R Z2769 u125 125),(R Z5811 u107 107),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z334,Z3873,Z7207,Z334⟩,⟨Z1187,(R (R Z4855 u38 38) u76 76),Z1187,Z1187⟩,⟨(R Z2081 u100 100),Z5515,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u116 Z2923 116),Z6503,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z557,Z4216,Z7405,Z557⟩,⟨(R u90 Z1421 90),(R Z5113 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2351 62),Z5613,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3317,Z6795,Z3317,Z3317⟩⟩,⟨⟨Z804,(R Z4502 u100 100),(R Z7594 u28 28),Z804⟩,⟨(R u65 Z1701 65),Z5222,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),(R Z5700 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3506,Z6910,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z6947,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4590 u107 107),Z7668,(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),(R (R Z5247 u38 38) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2632,(R Z5729 u38 38),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3773,Z7110,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1080,(R Z4803 u76 76),Z1080,Z1080⟩,⟨Z1973,(R (R Z5455 u38 38) u107 107),Z1973,Z1973⟩,⟨Z2821,Z5860,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4002 u76 76) u100 100),Z7265,(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),(R Z4890 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2163 108),Z5547,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u121 Z2962 121),Z6724,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z655 14),Z4354,(R Z7450 u28 28),(R u14 Z655 14)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R (R Z5136 u84 84) u100 100),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R Z2426 u63 63),Z5645,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3372,Z6831,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7009,(R u65 Z32 65)⟩,⟨Z919,Z4655,Z7722,Z919⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5266 u38 38),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2658,(R Z5756 u107 107),Z2658,Z2658⟩⟩,⟨⟨(R Z295 u78 78),Z3809,Z7152,(R Z295 u78 78)⟩,⟨Z1115,(R Z4821 u76 76),Z1115,Z1115⟩,⟨(R u71 Z2010 71),(R Z5477 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2855,Z6149,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z430 65),(R Z4042 u76 76),Z7301,(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5067 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u44 44),Z5569,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6747,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4408,(R Z7502 u28 28),(R u7 Z707 7)⟩,⟨(R u95 Z1600 95),(R (R Z5160 u84 84) u107 107),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u108 Z2481 108),(R Z5666 u100 100),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3425,Z6863,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,Z7056,(R u65 Z65 65)⟩,⟨(R Z967 u84 84),Z4722,Z7798,(R Z967 u84 84)⟩,⟨(R Z1895 u38 38),Z5310,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2735,Z5784,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z3840,Z7188,(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2054 u38 38),Z5499,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2901 u52 52),Z6321,(R Z2901 u52 52),(R Z2901 u52 52)⟩⟩,⟨⟨Z514,(R Z4172 u84 84),(R Z7357 u28 28),Z514⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5100 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2325,(R Z5595 u100 100),Z2325,Z2325⟩,⟨(R u62 Z3189 62),Z6772,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z758,(R Z4474 u100 100),Z7556,Z758⟩,⟨(R u1 Z1668 1),(R Z5187 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2521 57),(R Z5684 u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3458,Z6893,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z7079,Z141⟩,⟨Z1046,(R (R Z4766 u76 76) u84 84),Z1046,Z1046⟩,⟨Z1953,Z5437,Z1953,Z1953⟩,⟨(R u62 Z2774 62),Z5819,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z338 7),Z3877,Z7219,(R u7 Z338 7)⟩,⟨Z1194,(R Z4862 u76 76),Z1194,Z1194⟩,⟨(R u57 Z2089 57),(R (R Z5521 u38 38) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2936 57),(R Z6549 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4240,Z7415,(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5118 u84 84) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5622 u107 107),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3322,Z6800,Z3322,Z3322⟩⟩,⟨⟨(R Z808 u78 78),(R Z4516 u38 38),Z7609,(R Z808 u78 78)⟩,⟨Z1712,Z5227,Z1712,Z1712⟩,⟨(R Z2582 u52 52),(R (R Z5708 u38 38) u107 107),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3512,Z6919,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z6961 u28 28),(R u65 Z19 65)⟩,⟨Z877,(R Z4602 u107 107),(R Z7689 u28 28),Z877⟩,⟨Z1768,(R Z5251 u100 100),Z1768,Z1768⟩,⟨(R Z2637 u52 52),(R Z5734 u38 38),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3780,Z7121,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1086,(R Z4807 u76 76),Z1086,Z1086⟩,⟨Z1977,(R Z5460 u38 38),Z1977,Z1977⟩,⟨Z2831,Z5959,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4016 u76 76) u107 107),Z7273,(R u1 Z395 1)⟩,⟨(R Z1233 u84 84),(R Z4895 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2169,(R Z5552 u107 107),Z2169,Z2169⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6731,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u14 Z659 14),Z4362,Z7465,(R u14 Z659 14)⟩,⟨(R u95 Z1584 95),(R (R Z5142 u38 38) u84 84),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2431,(R (R Z5653 u38 38) u100 100),Z2431,Z2431⟩,⟨Z3380,Z6836,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7024,(R u1 Z36 1)⟩,⟨Z928,Z4680,(R Z7745 u28 28),Z928⟩,⟨Z1822,(R Z5278 u107 107),Z1822,Z1822⟩,⟨(R u116 Z2694 116),Z5761,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3825,Z7158,(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R (R Z4826 u76 76) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),Z5482,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2862 127),(R Z6193 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4136 u84 84),(R Z7310 u28 28),(R u14 Z453 14)⟩,⟨(R u90 Z1322 90),(R Z5088 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z5578,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6751,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4442,Z7514,(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5165 u84 84),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u108 Z2487 108),(R Z5670 u100 100),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3433,Z6869,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,Z7062,(R u65 Z69 65)⟩,⟨Z973,(R (R Z4754 u76 76) u84 84),Z7811,Z973⟩,⟨Z1900,Z5424,Z1900,Z1900⟩,⟨Z2748,(R Z5796 u107 107),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z326 71),Z3859,Z7194,(R u71 Z326 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z4844 u76 76) u100 100),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2064,Z5504,Z2064,Z2064⟩,⟨(R u116 Z2905 116),Z6329,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4179 u84 84),Z7377,(R Z540 u76 76)⟩,⟨(R u95 Z1373 95),(R Z5105 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2336,(R Z5600 u38 38),Z2336,Z2336⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6783 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u14 Z769 14),(R Z4483 u100 100),Z7572,(R u14 Z769 14)⟩,⟨(R u1 Z1675 1),Z5209,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),(R Z5689 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3489,Z6898,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z160,Z3737,Z7088,Z160⟩,⟨Z1056,(R (R Z4772 u76 76) u100 100),Z1056,Z1056⟩,⟨Z1957,Z5441,Z1957,Z1957⟩,⟨(R u62 Z2787 62),Z5833,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3895 u76 76),Z7227,(R u7 Z342 7)⟩,⟨Z1200,(R (R Z4870 u76 76) u107 107),Z1200,Z1200⟩,⟨(R u57 Z2099 57),(R Z5525 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2941 57),Z6617,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4316,Z7420,(R u14 Z609 14)⟩,⟨(R Z1470 u31 31),(R Z5123 u84 84),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u126 Z2382 126),Z5629,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3328,Z6810,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z814 1),(R Z4528 u38 38),Z7624,(R u1 Z814 1)⟩,⟨(R Z1735 u38 38),Z5232,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2587 116),(R Z5713 u38 38),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3521,Z6924,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,Z6934,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4545 u38 38),(R Z7645 u28 28),(R u65 Z840 65)⟩,⟨Z1755,(R Z5238 u107 107),Z1755,Z1755⟩,⟨(R u116 Z2602 116),(R (R Z5720 u38 38) u107 107),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z166,Z3756,(R Z7097 u28 28),Z166⟩,⟨Z1073,(R Z4779 u76 76),Z1073,Z1073⟩,⟨Z1963,(R Z5447 u100 100),Z1963,Z1963⟩,⟨(R u126 Z2807 126),Z5843,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z363 71),Z3942,Z7242,(R u71 Z363 71)⟩,⟨Z1210,(R Z4879 u76 76),Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R Z5530 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),Z6716,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4334 u107 107),Z7437,(R Z646 u78 78)⟩,⟨(R u95 Z1487 95),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2401,Z5635,Z2401,Z2401⟩,⟨Z3341,Z6818,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R Z6982 u28 28),(R u65 Z25 65)⟩,⟨Z897,Z4624,Z7706,Z897⟩,⟨Z1779,(R Z5256 u100 100),Z1779,Z1779⟩,⟨(R u116 Z2644 116),(R Z5745 u38 38),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u14 Z261 14),Z3787,(R Z7131 u28 28),(R u14 Z261 14)⟩,⟨Z1102,(R (R Z4814 u76 76) u100 100),Z1102,Z1102⟩,⟨(R u7 Z1990 7),Z5467,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,Z6005,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z415 65),(R Z4026 u76 76),Z7293,(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z5059 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2180,Z5559,Z2180,Z2180⟩,⟨(R u57 Z3022 57),Z6737,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z665 14),Z4384,Z7476,(R u14 Z665 14)⟩,⟨(R u95 Z1590 95),(R Z5150 u84 84),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R Z2449 u107 107),(R (R Z5658 u38 38) u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3388,(R Z6845 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z7045,(R u1 Z42 1)⟩,⟨Z941,Z4695,(R Z7753 u28 28),Z941⟩,⟨(R (R Z1844 u44 44) u52 52),Z5296,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z5769,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3830,Z7173,(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z4832 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5489,Z2030,Z2030⟩,⟨Z2874,(R Z6255 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z493,(R (R Z4146 u38 38) u84 84),Z7332,Z493⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5093 u84 84) u107 107),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5588 u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6758,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 Z740 71),Z4451,(R Z7525 u28 28),(R u71 Z740 71)⟩,⟨(R u95 Z1638 95),(R Z5172 u84 84),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u108 Z2498 108),(R (R Z5676 u100 100) u107 107),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3445,Z6885,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,Z7070,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z4759 u76 76) u84 84) u107 107),Z7834,(R (R Z996 u28 28) u52 52)⟩,⟨Z1914,Z5429,Z1914,Z1914⟩,⟨Z2764,(R Z5807 u107 107),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),Z3864,Z7203,(R u71 Z331 71)⟩,⟨Z1182,(R (R Z4852 u38 38) u76 76),Z1182,Z1182⟩,⟨(R Z2077 u100 100),(R Z5512 u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u116 Z2916 116),(R Z6455 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z547,(R Z4206 u100 100),Z7399,Z547⟩,⟨(R u95 Z1385 95),(R Z5110 u84 84),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R Z2346 u125 125),Z5609,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u127 (R u95 Z3256 95) 127),Z6790,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z778,(R Z4494 u100 100),(R Z7590 u28 28),Z778⟩,⟨(R u65 Z1695 65),Z5218,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z5696 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,Z6906,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z6940,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4571,Z7660,(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),Z5243,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2625,(R Z5726 u38 38),Z2625,Z2625⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3760,Z7102,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1077,(R Z4800 u76 76),Z1077,Z1077⟩,⟨Z1969,(R Z5451 u100 100),Z1969,Z1969⟩,⟨(R u126 Z2815 126),Z5855,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z3993 u76 76),(R Z7252 u28 28),(R u71 Z367 71)⟩,⟨Z1223,(R Z4885 u76 76),Z1223,Z1223⟩,⟨(R Z2159 u44 44),(R Z5540 u38 38),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z2956 121),Z6720,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z651,Z4344,(R Z7446 u28 28),Z651⟩,⟨(R u62 Z1509 62),(R (R Z5133 u84 84) u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2414,Z5641,Z2414,Z2414⟩,⟨Z3355,Z6823,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R Z6994 u28 28),(R u65 Z29 65)⟩,⟨(R u90 Z910 90),Z4644,Z7713,(R u90 Z910 90)⟩,⟨Z1791,(R Z5263 u38 38),Z1791,Z1791⟩,⟨(R u116 Z2648 116),(R Z5753 u107 107),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z289,Z3803,Z7147,Z289⟩,⟨Z1109,(R Z4818 u76 76),Z1109,Z1109⟩,⟨(R u7 Z1996 7),Z5471,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,Z6073,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z424 65),(R Z4036 u76 76),(R Z7297 u28 28),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5063 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2206,Z5566,Z2206,Z2206⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6742,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u14 Z677 14),Z4400,(R Z7491 u28 28),(R u14 Z677 14)⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5155 u84 84),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5663 u100 100) u107 107),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3415,Z6858,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,Z7050,(R u65 Z62 65)⟩,⟨Z961,Z4710,(R Z7760 u28 28),Z961⟩,⟨Z1888,Z5305,Z1888,Z1888⟩,⟨Z2719,Z5777,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),Z3835,Z7180,(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z4836 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2049,Z5495,Z2049,Z2049⟩,⟨Z2894,Z6305,Z2894,Z2894⟩⟩,⟨⟨Z503,(R Z4162 u84 84),Z7347,Z503⟩,⟨Z1361,(R Z5097 u84 84),Z1361,Z1361⟩,⟨Z2318,(R Z5592 u100 100),Z2318,Z2318⟩,⟨(R u62 Z3181 62),Z6765,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4462,Z7547,(R u95 (R u71 Z748 71) 95)⟩,⟨Z1659,(R Z5176 u84 84),Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z5681 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,Z7075,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R Z4763 u76 76) u84 84),Z1032,Z1032⟩,⟨Z1923,(R Z5434 u107 107),Z1923,Z1923⟩,⟨(R Z2770 u125 125),(R Z5814 u107 107),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z3874,Z7209,(R u7 Z335 7)⟩,⟨Z1189,(R (R Z4856 u38 38) u76 76),Z1189,Z1189⟩,⟨(R Z2082 u100 100),Z5517,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2928 u128 128),(R Z6543 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4220 u107 107),Z7406,(R (R Z569 u28 28) u44 44)⟩,⟨(R u90 Z1424 90),(R (R Z5115 u84 84) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2354 62),Z5615,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3318,(R Z6796 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4504 u100 100),(R Z7596 u28 28),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1703 65),(R Z5223 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,(R Z5702 u100 100),Z2556,Z2556⟩,⟨Z3508,Z6911,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3578,(R Z6949 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4592 u107 107),Z7673,(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),(R Z5248 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2633,(R Z5730 u38 38),Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3775,Z7112,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1081,(R (R Z4804 u76 76) u107 107),Z1081,Z1081⟩,⟨Z1974,(R Z5457 u38 38),Z1974,Z1974⟩,⟨Z2825,Z5864,Z2825,Z2825⟩⟩,⟨⟨Z386,(R (R Z4006 u38 38) u76 76),Z7267,Z386⟩,⟨(R Z1230 u84 84),(R Z4891 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u108 Z2164 108),Z5548,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u14 Z656 14),Z4356,(R Z7452 u28 28),(R u14 Z656 14)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R (R Z5138 u38 38) u84 84),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R Z2427 u63 63),Z5647,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3373,Z6832,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3627,Z7010,(R u65 Z33 65)⟩,⟨Z921,Z4660,(R Z7741 u28 28),Z921⟩,⟨(R (R Z1816 u100 100) u107 107),Z5269,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2659,(R Z5757 u107 107),Z2659,Z2659⟩⟩,⟨⟨Z296,Z3818,Z7153,Z296⟩,⟨Z1118,(R Z4822 u76 76),Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R Z5478 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2856 127),Z6151,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4044 u76 76),Z7302,(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5069 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u44 44),Z5570,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6748,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4412,Z7504,(R u7 Z710 7)⟩,⟨Z1606,(R (R Z5161 u84 84) u107 107),Z1606,Z1606⟩,⟨Z2482,(R Z5667 u100 100),Z2482,Z2482⟩,⟨Z3427,Z6864,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R Z7058 u28 28),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),Z4724,Z7800,(R Z968 u84 84)⟩,⟨Z1897,Z5418,Z1897,Z1897⟩,⟨Z2740,Z5786,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z322 71),Z3841,Z7189,(R u71 Z322 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z4841 u76 76) u100 100),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2055,Z5500,Z2055,Z2055⟩,⟨(R Z2902 u64 64),Z6323,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z515,(R Z4176 u84 84),(R Z7359 u28 28),Z515⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5102 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2330,(R Z5596 u100 100),Z2330,Z2330⟩,⟨(R u62 Z3191 62),Z6773,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z759 14),(R (R Z4478 u100 100) u107 107),Z7558,(R u14 Z759 14)⟩,⟨(R u1 Z1669 1),(R Z5188 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2522 57),(R Z5685 u100 100),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3469,Z6894,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z156,Z3722,Z7082,Z156⟩,⟨Z1049,(R Z4769 u76 76),Z1049,Z1049⟩,⟨Z1954,Z5438,Z1954,Z1954⟩,⟨(R u62 Z2777 62),Z5821,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z339 7),Z3878,Z7220,(R u7 Z339 7)⟩,⟨Z1195,(R Z4863 u76 76),Z1195,Z1195⟩,⟨(R u57 Z2091 57),(R Z5522 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2938 57),(R Z6551 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z599,Z4244,Z7416,Z599⟩,⟨Z1447,(R Z5119 u84 84),Z1447,Z1447⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5623 u107 107),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3323,Z6806,Z3323,Z3323⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4518 u38 38) u107 107),Z7613,(R Z809 u76 76)⟩,⟨Z1726,Z5228,Z1726,Z1726⟩,⟨(R Z2584 u52 52),(R Z5709 u38 38),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3515,Z6920,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z6964,(R u65 Z20 65)⟩,⟨(R Z885 u26 26),(R Z4608 u107 107),(R Z7690 u28 28),(R Z885 u26 26)⟩,⟨Z1770,(R Z5252 u100 100),Z1770,Z1770⟩,⟨(R Z2638 u52 52),(R Z5736 u38 38),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3782,Z7122,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1087,(R Z4809 u76 76),Z1087,Z1087⟩,⟨(R u7 Z1981 7),(R Z5461 u38 38),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2832,Z5975,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z396 1),(R Z4018 u76 76),Z7275,(R u1 Z396 1)⟩,⟨(R Z1234 u84 84),(R Z4898 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2171,(R Z5553 u107 107),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6732,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u14 Z660 14),Z4364,Z7468,(R u14 Z660 14)⟩,⟨(R u95 Z1585 95),(R (R Z5145 u38 38) u84 84),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u127 Z2435 127),(R (R (R Z5654 u38 38) u100 100) u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3382,(R Z6840 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z7026,(R u1 Z37 1)⟩,⟨Z932,Z4682,(R Z7747 u28 28),Z932⟩,⟨Z1825,(R Z5280 u107 107),Z1825,Z1825⟩,⟨(R u116 Z2697 116),Z5764,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3826,Z7160,(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),(R (R Z4827 u38 38) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),Z5484,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2865 127),(R Z6195 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4140 u84 84),Z7314,(R Z464 u26 26)⟩,⟨(R u90 Z1328 90),(R Z5089 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z5579,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6753,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4444,Z7516,(R u7 Z723 7)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5166 u84 84),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2489,(R (R Z5672 u100 100) u107 107),Z2489,Z2489⟩,⟨Z3434,Z6871,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,Z7063,(R u65 Z70 65)⟩,⟨Z976,(R (R Z4755 u76 76) u84 84),Z7818,Z976⟩,⟨Z1902,Z5425,Z1902,Z1902⟩,⟨Z2749,(R Z5797 u107 107),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z327 71),Z3860,Z7195,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R (R Z4845 u76 76) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z5506,Z2070,Z2070⟩,⟨Z2907,Z6405,Z2907,Z2907⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4180 u84 84),Z7378,(R (R Z541 u76 76) u107 107)⟩,⟨Z1375,(R (R Z5106 u84 84) u107 107),Z1375,Z1375⟩,⟨Z2339,(R Z5602 u38 38),Z2339,Z2339⟩,⟨(R u126 Z3207 126),Z6785,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u14 Z770 14),(R Z4484 u100 100),(R Z7578 u28 28),(R u14 Z770 14)⟩,⟨Z1680,(R Z5210 u100 100),Z1680,Z1680⟩,⟨(R u121 Z2538 121),(R Z5690 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3491,Z6900,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z161,Z3738,Z7089,Z161⟩,⟨Z1058,(R (R Z4773 u38 38) u76 76),Z1058,Z1058⟩,⟨Z1959,(R (R Z5443 u38 38) u100 100),Z1959,Z1959⟩,⟨(R u62 Z2790 62),Z5835,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z3903 u84 84),(R Z7228 u28 28),(R u7 Z343 7)⟩,⟨Z1201,(R (R Z4871 u76 76) u107 107),Z1201,Z1201⟩,⟨(R u121 Z2115 121),(R Z5526 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2942 57),Z6619,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z611,Z4320,Z7427,Z611⟩,⟨(R Z1471 u31 31),(R Z5124 u84 84),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u126 Z2386 126),Z5630,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3333,Z6811,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z817 1),(R Z4532 u38 38),(R Z7633 u28 28),(R u1 Z817 1)⟩,⟨(R Z1738 u38 38),Z5233,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u116 Z2589 116),(R Z5714 u38 38),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3522,Z6925,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R Z6936 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4548 u38 38),(R Z7646 u28 28),(R u65 Z843 65)⟩,⟨Z1756,Z5239,Z1756,Z1756⟩,⟨Z2605,(R (R Z5721 u38 38) u107 107),Z2605,Z2605⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3757,Z7099,(R (R Z188 u76 76) u84 84)⟩,⟨Z1074,(R Z4780 u76 76),Z1074,Z1074⟩,⟨Z1965,(R Z5448 u100 100),Z1965,Z1965⟩,⟨(R u126 Z2809 126),Z5845,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z364 71),Z3947,(R Z7249 u28 28),(R u71 Z364 71)⟩,⟨Z1212,(R Z4880 u76 76),Z1212,Z1212⟩,⟨(R Z2131 u107 107),(R Z5535 u38 38),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2947 57),Z6717,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4336 u107 107),Z7438,(R Z647 u78 78)⟩,⟨Z1490,(R (R Z5130 u84 84) u100 100),Z1490,Z1490⟩,⟨Z2402,Z5636,Z2402,Z2402⟩,⟨Z3351,(R Z6819 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,Z6984,(R u65 Z26 65)⟩,⟨(R u90 Z899 90),Z4628,Z7707,(R u90 Z899 90)⟩,⟨Z1787,(R Z5258 u38 38),Z1787,Z1787⟩,⟨(R u116 Z2645 116),(R Z5747 u38 38),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u14 Z264 14),Z3789,(R Z7132 u28 28),(R u14 Z264 14)⟩,⟨Z1103,(R (R Z4815 u38 38) u76 76),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5468,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2849 u63 63),Z6007,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4030 u76 76),Z7294,(R u65 Z418 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5060 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2187 u122 122),Z5562,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3032 57),(R Z6738 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4388 u107 107),Z7478,(R u14 Z667 14)⟩,⟨(R u95 Z1591 95),(R Z5151 u84 84),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2454,(R (R Z5659 u38 38) u100 100),Z2454,Z2454⟩,⟨Z3390,(R Z6847 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z7046,(R u1 Z43 1)⟩,⟨Z942,Z4696,(R Z7754 u28 28),Z942⟩,⟨Z1871,Z5299,Z1871,Z1871⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z5770,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3831,Z7174,(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z4833 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2036,Z5490,Z2036,Z2036⟩,⟨Z2878,Z6269,Z2878,Z2878⟩⟩,⟨⟨Z496,(R (R Z4148 u38 38) u84 84),(R Z7333 u28 28),Z496⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5094 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2295,(R (R Z5589 u100 100) u107 107),Z2295,Z2295⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6759,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4453,(R Z7526 u28 28),(R u71 Z742 71)⟩,⟨(R u95 Z1640 95),(R Z5173 u84 84),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R Z2504 u128 128),(R (R Z5677 u100 100) u107 107),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3446,Z6886,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,Z7071,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z4760 u76 76) u84 84),Z1023,Z1023⟩,⟨Z1919,(R Z5431 u100 100),Z1919,Z1919⟩,⟨(R Z2766 u125 125),(R Z5808 u107 107),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z3866,Z7204,(R u71 Z332 71)⟩,⟨Z1183,(R (R Z4853 u38 38) u76 76),Z1183,Z1183⟩,⟨(R Z2078 u100 100),Z5513,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u116 Z2917 116),(R Z6493 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z548,(R Z4208 u100 100),(R Z7401 u28 28),Z548⟩,⟨(R u95 Z1386 95),(R Z5111 u84 84),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R Z2347 u125 125),Z5610,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z6793,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z783,(R Z4498 u100 100),(R Z7591 u28 28),Z783⟩,⟨(R u65 Z1698 65),Z5219,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R Z5698 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,(R Z6907 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,Z6941,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4576,Z7661,(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),Z5244,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2626,(R Z5727 u38 38),Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3762,Z7104,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1078,(R (R Z4801 u76 76) u100 100),Z1078,Z1078⟩,⟨Z1971,(R Z5452 u100 100),Z1971,Z1971⟩,⟨(R u126 Z2816 126),Z5857,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z3995 u76 76),(R Z7254 u28 28),(R u71 Z368 71)⟩,⟨Z1224,(R Z4886 u76 76),Z1224,Z1224⟩,⟨Z2161,(R Z5542 u107 107),Z2161,Z2161⟩,⟨(R u121 Z2957 121),(R Z6721 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4348,(R Z7447 u28 28),(R u14 Z653 14)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R (R Z5134 u84 84) u100 100),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2423,Z5643,Z2423,Z2423⟩,⟨Z3357,Z6826,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z6995 u28 28),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),Z4652,Z7718,(R Z913 u84 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5264 u38 38),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 Z2649 116),(R Z5754 u107 107),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z292,Z3805,Z7149,Z292⟩,⟨Z1112,(R Z4819 u76 76),Z1112,Z1112⟩,⟨(R u7 Z1997 7),(R Z5475 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2853 127),Z6075,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4038 u76 76),Z7299,(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z5064 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z5567,Z2207,Z2207⟩,⟨(R u121 Z3046 121),Z6743,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u14 Z678 14),Z4403,Z7495,(R u14 Z678 14)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R Z5158 u84 84) u107 107),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2478 u64 64),(R Z5664 u100 100),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3422,Z6860,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,Z7053,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),Z4712,(R Z7762 u28 28),(R Z964 u84 84)⟩,⟨(R Z1893 u38 38),Z5307,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2725,Z5781,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z319 71),Z3837,Z7182,(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4838 u38 38) u76 76) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u38 38),Z5496,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6309 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z506,(R Z4164 u84 84),(R Z7354 u28 28),Z506⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5098 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2320,(R Z5593 u100 100),Z2320,Z2320⟩,⟨(R u62 Z3182 62),Z6767,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4470 u38 38) u100 100),Z7552,(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z5181 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),(R Z5682 u100 100),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3454,Z6890,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,Z7076,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R (R Z4764 u76 76) u84 84),Z1038,Z1038⟩,⟨Z1951,Z5435,Z1951,Z1951⟩,⟨(R Z2771 u125 125),Z5817,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z3875,Z7210,(R u7 Z336 7)⟩,⟨Z1191,(R (R Z4857 u38 38) u76 76),Z1191,Z1191⟩,⟨Z2083,Z5518,Z2083,Z2083⟩,⟨(R u57 Z2933 57),(R Z6545 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4224,Z7411,(R (R Z570 u28 28) u44 44)⟩,⟨Z1427,(R (R Z5116 u38 38) u84 84),Z1427,Z1427⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5618 u107 107),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3319,Z6798,Z3319,Z3319⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4506 u100 100),Z7605,(R (R Z806 u76 76) u78 78)⟩,⟨(R u65 Z1704 65),(R Z5224 u38 38),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z5703 u100 100),Z2560,Z2560⟩,⟨Z3509,Z6912,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,Z6953,(R u1 Z17 1)⟩,⟨Z859,(R Z4594 u107 107),Z7675,Z859⟩,⟨Z1765,(R (R Z5249 u100 100) u107 107),Z1765,Z1765⟩,⟨(R Z2634 u52 52),(R Z5732 u38 38),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3776,(R Z7118 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z4805 u76 76),Z1082,Z1082⟩,⟨Z1975,(R Z5458 u38 38),Z1975,Z1975⟩,⟨Z2826,Z5869,Z2826,Z2826⟩⟩,⟨⟨Z387,(R (R Z4008 u38 38) u76 76),Z7269,Z387⟩,⟨(R Z1231 u84 84),(R Z4892 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2166 108),Z5549,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6726,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u14 Z657 14),Z4358,Z7461,(R u14 Z657 14)⟩,⟨(R u95 Z1580 95),(R (R (R Z5139 u38 38) u84 84) u107 107),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2429,Z5648,Z2429,Z2429⟩,⟨Z3375,Z6833,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7017,(R u65 Z34 65)⟩,⟨Z922,Z4668,(R Z7742 u28 28),Z922⟩,⟨(R Z1817 u107 107),Z5270,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2665,(R Z5758 u107 107),Z2665,Z2665⟩⟩,⟨⟨(R Z297 u78 78),Z3823,Z7155,(R Z297 u78 78)⟩,⟨Z1121,(R Z4823 u76 76),Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R Z5479 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2859 127),Z6173,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z436,(R Z4130 u84 84),Z7308,Z436⟩,⟨(R u90 Z1316 90),(R Z5070 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2213 u44 44),Z5575,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3059 121),Z6749,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4416,Z7506,(R u7 Z714 7)⟩,⟨Z1620,(R (R Z5162 u84 84) u107 107),Z1620,Z1620⟩,⟨Z2484,(R Z5668 u100 100),Z2484,Z2484⟩,⟨Z3428,Z6866,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,Z7060,(R u65 Z67 65)⟩,⟨Z969,(R (R Z4751 u76 76) u84 84),Z7802,Z969⟩,⟨Z1898,(R Z5419 u100 100),Z1898,Z1898⟩,⟨Z2741,(R Z5793 u107 107),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z324 71),Z3854,Z7190,(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R Z4842 u76 76) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z5501,Z2058,Z2058⟩,⟨(R (R Z2903 u52 52) u64 64),Z6325,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z518,(R Z4177 u84 84),Z7370,Z518⟩,⟨Z1369,(R (R Z5103 u84 84) u100 100),Z1369,Z1369⟩,⟨Z2332,(R Z5598 u38 38),Z2332,Z2332⟩,⟨(R u62 Z3192 62),Z6774,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u14 Z761 14),(R Z4481 u100 100),Z7567,(R u14 Z761 14)⟩,⟨(R u1 Z1672 1),(R Z5190 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),(R Z5687 u100 100),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3471,Z6895,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z158,Z3733,Z7083,Z158⟩,⟨Z1053,(R Z4770 u76 76),Z1053,Z1053⟩,⟨Z1955,Z5439,Z1955,Z1955⟩,⟨(R u62 Z2781 62),Z5826,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z340 7),Z3879,Z7221,(R u7 Z340 7)⟩,⟨Z1197,(R Z4864 u76 76),Z1197,Z1197⟩,⟨(R u57 Z2095 57),(R (R Z5523 u100 100) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),(R Z6565 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4245,Z7417,(R u14 Z602 14)⟩,⟨Z1464,(R Z5120 u84 84),Z1464,Z1464⟩,⟨(R u126 Z2377 126),Z5625,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3325,Z6807,Z3325,Z3325⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4520 u38 38) u107 107),Z7618,(R (R Z810 u76 76) u78 78)⟩,⟨Z1732,Z5230,Z1732,Z1732⟩,⟨Z2585,(R Z5710 u38 38),Z2585,Z2585⟩,⟨Z3517,Z6921,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z6965,(R u65 Z21 65)⟩,⟨Z887,(R Z4610 u107 107),(R Z7691 u28 28),Z887⟩,⟨Z1771,(R Z5253 u100 100),Z1771,Z1771⟩,⟨(R u116 Z2640 116),(R Z5739 u38 38),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3783,Z7123,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z4810 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R Z5462 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,(R Z5989 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z398 1),(R Z4020 u76 76),Z7278,(R u1 Z398 1)⟩,⟨Z1235,(R Z4899 u76 76),Z1235,Z1235⟩,⟨(R u108 Z2173 108),(R Z5554 u107 107),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3018,Z6733,Z3018,Z3018⟩⟩,⟨⟨(R u14 Z661 14),(R Z4374 u100 100),Z7469,(R u14 Z661 14)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5146 u38 38) u84 84),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 Z2437 127),(R (R Z5655 u38 38) u100 100),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3384,(R Z6841 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7037,(R u1 Z38 1)⟩,⟨Z935,Z4684,(R Z7748 u28 28),Z935⟩,⟨Z1831,(R Z5283 u107 107),Z1831,Z1831⟩,⟨(R u116 Z2703 116),Z5765,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3827,Z7162,(R u7 Z308 7)⟩,⟨(R Z1127 u94 94),(R Z4828 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2021 71),Z5485,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2866 127),Z6201,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4142 u84 84) u100 100),Z7320,(R u90 Z476 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5090 u84 84) u100 100),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5582,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6754 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4445,Z7517,(R u71 Z733 71)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5168 u84 84),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u108 Z2491 108),(R (R Z5673 u100 100) u107 107),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3437,Z6873,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3694,Z7065,(R u65 Z71 65)⟩,⟨Z982,(R (R (R Z4756 u76 76) u84 84) u100 100),Z7820,Z982⟩,⟨Z1903,Z5426,Z1903,Z1903⟩,⟨Z2757,(R Z5798 u107 107),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),Z3861,Z7196,(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z4846 u76 76) u100 100),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2071,(R Z5509 u100 100),Z2071,Z2071⟩,⟨(R u116 Z2910 116),Z6407,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4184 u84 84),Z7383,(R (R Z543 u76 76) u107 107)⟩,⟨(R u95 Z1378 95),(R Z5107 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2342 u125 125),(R Z5604 u38 38),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6786,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z771 14),(R Z4486 u100 100),Z7582,(R u14 Z771 14)⟩,⟨(R u65 Z1689 65),(R Z5211 u38 38),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z5693 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3495,Z6902,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z162,Z3739,Z7090,Z162⟩,⟨Z1067,(R (R Z4775 u76 76) u107 107),Z1067,Z1067⟩,⟨Z1960,(R Z5444 u100 100),Z1960,Z1960⟩,⟨(R u126 Z2800 126),Z5838,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z344 7),Z3914,Z7232,(R u7 Z344 7)⟩,⟨Z1203,(R (R Z4872 u76 76) u107 107),Z1203,Z1203⟩,⟨(R u121 Z2117 121),(R Z5527 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2943 57),Z6713,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z615,(R Z4322 u100 100),Z7428,Z615⟩,⟨Z1472,(R Z5125 u84 84),Z1472,Z1472⟩,⟨(R u126 Z2388 126),Z5632,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3335,Z6812,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z823 1),(R Z4535 u38 38),Z7636,(R u1 Z823 1)⟩,⟨Z1743,(R Z5235 u100 100),Z1743,Z1743⟩,⟨(R u116 Z2590 116),(R Z5715 u38 38),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3524,Z6926,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39927 ok39927)
