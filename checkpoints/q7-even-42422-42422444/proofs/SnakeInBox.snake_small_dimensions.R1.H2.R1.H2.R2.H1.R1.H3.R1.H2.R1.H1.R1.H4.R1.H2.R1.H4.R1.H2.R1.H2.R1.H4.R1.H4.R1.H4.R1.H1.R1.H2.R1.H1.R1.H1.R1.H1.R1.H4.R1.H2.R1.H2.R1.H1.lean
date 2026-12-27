import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s42390 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244303) (lf 7674638249566820237332) (lf 90117)) (node (lf 14966595743) (lf 119856096297032) (lf 14966595743) (lf 14966595743)) (node (lf 11732417495893935505438) (lf 1080963977670688812) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136904298930389) (lf 1117019159478976584) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 756683911430455428) (lf 3522881) (lf 7674638256163890004000) (lf 756683911430455428)) (node (lf 127005875364007) (lf 131950455947364) (lf 127005875364007) (lf 127005875364007)) (node (lf 116561924366468) (lf 1053944579600760890) (lf 116561924366468) (lf 116561924366468)) (node (lf 53332689952801) (lf 8855491115348650704982) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10805715085) (lf 3359091) (lf 7674737351848366751806) (lf 10805715085)) (node (lf 97318390292621) (lf 9150449837458353291292) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 7527136375461634375738) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355549880488) (lf 7674539163777948139528) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 972865490509791368) (lf 1008900883859898412) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1466419) (lf 837761894499958824) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 8634031095177303195712) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1204359) (lf 3326235) (lf 7674638250666331865110) (lf 1204359)) (node (lf 12953329823) (lf 954875280517398604) (lf 12953329823) (lf 12953329823)) (node (lf 12819325087) (lf 864785693166534700) (lf 12819325087) (lf 12819325087)) (node (lf 121510733373595) (lf 9150593979034708475980) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 7969759141945038684196) (lf 81000834017446539126980612)) (node (lf 3288670217) (lf 7084306414808068325404) (lf 3288670217) (lf 3288670217)) (node (lf 44535120453701) (lf 119858981978184) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976446263456) (lf 9150639026026098540640) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 12013707411) (lf 3441021) (lf 7969930297422576746566) (lf 12013707411)) (node (lf 3154468903) (lf 9150503880653881835548) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 1053944574500208698) (lf 5436465223) (lf 5436465223)) (node (lf 15906726061) (lf 7305649318299359805448) (lf 15906726061) (lf 15906726061))) (node (node (lf 120409073885339) (lf 117659959091286) (lf 120409073885339) (lf 120409073885339)) (node (lf 1343636) (lf 918826688061177896) (lf 1343636) (lf 1343636)) (node (lf 972894631594852500) (lf 1080969471202197568) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130743) (lf 7305604284502109274124) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 7674566195271317061658) (lf 2483134469)) (node (lf 2886000675) (lf 1053958870366240852) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 918828888695078956) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 8855419056655101018196) (lf 15101304989) (lf 15101304989))) (node (node (lf 385031) (lf 3473755) (lf 7969885243834116915238) (lf 385031)) (node (lf 1044931881915941000) (lf 8855211860285916020764) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 58829040083011) (lf 1008922876978135124) (lf 58829040083011) (lf 58829040083011)) (node (lf 1603345245796859940) (lf 936856482484977732) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 14295408787) (lf 1008892087498440732) (lf 14295408787) (lf 14295408787)) (node (lf 35737416605737) (lf 1080949679992897564) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412361) (lf 9150548933142830039098) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772475567) (lf 1044928581165465608) (lf 15772475567) (lf 15772475567))) (node (node (lf 10478020867438799962124) (lf 864793392365174842) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 20938948672) (lf 954855486690852904) (lf 20938948672) (lf 20938948672)) (node (lf 135804250415303) (lf 963886874261880904) (lf 135804250415303) (lf 135804250415303)) (node (lf 25502318652) (lf 7674584201973245181964) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 188423) (lf 3211577) (lf 1044942876024799258) (lf 188423)) (node (lf 11611218085) (lf 119856096378970) (lf 11611218085) (lf 11611218085)) (node (lf 55531042021443) (lf 8855446056262632734764) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195679) (lf 9150666041026793046100) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1433759) (lf 3506533) (lf 7305793455477668479024) (lf 1433759)) (node (lf 8633913991695816810634) (lf 7822257242551085383708) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8043708269824413548682) (lf 123157516943456) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15504007335) (lf 1044916486537379848) (lf 15504007335) (lf 15504007335))) (node (node (lf 12282224791) (lf 1008898684568207400) (lf 12282224791) (lf 12282224791)) (node (lf 106114751766697) (lf 8855211866882985787432) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353681) (lf 963875879145504832) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 1044942874816839688) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 990878240020267148) (lf 105562445217856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11584825526706189451290) (lf 8855446054063609479208) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1777753) (lf 119853479051336) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 7674737324360576057356) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 1044943975133790228) (lf 155659)) (node (lf 12819095703) (lf 9060515912) (lf 12819095703) (lf 12819095703)) (node (lf 1432179320012783646) (lf 7527109346167288709164) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1117015867454570708) (lf 8265096220299510841420) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 352267) (lf 3211591) (lf 7674728328156437577760) (lf 352267)) (node (lf 8486322024707362447494) (lf 1053968765702455398) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 98531217785703672605851654) (lf 918839889314283584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401054597152) (lf 1080983764853358682) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 11879456905) (lf 3506547) (lf 7969885260326791331908) (lf 11879456905)) (node (lf 130304007577765) (lf 981870486714122268) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 864793389747929146) (lf 121510062301325) (lf 121510062301325)) (node (lf 199018786078762) (lf 6125039683181291503624) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 118757994430600) (lf 1116987274648551468) (lf 118757994430600) (lf 118757994430600)) (node (lf 1532083) (lf 837761896379007016) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 8265105220901695832128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 7305577262904345001996) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335435) (lf 3522845) (lf 7674728322658879438870) (lf 1335435)) (node (lf 15100813469) (lf 1080976069815566412) (lf 15100813469) (lf 15100813469)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 120410684874907) (lf 1117004865827799116) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 112710479093893) (lf 3244369) (lf 1044953871812329508) (lf 112710479093893)) (node (lf 97318121824393) (lf 8855193845887406506012) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453641) (lf 128655075131464) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181475939) (lf 1117019159478976612) (lf 7181475939) (lf 7181475939))) (node (node (lf 14161207443) (lf 3383707) (lf 8191291228506517274698) (lf 14161207443)) (node (lf 11879702695) (lf 8855392004271011168284) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 918836585276473402) (lf 6375989319) (lf 6375989319)) (node (lf 1080994218401956012) (lf 1044925282630533128) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 8043618172539944263818) (lf 123157517230176) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015642742935) (lf 1008898681950765096) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 8855491103254022799424) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 1044919785340747788) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 6125057707475405668378) (lf 4630814725)) (node (lf 15235063971) (lf 1117009265149542484) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 8265096202707324796972) (lf 13356277955) (lf 13356277955)) (node (lf 8265136760400524181660) (lf 8634085149367948017748) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 1044953871946547238) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 100066027700252) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 1080980471016194132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1612353544697692230) (lf 5903588682303826657288) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 14295408773) (lf 1116978478555529244) (lf 14295408773) (lf 14295408773)) (node (lf 62126769446953) (lf 8855491083462813499420) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192781) (lf 1008908577824047162) (lf 62128917192781) (lf 62128917192781)) (node (lf 1892527) (lf 7674638242969750470664) (lf 1892527) (lf 1892527))) (node (node (lf 88521223397517) (lf 102263641899066) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 8265105207707556298792) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 1035944469373550664) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023615) (lf 1044926382410612748) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1237127) (lf 3359035) (lf 7969903251635556663322) (lf 1237127)) (node (lf 1368103) (lf 1080983764853276683) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1080958476085919788) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321375) (lf 1008923970986836054) (lf 15101321375) (lf 15101321375))) (node (node (lf 1187857) (lf 3457383) (lf 7674737344151785357360) (lf 1187857)) (node (lf 26941055131685) (lf 8633913981795782049820) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 1117015865104990304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 6124994647185017716744) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026205551422750854) (lf 1035920282332479528) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607917) (lf 100066833006632) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670224) (lf 1035933474257174592) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085497268139327664) (lf 7674755336560062316552) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214846487) (lf 1116998270033264704) (lf 2214846487) (lf 2214846487)) (node (lf 104466155454634) (lf 1116985074618499112) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287348809) (lf 1117012562409111624) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 6272586620770541846548) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3227927) (lf 6272586621870053474326) (lf 548883)) (node (lf 35736342749213) (lf 128651921014856) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575611) (lf 8486340038001930223660) (lf 12953575611) (lf 12953575611)) (node (lf 1558297154224275530) (lf 8855392030659290234956) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 1400971) (lf 3342663) (lf 7674755349754201849888) (lf 1400971)) (node (lf 2751782949) (lf 1080992562489983082) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 105565330899008) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025179297) (lf 8855491117547673960538) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 14027202705) (lf 3449251) (lf 1044946177378304068) (lf 14027202705)) (node (lf 1062946280693907620) (lf 1053928081825792028) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132676) (lf 9150449853951027707962) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 7305631303900850290696) (lf 15906726059) (lf 15906726059))) (node (node (lf 50031738724379) (lf 105565331185728) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388643) (lf 7527136365566029725736) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623812) (lf 9150548936441364922432) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958549) (lf 8191020978444014092300) (lf 958549) (lf 958549)))) (node (node (node (lf 1597603) (lf 3277089) (lf 1044949472826228758) (lf 1597603)) (node (lf 12953329809) (lf 963886877818667092) (lf 12953329809) (lf 12953329809)) (node (lf 4362477601) (lf 981879282807144492) (lf 4362477601) (lf 4362477601)) (node (lf 990912328639266970) (lf 9150666036628746534988) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 7527046280383705464964) (lf 3473749) (lf 7305703377987562766374) (lf 7527046280383705464964)) (node (lf 128104984289445) (lf 7084324429206577840156) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933166948361) (lf 963882482657837132) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007363) (lf 8855491124144743727206) (lf 15504007363) (lf 15504007363))) (node (node (lf 1220629) (lf 100066028216348) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 8855401011470265925660) (lf 12819226795) (lf 12819226795)) (node (lf 1712335) (lf 954865382295502906) (lf 1712335) (lf 1712335)) (node (lf 16175161519) (lf 7305658325498614562824) (lf 16175161519) (lf 16175161519))) (node (node (lf 18143888236565) (lf 126456052113510) (lf 18143888236565) (lf 18143888236565)) (node (lf 855784546461073558) (lf 1116985074618269736) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232641470487) (lf 963882476215304264) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147481) (lf 6493974566855176880140) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 6494019610548032061466) (lf 13221568645)) (node (lf 12013887651) (lf 117657073123414) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001951) (lf 1053958868151599188) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1433745) (lf 3440993) (lf 7305793452179133595690) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 1008906382558887964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 1035945574254035030) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608643239) (lf 7305541231908302716936) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14295408773) (lf 837761898727817256) (lf 14295408773) (lf 14295408773)) (node (lf 91882494649641645491191824) (lf 6862963506918730334248) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901283135817486237712) (lf 1116994970223149114) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 24696987696) (lf 7231979435594699227144) (lf 24696987696) (lf 24696987696))) (node (node (lf 121506572230797) (lf 1080966174479351866) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064422427) (lf 9150548923247225389096) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804653068439) (lf 981902372551442504) (lf 135804653068439) (lf 135804653068439)) (node (lf 3187075) (lf 7969759128750899150860) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 3522875) (lf 6125057710773940551712) (lf 9740061023700435124228)) (node (lf 10847144904496058220550) (lf 123154631262304) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926090784102505085681668) (lf 9150666019036560490540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070927) (lf 9150593984532266614870) (lf 14967070927) (lf 14967070927))) (node (node (lf 5435957261) (lf 3457387) (lf 8191264192615101841456) (lf 5435957261)) (node (lf 24741897609229) (lf 7527136358968959959068) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 136351656640612) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 7674521149379438624776) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805764233) (lf 1080956278874701864) (lf 10805764233) (lf 10805764233)) (node (lf 132503030800529) (lf 981884785599922216) (lf 132503030800529) (lf 132503030800529)) (node (lf 6107603027) (lf 918839883811356736) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 1044949471886704648) (lf 974947) (lf 974947))) (node (node (lf 4228112411) (lf 112159514787912) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 9150666016837537234984) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769429) (lf 1080987063388209224) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 7674539170375017906196) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3195163) (lf 8191075027137100775446) (lf 1138821)) (node (lf 10625756950164884652048) (lf 131950724382792) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953575599) (lf 864785691287486508) (lf 12953575599) (lf 12953575599)) (node (lf 122610379350227) (lf 9150548943038434689100) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 24740957888517) (lf 3162443) (lf 7231871364596804927524) (lf 24740957888517)) (node (lf 2751782921) (lf 1117024658312331376) (lf 2751782921) (lf 2751782921)) (node (lf 1035941177349128326) (lf 1116998272918945856) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123709622460577) (lf 1080987063388242016) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1812111379) (lf 3219847) (lf 1044953873959813188) (lf 1812111379)) (node (lf 1433647) (lf 8265060165114212745244) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 981886979388538938) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 129207851638955) (lf 1044923083607244808) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 85232590831888008332066826) (lf 112162400952396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12013838485) (lf 864783494143279144) (lf 12013838485) (lf 12013838485)) (node (lf 117112149942421) (lf 8486511185782886891584) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 1044917586317459468) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 7010483408616565243930) (lf 1409359877)) (node (lf 8265006124671624773776) (lf 116557293060180) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953567408) (lf 1053936877918814252) (lf 12953567408) (lf 12953567408)) (node (lf 14832853197) (lf 8634040113371674230868) (lf 14832853197) (lf 14832853197))) (node (node (lf 385041) (lf 3490135) (lf 7305793449980110340134) (lf 385041)) (node (lf 1044931881915957412) (lf 7895981168451274506268) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1663051) (lf 1080976072969683020) (lf 1663051) (lf 1663051)) (node (lf 1053968771877191842) (lf 666609718516678668) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 10182981046450943836164) (lf 85771235688476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 1008892085149630492) (lf 1564847) (lf 1564847)) (node (lf 14966972615) (lf 9150539925943575281722) (lf 14966972615) (lf 14966972615)) (node (lf 1974479) (lf 8191102041038283653128) (lf 1974479) (lf 1974479))) (node (node (lf 33537051025429) (lf 131953610252400) (lf 33537051025429) (lf 33537051025429)) (node (lf 1107989974220062870) (lf 8855355982071061905448) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748167) (lf 1035940071326974024) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712122600) (lf 7674566187574735667212) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 11074183301) (lf 3244337) (lf 7969786158045244817434) (lf 11074183301)) (node (lf 55528357437477) (lf 1117010364392734806) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 9150548925446248644652) (lf 15235375299) (lf 15235375299)) (node (lf 12913148743045081579550) (lf 8855473099850629562452) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1695883) (lf 3375461) (lf 7674737340853250474026) (lf 1695883)) (node (lf 129205167038635) (lf 1116992773615976476) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416439491) (lf 119858982060122) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805324288199) (lf 5682263782215928414216) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1252047976952643590) (lf 954855489039663144) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 132503030849709) (lf 7822194198753371848744) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353743) (lf 9150639005135377612858) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177905) (lf 7453367386077380771848) (lf 16175177905) (lf 16175177905))) (node (node (lf 121506572181645) (lf 918839886428602432) (lf 121506572181645) (lf 121506572181645)) (node (lf 32439015923739) (lf 8634058103580927934504) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571222) (lf 1053959967663112264) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 7969786150348663422988) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205152083120300038) (lf 3309887) (lf 7674593220167616217120) (lf 9740205152083120300038)) (node (lf 100617059377319) (lf 1117015862219309152) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561924366530) (lf 954865387798429754) (lf 116561924366530) (lf 116561924366530)) (node (lf 8265145767599913156766) (lf 1117010363385938006) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 3288604689) (lf 3441009) (lf 1044953872617635888) (lf 3288604689)) (node (lf 11068316686594672508940) (lf 864776897073512476) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1495237412451287052) (lf 1080992565644099690) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1117024664621465768) (lf 6125012661583527231496) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 14563942549) (lf 94567060275244) (lf 14563942549) (lf 14563942549)) (node (lf 8855234388183685070992) (lf 1053942379637981224) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698586323) (lf 8043735284817523802176) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 5682263784414951669772) (lf 811059) (lf 811059))) (node (node (lf 6375858207) (lf 116557561364552) (lf 6375858207) (lf 6375858207)) (node (lf 4362575917) (lf 963870387358842924) (lf 4362575917) (lf 4362575917)) (node (lf 14564384981) (lf 131948912345160) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 7010483405318030360596) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3260687) (lf 7674728321559367811092) (lf 155653)) (node (lf 10671579287) (lf 123154362794056) (lf 10671579287) (lf 10671579287)) (node (lf 1432179870104240174) (lf 1116992774689718316) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 15101272277) (lf 1080992560946430024) (lf 15101272277) (lf 15101272277))) (node (node (lf 1138699) (lf 3547567) (lf 8191147090228696973344) (lf 1138699)) (node (lf 6715398561535624495238) (lf 131950724382820) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 1080966177365033018) (lf 1630279) (lf 1630279)) (node (lf 53332287299617) (lf 9150639020528540401750) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11879456909) (lf 3391859) (lf 7969903271426765963326) (lf 11879456909)) (node (lf 95119232770189) (lf 918820090991411228) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 7822284280641524072506) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 7969687068957837836296) (lf 1925227) (lf 1925227))) (node (node (lf 118757994446996) (lf 94567060504620) (lf 118757994446996) (lf 118757994446996)) (node (lf 3959840803) (lf 7527109343968265453608) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 8855392024062220468288) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335431) (lf 3391773) (lf 7969786155846221561878) (lf 1335431)) (node (lf 15100813471) (lf 981896878281670732) (lf 15100813471) (lf 15100813471)) (node (lf 12819292335) (lf 8486367059599694495788) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 1035940071327170636) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 95118293082253) (lf 3490125) (lf 1044928583044513828) (lf 95118293082253)) (node (lf 97318121824421) (lf 7895963154052764991516) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964805) (lf 123157516910664) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013430876934635680) (lf 9150666047623862812768) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 14161191059) (lf 3473789) (lf 1044949476047454278) (lf 14161191059)) (node (lf 4228243499) (lf 954848889621086236) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 1080966172667084858) (lf 6376005711) (lf 6376005711)) (node (lf 16175177933) (lf 7453223270889304653832) (lf 16175177933) (lf 16175177933))) (node (node (lf 120409073868947) (lf 117659959124054) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841255) (lf 954855485617012776) (lf 105015642841255) (lf 105015642841255)) (node (lf 990909030104334484) (lf 1116998268758032448) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023655) (lf 7453178237092054122508) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 7969714100451206758426) (lf 4630618117)) (node (lf 11208532131) (lf 1080980467862077524) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 8855355984270085161004) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 9150566961834990714964) (lf 14832804045) (lf 14832804045))) (node (node (lf 385055) (lf 3490139) (lf 1044943976341749798) (lf 385055)) (node (lf 1400875) (lf 9150359765465805717532) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 116560447176788) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455))) (node (node (lf 1286293) (lf 85771235917852) (lf 1286293) (lf 1286293)) (node (lf 62125695672361) (lf 1116978477548732444) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192783) (lf 981886980059775034) (lf 62128917192783) (lf 62128917192783)) (node (lf 1925327) (lf 7231916385199915925512) (lf 1925327) (lf 1925327))) (node (node (lf 10478020865789331144716) (lf 102263641669690) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 20938948648) (lf 8634031081983163662376) (lf 20938948648) (lf 20938948648)) (node (lf 119311441649815) (lf 981901273039798344) (lf 119311441649815) (lf 119311441649815)) (node (lf 1941725) (lf 7969732107153134878732) (lf 1941725) (lf 1941725)))) (node (node (node (lf 319495) (lf 3227961) (lf 7674737332057157451802) (lf 319495)) (node (lf 11342749829) (lf 1053962168632688730) (lf 11342749829) (lf 11342749829)) (node (lf 46734412161093) (lf 9150593961442522431532) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 8265123247394833252438) (lf 15101321431) (lf 15101321431))) (node (node (lf 1695903) (lf 3539301) (lf 7674728336952530599984) (lf 1695903)) (node (lf 8633913990596238000266) (lf 7896044218846057807900) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 1035951071812173920) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 127008828350631) (lf 5682272789415183171592) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14429708439) (lf 1008898684836642856) (lf 14429708439) (lf 14429708439)) (node (lf 97318390276241) (lf 9150359772062875484200) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898670284) (lf 981890277923422272) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057856689) (lf 7674737322161552801800) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990879889489035404) (lf 1053947875249963072) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015911276715) (lf 9150593959243499175976) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348821) (lf 1035947767908483144) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 7674755338759085572108) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3227925) (lf 7674755343157132083220) (lf 286731)) (node (lf 14966579351) (lf 6711476235) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405495) (lf 7822257251347178405932) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 954875277900152908) (lf 1794139) (lf 1794139))) (node (node (lf 614411) (lf 3227975) (lf 1044942876427452448) (lf 614411)) (node (lf 8486322024707295297670) (lf 1080990363466727526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 954868686333313088) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212121) (lf 1117012562409193562) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 14026940553) (lf 3252619) (lf 1044943978355015748) (lf 14026940553)) (node (lf 130304007577741) (lf 1008892084880998428) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 8486367067296275890234) (lf 130306155323533) (lf 130306155323533)) (node (lf 199018785882154) (lf 6272613635771236352008) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 1269787) (lf 1116987274916986924) (lf 1269787) (lf 1269787)) (node (lf 1466531) (lf 8855274917277769089064) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 963875880085143616) (lf 1744981) (lf 1744981)) (node (lf 135255098540210) (lf 7453151215494289850380) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1597579) (lf 3178785) (lf 7969876227838769135638) (lf 1597579)) (node (lf 106113677893777) (lf 1080976070084001868) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592305) (lf 918828887084433452) (lf 4362592305) (lf 4362592305)) (node (lf 999920078253867210) (lf 8855473095452583051340) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 112711552966797) (lf 3375445) (lf 7674611237864660615206) (lf 112711552966797)) (node (lf 128104984289447) (lf 9150341751067296202780) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964745) (lf 131953610063944) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181492323) (lf 1080992560946430052) (lf 7181492323) (lf 7181492323))) (node (node (lf 12013756563) (lf 12214951943) (lf 1044949476315889738) (lf 12013756563)) (node (lf 12819243183) (lf 9150539909450900865052) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 8855355991966666555450) (lf 14027448523) (lf 14027448523)) (node (lf 16175161575) (lf 6272640657369000624136) (lf 16175161575) (lf 16175161575))) (node (node (lf 8043618171440365453450) (lf 123157517262944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135802505322663) (lf 92365688209448) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775720983) (lf 9150639008433912496192) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781943) (lf 6051252709085342334988) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 7674593216869081333786) (lf 9463472261)) (node (lf 11476983971) (lf 981902375571374166) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 954857685714108460) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 8855446078252865290324) (lf 1826911) (lf 1826911))) (node (node (lf 1187979) (lf 3342687) (lf 1044957170481479718) (lf 1187979)) (node (lf 58827831861283) (lf 918834390011314204) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291179273090748661770) (lf 1117009268035223636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1612353544697692198) (lf 6124949611188743929864) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 1745045) (lf 1116978478823964700) (lf 1745045) (lf 1745045)) (node (lf 91880723694654925561987088) (lf 9150638988642703196188) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62128917192777) (lf 9150593969139103825978) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080992568866095278) (lf 7969786148149640167432) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 121506840682651) (lf 102263910334522) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638710399019) (lf 963862685945610280) (lf 34638710399019) (lf 34638710399019)) (node (lf 118211661586583) (lf 1053958868151468104) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577716415) (lf 7231889365801174908940) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1368199) (lf 3391803) (lf 1044946174559731738) (lf 1368199)) (node (lf 56628003282983) (lf 1080983766665396314) (lf 56628003282983) (lf 56628003282983)) (node (lf 46734412128261) (lf 1116987273641754668) (lf 46734412128261) (lf 46734412128261)) (node (lf 122610245099727) (lf 8486511197877514797142) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1140957193) (lf 3359083) (lf 7969885249331675054128) (lf 1140957193)) (node (lf 33538393350187) (lf 8855274910680699322396) (lf 33538393350187) (lf 33538393350187)) (node (lf 1679437) (lf 126456051843172) (lf 1679437) (lf 1679437)) (node (lf 135805189808295) (lf 6272568599774962565128) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805764245) (lf 1035920282600914984) (lf 10805764245) (lf 10805764245)) (node (lf 132503030833297) (lf 918834390816620584) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898653840) (lf 1053947873035092032) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974965) (lf 1044946173351772168) (lf 974965) (lf 974965))) (node (node (lf 4228128799) (lf 112155286896647) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454618) (lf 9150620980841263448104) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769431) (lf 123152013983816) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 7010456383720266088468) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548899) (lf 3277079) (lf 6493974572352735019030) (lf 548899)) (node (lf 53328528777233) (lf 128652189450312) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691372719) (lf 8633913990591875072044) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558297154224275482) (lf 9150539935839179931724) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1663115) (lf 3408201) (lf 1044949473497317408) (lf 1663115)) (node (lf 22542605918217) (lf 1080992562758418538) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044291) (lf 1035933479626129472) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025113761) (lf 9150666044325327929434) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 7969930296323065118788) (lf 7674638256168252833928)) (node (lf 1062946280693907596) (lf 1080949679992668188) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8117504253868195217548) (lf 918836583665827898) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772442827) (lf 7453205256490795139080) (lf 15772442827) (lf 15772442827))) (node (node (lf 50031738740763) (lf 105565331218496) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388627) (lf 7822284270745919422504) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623764) (lf 8855419045659984740416) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 1044916486805815308) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3293473) (lf 1044953870872805398) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 981901276059746388) (lf 15100813457) (lf 15100813457)) (node (lf 11806208975238779502624) (lf 1008900880974020652) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 999919527894007962) (lf 8265105231896812109908) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 7527046286980976582794) (lf 3490133) (lf 7969786164642314584102) (lf 7527046286980976582794)) (node (lf 128104447385737) (lf 774704902646890524) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 112162400665676) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007331) (lf 9150639029324633423974) (lf 15504007331) (lf 15504007331))) (node (node (lf 46731190509587) (lf 100066028249116) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433771) (lf 9150548916650155622428) (lf 1433771) (lf 1433771)) (node (lf 13893198023) (lf 8486457139288823463994) (lf 13893198023) (lf 13893198023)) (node (lf 1974503) (lf 7453232278088559411208) (lf 1974503) (lf 1974503))) (node (node (lf 18143888236557) (lf 126456052146278) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220161190) (lf 7822338313941447966760) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 65427317907527) (lf 981896874993221704) (lf 65427317907527) (lf 65427317907527)) (node (lf 1693419988264583256) (lf 7010483400919983849484) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 10000375941) (lf 3522861) (lf 7453250302382673575962) (lf 10000375941)) (node (lf 15235113123) (lf 1035945571368353878) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8265105209906579554348) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 1080980466318475348) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1695889) (lf 3473761) (lf 7674728333653995716650) (lf 1695889)) (node (lf 102816082665643) (lf 100066027929628) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 1053959972763549782) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577798375) (lf 7453115184498247565320) (lf 16577798375) (lf 16577798375))) (node (node (lf 1237015) (lf 92368037019688) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491159056) (lf 7084324435803647606824) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 101553901350691461298454544) (lf 8855473085556978401338) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 202317723467824) (lf 7305766411889671651336) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 88521223348365) (lf 1116994971229945914) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115755) (lf 8265123222106065813544) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804116066455) (lf 1008923970718318664) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 1044928581433901068) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205138888510980100) (lf 3162431) (lf 7674584212968361459744) (lf 9740205138888510980100)) (node (lf 10847144907794660253702) (lf 1035951068658057312) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97926681079912863791333380) (lf 864793395250855994) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070879) (lf 1035945568885309526) (lf 14967070879) (lf 14967070879))) (node (node (lf 2214731785) (lf 3506539) (lf 7969930285327948841008) (lf 2214731785)) (node (lf 33538393350181) (lf 7822284264148849655836) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 1053968768856572006) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 1044917586049024008) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14563942551) (lf 1116985075625295912) (lf 14563942551) (lf 14563942551)) (node (lf 132504104607889) (lf 1008906383364194344) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 8855355995265201438784) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 1044953869933281288) (lf 974931) (lf 974931))) (node (node (lf 6375596059) (lf 116553870278663) (lf 6375596059) (lf 6375596059)) (node (lf 4362575931) (lf 837769597792239660) (lf 4362575931) (lf 4362575931)) (node (lf 66526426865737) (lf 1117015860944044104) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 7969687075554907602964) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 6494001593950499291158) (lf 1204357)) (node (lf 10625756967207516225552) (lf 136348502523976) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575583) (lf 7527136367765052981292) (lf 12953575583) (lf 12953575583)) (node (lf 122610379350219) (lf 8855419052257054507084) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 42334217805837) (lf 3195211) (lf 7305658340891777351716) (lf 42334217805837)) (node (lf 3288670245) (lf 6346436651858344083484) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575395639430) (lf 112162400469064) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 1117015860944076896) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1812127763) (lf 3375485) (lf 1044957172494745668) (lf 1812127763)) (node (lf 3288719403) (lf 918820092602056732) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898083468) (lf 1008908577555415098) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1062978719843958954) (lf 6125057697579801018376) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 85232590957989897410068490) (lf 112162400985164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1458340) (lf 8486367057400671240232) (lf 1458340) (lf 1458340)) (node (lf 121510599237829) (lf 8855446067257749012544) (lf 121510599237829) (lf 121510599237829)) (node (lf 2040055) (lf 6272586616372495335436) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 7231844337501482516506) (lf 2483101701)) (node (lf 1335331) (lf 116557561495636) (lf 1335331) (lf 1335331)) (node (lf 12953567392) (lf 1080958476085690412) (lf 12953567392) (lf 12953567392)) (node (lf 14832853149) (lf 8855401042256591503444) (lf 14832853149) (lf 14832853149))) (node (node (lf 647185) (lf 3359067) (lf 7674728331454972461094) (lf 647185)) (node (lf 8560081976655523119240) (lf 774704904525938716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 50033081294923) (lf 1117004869988712524) (lf 50033081294923) (lf 50033081294923)) (node (lf 1603345245797105732) (lf 765696606900404250) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1220755) (lf 918820095219302428) (lf 1220755) (lf 1220755)) (node (lf 1450033) (lf 9150593952646429409308) (lf 1450033) (lf 1450033)) (node (lf 1695943) (lf 8265105217603160948794) (lf 1695943) (lf 1695943)) (node (lf 1974447) (lf 1044926382142177288) (lf 1974447) (lf 1974447))) (node (node (lf 18143888187405) (lf 131953610285168) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705065) (lf 9150503887250951602216) (lf 8120705065) (lf 8120705065)) (node (lf 119311441748119) (lf 1053954470104891464) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712122584) (lf 6125057699778824273932) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 13221666949) (lf 3260721) (lf 1044931880908357658) (lf 13221666949)) (node (lf 10773096719422698307588) (lf 1117010364661170262) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8338874188302428700867) (lf 981879283478380588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195735) (lf 9150621005030519259220) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1302663) (lf 3391845) (lf 7969903260431649685546) (lf 1302663)) (node (lf 129205167022243) (lf 7084387479601361141788) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509461699) (lf 1053962171786805338) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805324288167) (lf 5903624711100845686792) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1252047977422446598) (lf 954855489308098600) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 106114751783081) (lf 7895981175048344272936) (lf 106114751783081) (lf 106114751783081)) (node (lf 132506252353741) (lf 9150666026733141884986) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 7674728314962298044424) (lf 16175145169) (lf 16175145169))) (node (node (lf 720662262378037388) (lf 981890281211904064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11584834534455804051498) (lf 9150566937645734903848) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9076770979996205891734) (lf 1080981565829988424) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 1044931879968833548) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9731907717) (lf 3350935) (lf 1044926383752790048) (lf 9731907717)) (node (lf 127005338443943) (lf 126452897726564) (lf 127005338443943) (lf 127005338443943)) (node (lf 954875284410613892) (lf 963872587053187130) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1843297) (lf 8634112172065223917654) (lf 1843297) (lf 1843297))) (node (node (lf 5436088337) (lf 3457393) (lf 7305793463174249873470) (lf 5436088337)) (node (lf 11068316684945203691532) (lf 8486367050803601473564) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1495239061920055308) (lf 1117021362663129194) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131957033582760) (lf 6272586614173472079880) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 14563844233) (lf 963864887317676076) (lf 14563844233) (lf 14563844233)) (node (lf 8855301943827497320592) (lf 1080963977402253352) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916739) (lf 8265096213702441074752) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 5903624713299868942348) (lf 679987) (lf 679987))) (node (node (lf 10805829787) (lf 117656804573256) (lf 10805829787) (lf 10805829787)) (node (lf 4362575901) (lf 100067101671468) (lf 4362575901) (lf 4362575901)) (node (lf 136904298930391) (lf 136347495727176) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260685) (lf 7231844334202947633172) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 1044942875622146068) (lf 286725)) (node (lf 12819095707) (lf 123154631229512) (lf 12819095707) (lf 12819095707)) (node (lf 1432179870104240158) (lf 7084387488397454164012) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 16711885013) (lf 1117021358502264904) (lf 16711885013) (lf 16711885013))) (node (node (lf 106507) (lf 3227973) (lf 7969849211738563002400) (lf 106507)) (node (lf 8486285992611741450374) (lf 136348502524004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 1116994974384062522) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401457315920) (lf 1008926170010091610) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 14026940557) (lf 3424627) (lf 1044953873557159998) (lf 14026940557)) (node (lf 130303739125925) (lf 954848888547246108) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301381) (lf 7896071256936496496698) (lf 121510062301381) (lf 121510062301381)) (node (lf 58830516477995) (lf 1044919785072312328) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 118757323341960) (lf 1080958477629521964) (lf 118757323341960) (lf 118757323341960)) (node (lf 3959840787) (lf 7822257249148155150376) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 9150539929242110165056) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597575) (lf 3440925) (lf 1044931880639922198) (lf 1597575)) (node (lf 10805813393) (lf 1008918476045942860) (lf 10805813393) (lf 10805813393)) (node (lf 12819292319) (lf 8633941012189639344172) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 1053954470105088076) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112710479126669) (lf 3178833) (lf 7969786163542802956324) (lf 112710479126669)) (node (lf 92919941079177) (lf 8264898035527627112476) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 12214632520) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859683) (lf 1053968763756265572) (lf 1859683) (lf 1859683))) (node (node (lf 10403111059) (lf 3506557) (lf 1044953874094030918) (lf 10403111059)) (node (lf 4228243495) (lf 8486457122796149047324) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 1116994970222919738) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 7674584199774221926408) (lf 16175177901) (lf 16175177901))) (node (node (lf 6862900449933387776138) (lf 119858982346842) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015642841239) (lf 963862685005971496) (lf 105015642841239) (lf 105015642841239)) (node (lf 990910679573102740) (lf 8855473088855513284672) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023639) (lf 7674539165976971395084) (lf 2023639) (lf 2023639)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 8191075029336124031002) (lf 2483200005)) (node (lf 11476967587) (lf 1080980468130512980) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 9150503889449974857772) (lf 5033730115) (lf 5033730115)) (node (lf 14832803997) (lf 1008922871475208276) (lf 14832803997) (lf 14832803997))) (node (node (lf 647199) (lf 3162463) (lf 1044946175365038118) (lf 647199)) (node (lf 32438613270563) (lf 837769596718497820) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979639883) (lf 1035944474742407252) (lf 58829979639883) (lf 58829979639883)) (node (lf 56631493189671) (lf 5534653800828964536328) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14295474325) (lf 1080949681536499740) (lf 14295474325) (lf 14295474325)) (node (lf 35737416605713) (lf 8855473069064303984668) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 8855419042361449857082) (lf 53331750395977) (lf 53331750395977)) (node (lf 1925295) (lf 7305703361494888349704) (lf 1925295) (lf 1925295))) (node (node (lf 10478020867438799912972) (lf 102263910105146) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 171531867521064) (lf 8855392010868080934952) (lf 171531867521064) (lf 171531867521064)) (node (lf 135804250415255) (lf 1008922871206674504) (lf 135804250415255) (lf 135804250415255)) (node (lf 1933532) (lf 8191093036038052151308) (lf 1933532) (lf 1933532)))) (node (node (node (lf 581639) (lf 3277113) (lf 1044943975536443418) (lf 581639)) (node (lf 11611185285) (lf 1080983764853276679) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 1035922479141126188) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162911) (lf 8855419057754612645974) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1695919) (lf 3359079) (lf 7969876242132420296752) (lf 1695919)) (node (lf 8633913991695749628042) (lf 837755299309240348) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456714) (lf 1053965470321688672) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16577781959) (lf 5903633718300100444168) (lf 16577781959) (lf 16577781959))) (node (node (lf 14429905047) (lf 92368037249064) (lf 14429905047) (lf 14429905047)) (node (lf 132503030833321) (lf 837769597523804200) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008921229322190992) (lf 1008911876090298432) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507057660081) (lf 7969885227341442498568) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302559) (lf 1080969472745799744) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 1035920280117870632) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603593) (lf 1053962166686400584) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 1044949472155140108) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 1044949472692011028) (lf 548875)) (node (lf 14966841503) (lf 9328951368) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405487) (lf 8264979109117012951084) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909840411) (lf 8486457149184428113996) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1155211) (lf 3260743) (lf 7674737335355692335136) (lf 1155211)) (node (lf 1384489) (lf 1080990363735162982) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 963875885588070464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212065) (lf 8855473103149164445786) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11879587985) (lf 3408249) (lf 7674755369545411149892) (lf 11879587985)) (node (lf 130303739076749) (lf 85768618442780) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 8633941019886220738618) (lf 121509793800333) (lf 121509793800333)) (node (lf 1630361895557480490) (lf 6493974564656153624584) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 32437673631771) (lf 102266796302394) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466515) (lf 9150422822457658785832) (lf 1466515) (lf 1466515)) (node (lf 48933972369477) (lf 8486466149786613104704) (lf 48933972369477) (lf 48933972369477)) (node (lf 991349) (lf 7674512144379207122956) (lf 991349) (lf 991349)))) (node (node (node (lf 1335443) (lf 3211553) (lf 1044942875756363798) (lf 1335443)) (node (lf 123705863938193) (lf 1117004867103031372) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592289) (lf 954857684640268332) (lf 4362592289) (lf 4362592289)) (node (lf 999920078253867162) (lf 9150621000632472748108) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 6346382602072256233604) (lf 3391829) (lf 1044928583178731558) (lf 6346382602072256233604)) (node (lf 128104447402121) (lf 819749700650762268) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852101) (lf 136351656640584) (lf 48933703852101) (lf 48933703852101)) (node (lf 7181459523) (lf 1117021358502264932) (lf 7181459523) (lf 7181459523))) (node (node (lf 14161240211) (lf 9060286475) (lf 1044953874765119568) (lf 14161240211)) (node (lf 1450159) (lf 963856088875843612) (lf 1450159) (lf 1450159)) (node (lf 14027448519) (lf 9150503897146556252218) (lf 14027448519) (lf 14027448519)) (node (lf 1974507) (lf 6494001586253917896712) (lf 1974507) (lf 1974507))) (node (node (lf 8043618172539877081226) (lf 12214919268) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802505322647) (lf 1035920280117641256) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 9150666030031676768320) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 6125039685380314759180) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 7969741122048971030554) (lf 10000343173)) (node (lf 12013854883) (lf 1008923973335646294) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 8634031084182186917932) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034775) (lf 9150593983432754987092) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1187975) (lf 3375457) (lf 7969786166841337839658) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 954863187030343708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 1008923976489762902) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257891) (lf 6493884492663606050824) (lf 15638257891) (lf 15638257891))) (node (node (lf 10537312389) (lf 100066833522728) (lf 10537312389) (lf 10537312389)) (node (lf 91882494649641645491191848) (lf 9150666010240467468316) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62127843385361) (lf 1035930175722520634) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 8191147077034557440008) (lf 1974385) (lf 1974385))) (node (node (lf 86322065875085) (lf 1053944576715079738) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638710399003) (lf 8634040089182418419752) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804653068487) (lf 1080980466318344264) (lf 135804653068487) (lf 135804653068487)) (node (lf 1827007) (lf 7453250294686092181516) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1630343) (lf 3440955) (lf 1044949473094664218) (lf 1630343)) (node (lf 10846892702916925472774) (lf 1117012563684425818) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 55530505150469) (lf 8855491092258906521644) (lf 55530505150469) (lf 55530505150469)) (node (lf 14967070935) (lf 8634085150467459645526) (lf 14967070935) (lf 14967070935))) (node (node (lf 2214731789) (lf 3391851) (lf 1044943977012838448) (lf 2214731789)) (node (lf 26941055131661) (lf 9150422815860589019164) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 128655075131492) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076843046387410583718) (lf 7231799291609604079624) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659209) (lf 1053934680841994280) (lf 10134659209) (lf 10134659209)) (node (lf 106114751733905) (lf 954863187835650088) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728595) (lf 1080969471201968192) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 7969930263337716285448) (lf 958563) (lf 958563))) (node (node (lf 6375612447) (lf 112159246352456) (lf 6375612447) (lf 6375612447)) (node (lf 104466155389082) (lf 8855491090059883266088) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426882121) (lf 1035951066443415624) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 7231817312605183361044) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 7231844335302459260950) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 131948912115719) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691372703) (lf 8855274919476792344620) (lf 106115691372703) (lf 106115691372703)) (node (lf 1558297154224209946) (lf 8043744298613848326220) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1155085) (lf 3457353) (lf 1044953871543894048) (lf 1155085)) (node (lf 3288670247) (lf 1117021359777448042) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 1053947878135644224) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890961617) (lf 1035951066443448416) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1204243) (lf 3506553) (lf 8191291225207982391364) (lf 1204243)) (node (lf 1062944631225090188) (lf 1116978477548503068) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 954865381221662778) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15772442795) (lf 7674566185375712411656) (lf 15772442795) (lf 15772442795))) (node (node (lf 50031738707987) (lf 12214919240) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824099) (lf 7896071247040891846696) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 9150566950839874437184) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147495) (lf 5682272791614206427148) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1089541) (lf 3195173) (lf 6272613645666841002010) (lf 1089541)) (node (lf 15101075617) (lf 1008922873824018516) (lf 15101075617) (lf 15101075617)) (node (lf 106115691323553) (lf 94564711465004) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305051) (lf 963886875201421396) (lf 15101305051) (lf 15101305051))) (node (node (lf 7527046286980775231620) (lf 3539285) (lf 1044931881713664038) (lf 7527046286980775231620)) (node (lf 128104984289417) (lf 7527046286976412385308) (lf 128104984289417) (lf 128104984289417)) (node (lf 12101460473106039095364) (lf 1035940076695896140) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15772442819) (lf 9150666053121420951658) (lf 15772442819) (lf 15772442819))) (node (node (lf 46731190509573) (lf 864776899690758172) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226791) (lf 8855419025868775440412) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 8634031091878768312378) (lf 14966972619) (lf 14966972619)) (node (lf 16175128783) (lf 7674593206973476683784) (lf 16175128783) (lf 16175128783))) (node (node (lf 33537319477275) (lf 128655075369066) (lf 33537319477275) (lf 33537319477275)) (node (lf 1107989974220161174) (lf 8265060171711282511912) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232641372183) (lf 1008918473160097864) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456473) (lf 7231844329804901122060) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11074117765) (lf 3178801) (lf 7969759136447480545306) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 1080981567373705302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 963864884968865836) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 1117009263874310228) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1302667) (lf 3490145) (lf 7969876238833885413418) (lf 1302667)) (node (lf 129204361732267) (lf 1053942378832674844) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206375243971) (lf 1080981570527821910) (lf 129206375243971) (lf 129206375243971)) (node (lf 15638257863) (lf 7674476113383164837896) (lf 15638257863) (lf 15638257863))) (node (node (lf 1252017190627065862) (lf 918826692020633640) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 97318524526761) (lf 774711499716657192) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085573325) (lf 9150620990736868098106) (lf 123709085573325) (lf 123709085573325)) (node (lf 202317723467824) (lf 7674701293364533772296) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 121506840682645) (lf 1116994971498381370) (lf 121506840682645) (lf 121506840682645)) (node (lf 34638576115739) (lf 981877084455125032) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061571270) (lf 117654455763016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 7231916387398939181068) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605864921497911300) (lf 3244351) (lf 7231871362397781671968) (lf 79791760605864921497911300)) (node (lf 10847144907794593103878) (lf 1053965467436007520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289283) (lf 102266795786298) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038159) (lf 1053959967663226966) (lf 14967038159) (lf 14967038159))) (node (node (lf 3288473609) (lf 3285391) (lf 1044949474571059248) (lf 3288473609)) (node (lf 26941055082509) (lf 7896071240443822080028) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104516) (lf 1080990366620844134) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905372803241) (lf 5903651732698609958920) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14563860617) (lf 100067101990956) (lf 14563860617) (lf 14563860617)) (node (lf 7084346957107568115856) (lf 100066833236008) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6107586579) (lf 9150503900445091135552) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 1044957168468213768) (lf 974899) (lf 974899))) (node (node (lf 4228112407) (lf 116557292929096) (lf 4228112407) (lf 4228112407)) (node (lf 4094124077) (lf 864791195556511788) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769417) (lf 126450683117640) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 6272613642368306118676) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 7674593214670058078230) (lf 1335429)) (node (lf 10805829789) (lf 136348770959432) (lf 10805829789) (lf 10805829789)) (node (lf 12819325111) (lf 7822284272944942678060) (lf 12819325111) (lf 12819325111)) (node (lf 122610379350171) (lf 9150566957436944203852) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 80999653353768227677749252) (lf 3244363) (lf 7674593222366639472676) (lf 80999653353768227677749252)) (node (lf 26940786647049) (lf 819747501627473948) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575865442438) (lf 116560447045704) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1013431976714764448) (lf 8634112177562782056544) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10134659219) (lf 3391869) (lf 7674755370644922777670) (lf 10134659219)) (node (lf 3288719399) (lf 8633995046589074866204) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 102261292859450) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 6493992579054663139336) (lf 16175177963) (lf 16175177963))) (node (node (lf 120407194837147) (lf 116560447463508) (lf 120407194837147) (lf 120407194837147)) (node (lf 1458324) (lf 8855301938875533361192) (lf 1458324) (lf 1458324)) (node (lf 119311307415701) (lf 9150593972437638709312) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 7010456379322219577356) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 7305631313796454940698) (lf 4630585349)) (node (lf 2617548835) (lf 1035944471588290644) (lf 2617548835) (lf 2617548835)) (node (lf 106115624206496) (lf 1116987273641525292) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101305045) (lf 9150548947436481200212) (lf 15101305045) (lf 15101305045))) (node (node (lf 253963) (lf 3391835) (lf 7969876236634862157862) (lf 253963)) (node (lf 1044928033423917192) (lf 8486276978811053899804) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 58829174317131) (lf 963886880704348244) (lf 58829174317131) (lf 58829174317131)) (node (lf 1603345245797105700) (lf 999883787524096026) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 14295408787) (lf 954848891969896476) (lf 14295408787) (lf 14295408787)) (node (lf 35737416622125) (lf 1035913683048103964) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827023) (lf 963872581550260282) (lf 1827023) (lf 1827023)) (node (lf 1925351) (lf 7305676339897124077576) (lf 1925351) (lf 1925351))) (node (node (lf 33537319477269) (lf 136351656763512) (lf 33537319477269) (lf 33537319477269)) (node (lf 20938489896) (lf 7896161319033439420456) (lf 20938489896) (lf 20938489896)) (node (lf 122610110881991) (lf 1080976068271767624) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905708339416) (lf 7231862344203410636812) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 13221798021) (lf 3309873) (lf 7674728324857902694426) (lf 13221798021)) (node (lf 11342749859) (lf 1008926172358901850) (lf 11342749859) (lf 11342749859)) (node (lf 1613893) (lf 1008900881242652716) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 8855491114249139077204) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1433735) (lf 3424613) (lf 1044949474168406058) (lf 1433735)) (node (lf 6862972516324592599178) (lf 837755297430192156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314800843) (lf 1080983769551077466) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608413863) (lf 7305577260705321746440) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10256777031044682629126) (lf 963862688294420520) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030849705) (lf 8264916056523206393896) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709085556881) (lf 918839882200711232) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175145137) (lf 7969876220142187741192) (lf 16175145137) (lf 16175145137))) (node (node (lf 990879889489084564) (lf 1008911876090232839) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11584834534455804051482) (lf 1008898682219397160) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061472918) (lf 1117010363385823304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 7969876222341210996748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11342520453) (lf 3408193) (lf 7231916398394055458848) (lf 11342520453)) (node (lf 127005875314855) (lf 128651921014884) (lf 127005875314855) (lf 127005875314855)) (node (lf 112163408068740) (lf 1008908583326974010) (lf 112163408068740) (lf 112163408068740)) (node (lf 53332690018385) (lf 8855473100950141190230) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5436219409) (lf 3482023) (lf 7674728344649111994430) (lf 5436219409)) (node (lf 11068316686594672459788) (lf 8633941003393546321948) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724082885) (lf 1117024661198012528) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355080093864) (lf 6493947543058389352456) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 14563942537) (lf 963864887586111532) (lf 14563942537) (lf 14563942537)) (node (lf 8855301943827497287824) (lf 1116992774421282856) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14295916691) (lf 954868680830386240) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103079349665842) (lf 6051198665889813790732) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805829783) (lf 117657073008712) (lf 10805829783) (lf 10805829783)) (node (lf 4094009373) (lf 1035927981396901932) (lf 4094009373) (lf 4094009373)) (node (lf 15101272279) (lf 1053968763756265544) (lf 15101272279) (lf 15101272279)) (node (lf 3162383) (lf 7305631310497920057364) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 7674737328758622568468) (lf 548869)) (node (lf 14966579355) (lf 6711476231) (lf 14966579355) (lf 14966579355)) (node (lf 1432179870104141854) (lf 837764093523214380) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 16711950553) (lf 1117024657037197384) (lf 16711950553) (lf 16711950553))) (node (node (lf 221195) (lf 3162439) (lf 7305793446681575456800) (lf 221195)) (node (lf 8486322021408760414342) (lf 136348770959460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98530627489893313900199942) (lf 105565330669632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457315872) (lf 8486511200076538052698) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 10805715081) (lf 3473779) (lf 7674737355146901635140) (lf 10805715081)) (node (lf 97318390243469) (lf 963856087936204828) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 8265006138411358617658) (lf 130306155323589) (lf 130306155323589)) (node (lf 199018786078794) (lf 6051252706886319079432) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 118757994446984) (lf 1080958477897957420) (lf 118757994446984) (lf 118757994446984)) (node (lf 1499315) (lf 8264979106917989695528) (lf 1499315) (lf 1499315)) (node (lf 14698569875) (lf 8043744292016778559552) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1204363) (lf 3490077) (lf 7305793441184017317910) (lf 1204363)) (node (lf 12953329821) (lf 112159246549068) (lf 12953329821) (lf 12953329821)) (node (lf 7084410014100092207262) (lf 8855301941074556616748) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245001371) (lf 1080976068271964236) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112711552868493) (lf 3211601) (lf 1044931881579446308) (lf 112711552868493)) (node (lf 128104447402149) (lf 8633832917002489233436) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852103) (lf 126456051843144) (lf 48933703852103) (lf 48933703852103)) (node (lf 6913040483) (lf 1080990361923141732) (lf 6913040483) (lf 6913040483))) (node (node (lf 12013723795) (lf 3539325) (lf 1044957172628963398) (lf 12013723795)) (node (lf 11879702699) (lf 8634031075386093895708) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 8043699252721969889338) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 8191093033839028895752) (lf 15906480301) (lf 15906480301))) (node (node (lf 8043492070650799079562) (lf 119858982379610) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 100617327796375) (lf 981877083783888936) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 9150620994035402981440) (lf 1761367) (lf 1761367)) (node (lf 2023607) (lf 7969687071156861091852) (lf 2023607) (lf 2023607)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 1044923084815204378) (lf 4630683653)) (node (lf 12013838499) (lf 1117009264881107028) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 7896161321232462676012) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 8486511196778003169364) (lf 14832738461) (lf 14832738461))) (node (node (lf 647215) (lf 3277151) (lf 1044949473899970598) (lf 647215)) (node (lf 58827831877675) (lf 864791194482769948) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 1053958873251922004) (lf 58829979607107) (lf 58829979607107)) (node (lf 65427854647335) (lf 5682227753418909384712) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1220741) (lf 1080949681804935196) (lf 1220741) (lf 1220741)) (node (lf 62126769446957) (lf 9150620974244193681436) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 9150566947541339553850) (lf 62127843418185) (lf 62127843418185)) (node (lf 1892559) (lf 7453277314084833198088) (lf 1892559) (lf 1892559))) (node (node (lf 88521223397525) (lf 954865384644313146) (lf 88521223397525) (lf 88521223397525)) (node (lf 171531867521064) (lf 9150539916047970631720) (lf 171531867521064) (lf 171531867521064)) (node (lf 122609976631495) (lf 116554944118856) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023647) (lf 1044925282898968588) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1122439) (lf 3309881) (lf 7674755346455666966554) (lf 1122439)) (node (lf 774711505958748292) (lf 1080983766396960858) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55531042054213) (lf 1053936877919043628) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321423) (lf 9150566962934502342742) (lf 15101321423) (lf 15101321423))) (node (node (lf 7600842271574581133446) (lf 3424615) (lf 1044942877501194288) (lf 7600842271574581133446)) (node (lf 1417261) (lf 8486340029205837201436) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 1080987068085960800) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577781927) (lf 6051207670890045292552) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782145171) (lf 92368305684520) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751766673) (lf 864791195288076328) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360118928) (lf 105559827742784) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132506789224625) (lf 1044943974328483848) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214846491) (lf 1080969473014235200) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 1080956277062664232) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 1080983764853276744) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 1044953870201716748) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 1044953870738587668) (lf 286739)) (node (lf 1318945) (lf 126452897726536) (lf 1318945) (lf 1318945)) (node (lf 106115691405471) (lf 837764095402262572) (lf 106115691405471) (lf 106115691405471)) (node (lf 50033349713947) (lf 8634031101774372962380) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1269899) (lf 3293511) (lf 1044943975939096608) (lf 1269899)) (node (lf 26940786663461) (lf 1117019160754192486) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393151171) (lf 1008911881861857344) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025179345) (lf 9150621008329054142554) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 14027071633) (lf 3424633) (lf 7969903274725300846660) (lf 14027071633)) (node (lf 792728653582860428) (lf 1035913683047874588) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886822541) (lf 8855301948771138011194) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 7231844327605877866504) (lf 15906726091) (lf 15906726091))) (node (node (lf 32437539397651) (lf 102266796335162) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550856883) (lf 864783492264230952) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 8855401031261475225664) (lf 46734814781461) (lf 46734814781461)) (node (lf 958565) (lf 7969660049559096819724) (lf 958565) (lf 958565)))) (node (node (node (lf 1597587) (lf 3244321) (lf 7674737329858134196246) (lf 1597587)) (node (lf 123708011454621) (lf 963886877550231636) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 963864884029227052) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253801626) (lf 9150639015030982262860) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 7526974222789667537028) (lf 3424597) (lf 7231916401692590342182) (lf 7526974222789667537028)) (node (lf 97318121808009) (lf 6862963500321660567580) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 954875283403079756) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772475619) (lf 1117024657037197412) (lf 15772475619) (lf 15772475619))) (node (node (lf 7748434236364146507923) (lf 756690508365234204) (lf 1044957173300052048) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 8634040082585348653084) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 8265096210403906191418) (lf 14966989007) (lf 14966989007)) (node (lf 16175161551) (lf 7231871349203642138632) (lf 16175161551) (lf 16175161551))) (node (node (lf 1286173) (lf 12214952036) (lf 1286173) (lf 1286173)) (node (lf 135801968320663) (lf 1053934678895558696) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470535) (lf 954875276826345544) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 6272613637970259607564) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074084997) (lf 3440941) (lf 1044926383350136858) (lf 11074084997)) (node (lf 15235080355) (lf 1008923973604081750) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 8855392013067104190508) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034767) (lf 1035944469373681748) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1302673) (lf 3408225) (lf 1044931881982099498) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 963870386285101084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 117659958804566) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108608643271) (lf 7231754255613330292744) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14295474325) (lf 100066833555496) (lf 14295474325) (lf 14295474325)) (node (lf 91882494582086001678942224) (lf 819749701456068648) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553310987325458780586000) (lf 1080966172667314234) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 24696987728) (lf 1044931879700398088) (lf 24696987728) (lf 24696987728))) (node (node (lf 121506572230805) (lf 1080966174210916410) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064487963) (lf 8855401018067335692328) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976533143) (lf 1117009263874179144) (lf 122609976533143) (lf 122609976533143)) (node (lf 16510599358) (lf 7674611223571009454092) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1122313) (lf 3473723) (lf 1044953871141240858) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 123154362826848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042021381) (lf 9150638997438796218412) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610245099679) (lf 8855446079352376918102) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 3288473613) (lf 3441003) (lf 7969903263730184568880) (lf 3288473613)) (node (lf 33538124898341) (lf 864776895194464284) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921869) (lf 131953610063972) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803303) (lf 7305586267904576503816) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14563860629) (lf 1080956278606266408) (lf 14563860629) (lf 14563860629)) (node (lf 132504104607913) (lf 963870387090407464) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839167571) (lf 1116998268757803072) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 8191291192222633558024) (lf 958547) (lf 958547))) (node (node (lf 2080595991) (lf 112155286896651) (lf 2080595991) (lf 2080595991)) (node (lf 102816283967642) (lf 9150638995239772962856) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287332425) (lf 1053965465221333064) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 7305604288900155785236) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1106053) (lf 3326231) (lf 7305631311597431685142) (lf 1106053)) (node (lf 10625612834976808796176) (lf 131948912115723) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575607) (lf 9150422824656682041388) (lf 12953575607) (lf 12953575607)) (node (lf 1558295504352788506) (lf 8855401037858544992332) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 24740957921293) (lf 3490121) (lf 6494001601647080685604) (lf 24740957921293)) (node (lf 26940786663433) (lf 1117024658043895920) (lf 26940786663433) (lf 26940786663433)) (node (lf 963883583311200390) (lf 1080969475899916352) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123709890961569) (lf 1053965465221365856) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1543675923) (lf 3187075) (lf 1044949475913236548) (lf 1543675923)) (node (lf 1062946280693858444) (lf 8043699236229295472668) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132620) (lf 963872580610621498) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 8191075019440519381000) (lf 15772246187) (lf 15772246187))) (node (node (lf 85231410240267290920763402) (lf 12214952008) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550824083) (lf 8265006128515753967656) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486509076) (lf 1008911876358930496) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147479) (lf 6051207673089068548108) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 872488965) (lf 3227941) (lf 6493974574551758274586) (lf 872488965)) (node (lf 123708011454609) (lf 1008922874092453972) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624206496) (lf 1035922479140896812) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832853205) (lf 8486466160781729382484) (lf 14832853205) (lf 14832853205))) (node (node (lf 253969) (lf 3359063) (lf 7674701309857208188966) (lf 253969)) (node (lf 792726454291169416) (lf 7822194192156302082076) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12101460473106039078920) (lf 1053954475205410892) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15772442787) (lf 936823497136144392) (lf 15772442787) (lf 15772442787))) (node (node (lf 1243008891726479364) (lf 85770967253020) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1433767) (lf 9150566931048665137180) (lf 1433767) (lf 1433767)) (node (lf 1695947) (lf 8855392020763685584954) (lf 1695947) (lf 1695947)) (node (lf 16175128751) (lf 7969741112153366380552) (lf 16175128751) (lf 16175128751))) (node (node (lf 15944730714125) (lf 128655075401834) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107986125593821334) (lf 918826689671823400) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103367511432038939215151174) (lf 112156897542216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708339416) (lf 7305631306099873546252) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 13221601413) (lf 3211569) (lf 1044928582373425178) (lf 13221601413)) (node (lf 1351717) (lf 1080981567642140758) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8855401020266358947884) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393488019486) (lf 8634112170965712289876) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1433739) (lf 3514795) (lf 1044942877098541098) (lf 1433739)) (node (lf 102815948431523) (lf 1080963976596946972) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314784459) (lf 1117010367546851414) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638257831) (lf 1044912088490803208) (lf 15638257831) (lf 15638257831))) (node (node (lf 10256777031044682629126) (lf 918826692289069096) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751783085) (lf 7527046293573482151976) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178595533) (lf 8855491099955487916090) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177961) (lf 7305793433487435923464) (lf 16175177961) (lf 16175177961))) (node (node (lf 121506840682637) (lf 105562444988480) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576050203) (lf 8486484150990983086120) (lf 34638576050203) (lf 34638576050203)) (node (lf 8191327264458147414166) (lf 1035945568885194824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 7674638245168773726220) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152082650513412) (lf 3277119) (lf 7305658338692754096160) (lf 9740205152082650513412)) (node (lf 100616656707747) (lf 1117015861950873696) (lf 100616656707747) (lf 100616656707747)) (node (lf 117111747289221) (lf 918836590779400250) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 1080981565830103126) (lf 14967038111) (lf 14967038111))) (node (node (lf 5435957257) (lf 3408241) (lf 8191327243009885143088) (lf 5435957257)) (node (lf 11068316686594672508964) (lf 8265006121918684200988) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1495239061920104460) (lf 1117019163639873638) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136355549880550) (lf 6051225685288554807304) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10805747849) (lf 864785695783780396) (lf 10805747849) (lf 10805747849)) (node (lf 8855301943827497320616) (lf 1035927981128466472) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430150867) (lf 7896161332227578953792) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 6375596055) (lf 116553870278667) (lf 6375596055) (lf 6375596055)) (node (lf 4094124061) (lf 100067101442092) (lf 4094124061) (lf 4094124061)) (node (lf 123709622509781) (lf 128649974808648) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195149) (lf 6493974571253223391252) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3293467) (lf 1044926383081701398) (lf 1597573)) (node (lf 123705863954589) (lf 954875280248963148) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 8265006130714777223212) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 1008918473428697164) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 81000833945388945089052676) (lf 3342667) (lf 1044926384021225508) (lf 81000833945388945089052676)) (node (lf 2751766537) (lf 6862945485923151052828) (lf 2751766537) (lf 2751766537)) (node (lf 8486466157489704943750) (lf 117659958689864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714698912) (lf 9150621011627589025888) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10403094675) (lf 3416479) (lf 8191264204709729747014) (lf 10403094675)) (node (lf 4228259887) (lf 8855355975473992138780) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 1035930175722291258) (lf 5436465227) (lf 5436465227)) (node (lf 15906726093) (lf 7231862342004387381256) (lf 15906726093) (lf 15906726093))) (node (node (lf 120407060603027) (lf 116560447496276) (lf 120407060603027) (lf 120407060603027)) (node (lf 11946721428) (lf 9150449844055423057960) (lf 11946721428) (lf 11946721428)) (node (lf 990910679573217428) (lf 1035933474257403968) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130775) (lf 7231817308207136849932) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 7453205266386399789082) (lf 1409392645)) (node (lf 2885984291) (lf 1035944471856726100) (lf 2885984291) (lf 2885984291)) (node (lf 12953452704) (lf 7822338316140471222316) (lf 12953452704) (lf 12953452704)) (node (lf 15101305037) (lf 8486484175180238897236) (lf 15101305037) (lf 15101305037))) (node (node (lf 385035) (lf 3440987) (lf 7674737338654227218470) (lf 385035)) (node (lf 1044931881915957384) (lf 8633850931400998748188) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 50032947060803) (lf 981901279213862996) (lf 50032947060803) (lf 50032947060803)) (node (lf 13134604253569890156580) (lf 936836691275677728) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10537312403) (lf 963856091224653852) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446959) (lf 1053928081826021404) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 8855401027962940342330) (lf 1712209) (lf 1712209)) (node (lf 15772475599) (lf 7674611221371986198536) (lf 15772475599) (lf 15772475599))) (node (node (lf 10478020867438799962132) (lf 136351656796280) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 171531867521064) (lf 8265096200508301541416) (lf 171531867521064) (lf 171531867521064)) (node (lf 122610110881943) (lf 1117004865827602504) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712007896) (lf 7305649320498383061004) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 73735) (lf 3178809) (lf 7969876230037792391194) (lf 73735)) (node (lf 11611185315) (lf 119855827943514) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150531) (lf 8634085127377715462188) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321435) (lf 9150639019429028773972) (lf 15101321435) (lf 15101321435))) (node (node (lf 1695879) (lf 3457381) (lf 1044953872214982698) (lf 1695879)) (node (lf 8633859947400709554314) (lf 7527109337371195686940) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314768067) (lf 1117012566570106970) (lf 129207314768067) (lf 129207314768067)) (node (lf 15504007367) (lf 7674512142180183867400) (lf 15504007367) (lf 15504007367))) (node (node (lf 12282159251) (lf 981877086803935272) (lf 12282159251) (lf 12282159251)) (node (lf 132504104607919) (lf 774711501595705384) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579089) (lf 954868679756546112) (lf 132505178579089) (lf 132505178579089)) (node (lf 16174948529) (lf 8191237149027105013768) (lf 16174948529) (lf 16174948529))) (node (node (lf 990879889489084556) (lf 1008911878707740736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11584834534455803985946) (lf 8634085125178692206632) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9076798001593970114710) (lf 1008926169741606984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 1044942875085275148) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11342585993) (lf 3440961) (lf 7305703374689027883040) (lf 11342585993)) (node (lf 127005875298467) (lf 128652189450340) (lf 127005875298467) (lf 127005875298467)) (node (lf 116561454579844) (lf 102266796015674) (lf 116561454579844) (lf 116561454579844)) (node (lf 53332690018337) (lf 9150621006130030886998) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9731940489) (lf 3506545) (lf 1044942878440718398) (lf 9731940489)) (node (lf 97318390292645) (lf 8855301932278463594524) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 864793387868880954) (lf 121510062301387) (lf 121510062301387)) (node (lf 1117024664621465768) (lf 7305604282303086018568) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 87970997764232) (lf 1008900883591462956) (lf 87970997764232) (lf 87970997764232)) (node (lf 8855301943827363070096) (lf 7084387486198430908456) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14698602707) (lf 8486457142587358347328) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 12819112095) (lf 119855827861576) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 1053942379906416684) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 1080990361923141704) (lf 16711885015) (lf 16711885015)) (node (lf 3211535) (lf 7674566191972782178324) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p42390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ad295bc05f256b12a424452b1a5620322959c8a50aa14ac640087ed00e9201e40380c8a55f242c3ea52ad80be055a955c1610769154e3408552a5531fb445452a785d20d2a952c3d922c14a8e3fe80c8a54316cc94fc5af22c1488e911826e9207247c481877ca53b03d4420529b8ece0df294cc05f052600ec038529787ae100294ac7ed10b1486690c8078a52703cc14b831d108148be0a181e29083017c92c88c9108209b40078005245d496602f87f1102a4962922d245243d4926924827290ef23d443b52358ece0de20cbc1ef01120f5c0cb928d249a206a3e9c015019248d43e9484b9192212a442c90b1109224643d8890a2ef1d741be47ff8ffe03222a9c0c90aa645dc3fe524ba496085a948c0cf06e94a3e3f687f8a51b046c0aa42cd87ae0b32945c5730c9a184a909c06b24254a2604482cc90d7247c435528780be03cc0f4821702aa4a16926882ea4d30234081830724d14a0e11a86a2a5030ca4141527f8bbe05cc2ea527d82d610ea3f2c7e51165484e1949212a4f715ac34348bd923e22f2487c911121d201640280c8915b247c45651ad8bfa1a72422c845235a0d2a93cc279076549de117843ca4eb089c0f152178202485a434c3dd0fcf1f9c43452738a62039a3eec0ff0fb9211e0649235108d49c648b8844a4df242c41e524b905e1fb648587ec82bb0184064924b02b949b649488688fef24643fb521ba4360d3a8b0c77d0f82458448052298efa48a446c526ba3361af2490c9210f8149a602a80aca4cf24644235249a49220f2930c22f087d490e0319260907311948cf47dd811a012c05647d1907221043e887dd0fd2223c921526590020322921d24300e9498e485888aa4c309041375245a48a20fa92fc4470b6a123292ec061248d496e5f682c7171545b6027916c9023018407a82a10faf03243fe88010fa21f5c3f4881124b301c40018154a4af013c8bc5255813a0d2c3fb891910ad494e04992518a56039a927d24b0191491e92380c8a49b242c408524b902249264858800a48f200c922d1a702a921763ee885ca487001c2445217811a074c90b480d922e2032920c061007603cc91fc0712433032490c87e8903b23d440e523d844e10fa915d22b107148ee0f78154a473245c41c481992322062443c917110d48de0648819246b24643ff523380c60a54218826d042e20e448b882aa463085c0649219105506a604781a89027204c47a883ea45f0554038922d901a48ae48b87e89013085c09b882d12322022914c929120148860489220a32f024c8cb522780c20552912c7dd108123b648f88eca447210406487dd1009488619882e0835b023c0d6521f848209b20d6c125035948761a5921b8192215490cc9170ff9485e02980aca42b01ac19a921384860a0a908c06b066a090c14248fb8ea21f8e3f188faa41f01448b6520d811e06b2905c235087d093e126824f0f1548263cd92078c0a1eea3f2c7e5122948162a58684a40701fc0c3520182ca0eda8ffc7950f6547f60c881bea3f71ecc8fcc78d0fc224328fbc22503c547d60a191f08fcf1f9c48dc91b0f8147ce48e86848b6f1e6424285b6a3e30e1c1ce51ef8f421eea8f6c687123b233c3f0c7e1123a1f028f5c247006547a634387910ade23444578592a3cf0d2463451e580aa099a8f1c14323c30e241ce51df844a05140ee51dd8aee17e48edc645028a167a8ecc49308b5475e1c491d582960e728e9c6390f8947463cf85ff0f7522be48888aea39f1bbc8e6c79d0f7122ee49488ba8f6f1bbc3db51cb821a0dd2482c77d117e244448251c9915622de49488b6a38f47143c5435f86e60d7c07351c5805a00bc35c51c38c8e029411681dea383094c19982dea37f0cc416e51bd865e0b7a8ddc71f0c72135c28851b98f661a142b5c90f122223422b1c56301a615aa8dbc7910bca15bc2c851b587d60fbc8d9c091048a0cc416f45dd88a217728d8c0930a66114427451af907246b648b885490e7245c43951ab894e3d9a8d4c88d234f23d440951a589321b3c36c878aa3470e241cd51a181b2037c019519f8f1e4676360919b8f8223744888920848f091c124878aa33301b42998496a32f14d427451958a7a039a8c9c1230b11464631f8516a31f080433c47bd8f3a1ef28c6c44d089e0e643c548c5922e23128c5c63f0a35462606680db0471461e39387c4a30b1e6c3dd51838d2646062978568a2ff0df40708238a2fb1bec3ce87baa2f7019c08482af010145e603382b3010145de48b88a4a2eb04ec12f80328bbb024c29984e08baf17743c085d6a2e714b48b8c06d089212628b7c52d0ad145b6033810b010145ae2968496a2d3191c3e251678986459630891638f8222ec8b0c9291235457e19982e0a2bb092c16e470b89861c2a8adc90d11b7247c46d515985ee455e3e0885111fa248a8aac72722a718fc3e251518f121e0413e83b6a29f130c30b514d8dd245028a5c12d034d39be8a58e4b0bce39ba8a5c5eb0be238ea8a4d14907e60fec575514995fe0fdc68751479b060fe462751458af615f40195143868e1d528a0c24b065e0a2a89fc64d0ae6184289ec5e90a8a44c289dd139193e17d466651398bd617b46515137a26e0eec5b985eb16dd44de64685eb191d2dee1dd8b7aa26b0d1c17b47b38f1a1eca899c5470a963882898c4850969) (q (ReplayFast.packedGroup 6 0x4c1e11e930725314d7e29d8498a6bb0e1c1cd5303847a4c0c136529b82224a6a9adc0690412039a9acc7a50cc61f3a9abc037095e13cc039928f013d075e0eb87c4a6ab1c7c38d5353803202029a8c879080d4d3e196875d06f14b8603492e0a69b1d943e2534b86121f129a4c6430f894d1e20780e6a68b0c2438d878707394d0e195820d25a94d063919168a32b08348ca533fa34e48ea99ec72f01cd4cee39187c4a67304740b4533780ba11ea99ac03900e14bce104806925e5086610c809f105b1fdc4165333809e0202998c44f08fd4cbe01b81b324954cb63f383daa657112424b5329875a4c9e1d2878aa32b0ce48ca53218a724c82992c81304e54c8e38e871aa5534aa42a753218b9e127298fd30325954c76432883e8fb3469c3ec531b8ec21f12284c10503b214240575319889211ea98bc03108f94c4644c88070fd222449885315896601e2989c24704cd4c4603a8007090d4c3e2da8156a5672264959530d8b3a11fa985d30700f14c263f68074a60f1fa491c826c90930ee4424530591021f02981c83f260321941de48b9a596204c91d477d91721df297fc8bb0c214bf6406923aa5f703fc04052db879210a421352d18fda01e2966c1e7036200e492551af889211fa422c2ed063602248d7800510894afe3908312a5730224174823f10891fe601f80ef026f06dc04e87f91016046409b52b78c7e08e2227c44f089a1e2a956c30d0f894a8e038922d24754a4e19c8426808b011411f82cf04b620dc4245223863a488a92fc31d051e03bc02082f5235d495691287f100e149264518908a483118c2c85233852a09b21dcd26f25950ec61d887830771488e07c9232908b0c6c42251af810a49528d5c063244546960319248a2ff01b48d2517581e64b3289ac31d235d1f4603287d0925307a49204927828e45d2166c0890599249619292be9247149c92f491f821a45fa0aac1e902a9246603692d0922f01b496d491183d24ab2485c1e9252523f629092b691eb021495c48f1896646aa03ac05f00e901c602f807080ef017c03b407380be01ca35fc78f0d7d09b6031826c8143021405042cf81120b3a0ccc0870331066e043819a89130194244409d810a0272265c08b0995121e0328486891b0194246448b80ca122a138c06304e109be031826e84e7018c139415780c2055a0acc06102b1056e030815a8993022c264409f810a027a475c54909e9165e3c885968b2b1e442ca45938f22164a168c08905a1133604584cc8b231e442c848e787f244d2360c78f0d811aee3c786ba8d7b1e3c35e48dd9222239a46bc91111b9213648f884c9047247c41147d592161f52431c90b10c520de48588369017242c4054899922e4a8a441c91711312206441888090e3220c43848539106214a414c8831051235646b88d49187235c46148b991ae22e2459c8d71165228e46b88a2912f235c44b482791ae209a474c8fd11e1239647e88e8914323f4450489591fa225246fc8fd11bd1f7e49487de919724a447548c99252239243dc87b1195219e4648866918f23d4463486591ea2192418c8f5106120d648c88348f83249c3e04909924a1f02483c9230f811df6484877c9203241c3be47df92021df200ac7df00291f6e3ed80148fb31f6400a47d58faa0052925c0f300be492a97cc3d703e20c8c20052f786621cb420882e4a597018c965523b8236018491d51df8c8a477a940c06b2501470604891c0a37b02448de51bf812246fa8bcc05d22f145ae036916aa2df042c8b75183821e460a270c09309c102d604680b481630234058514d80d64532141c06b0505138e04984e289cf024c273428b80d60a2a143c06b050d0a160358284851301ac14442e581220b9216ec09105b90b7e04882de85c30244170515d81224572171c09105c51266036849882d301a40b440af811a02ba056c08d015902ce04680b2a297023c8a541a7811e069a0d2c08f034906ae04781aa893701b424d449d80da127224bc06d092d1ede3ce87b6a33311448cc52f58216495a8a0c06b22814bce19c9272908b2114167524ba49601c2978c6b500654bbe38f87c490a323f442852ed8e4e0c42975c31f01f210bc1a55245823607bc18e8063052a4912946c1f100c64a320cbc11b00c2065a974c6990ad1127e036849ea53b0a5c94e52e7a49a21d294bc10f0acd21e64648878a43f0c9403181f1252e20f490f4f47852a3d1a41ec83d121621d27a3c2991e8d227e43d889ea5cb0a545b34155822e0552971c02f003611fa040c067010145ee027917aa5c307f407352df8a7a4b0296ec24304cd457e0b185da908f211c16848038122457a307c60f22c109d603182748193200c06452db82224b6629680e6a5af15bc8b052d582224b4e29780e69c2b16d470a52af802a4abc3fc52d1856a0202967c8870fd1222640c8888a35f017c8d75285a50a086a03cc05f00f14b3602f829900e200141365249a4920322965c321243d4b26340821aa58f0444962489b9232226a962c091064e039a272c09309c91ff614c805f01921ff448b87e900ea001491152c386d6039a445c05f2585200606487fd1002245c48587e911164b0e0398007090d13a604984e8a58301ac19480e6a57f07c404392bd8236057295dc0d306f94ae601b80a0a35f0a5c1a991af243d4ad628f805f088e) (ReplayFast.packedGroup 6 0x85484254a38afe19b43194feb811a023c7d9cfb31fd53fce27885948b8b035401381691fe6528c06b84270b8a16fc3e754a3a1b624cc4c78ff302de52aca51817307ee064421d83ff294d52ae1c0839ca94f0f74438878d0f81528e01380d502d252ac4d34ff381aa009c0b494ab1fe6269a7d9d4a31ff206dc7d94ff381aa009c0b494a7280e436c4c780d71fe6109c9ac80d5019608e4a5f4ff381aa009c0b48ff3207308d4a5b4feb9fd640e27f9c42901aa009c0b494a7280e436c4c7808d011e530c0b889330322267ca598ff31f4e3c0c09a80eb209b41341de807110ce1fc2826c0d70052023c146829905064132a61d4a7298552fe49994b30322023404794bf1fe5530e0c483a1298345ec21f54bfa08606ec7d354a781aa009c0b494ab21b6263c0b594b7134e052ca5354bd8bea265aa53c13129661e34499899f07ee529aa5dc19110d152e648687b2a96f198c34e54b18ad2145aa55c093011e15fc3185103806e01cc94788f4a1b7263c01380d502d252aca58910321b6035406b808d011e109ca57c227295d52d6113843aa207023404787c303be05ac0f050db812647740488143073a1f14a5a87870c8e18ec38d80930122023c4cf89ab1336269c4db85f10986436c88183d720d152d6046808f0c8208a40ef54b3935617c44cf54b1804e0354a5581690f3e26faa57c14303b552b63f28592a9570234047816f02e6076aa54c1bb03623e92a53c57127e74fcc49054a5a83e16427f5cfeb03763e72a51c1b103663e12a50c32f04960a12a4fd22d244d527615192dca9370ca412182a30509526602b80b097672f045d9846517454cb6163932c84a30944129878aa92f022418d8804a92b090c1538284a927138c2748639286d5246045852711314d861499360a91f051c1d0548d8cfa195aa45c10d291307fc0735487821a080407354858a761272a41c32705fe520612282dca8ff51fc7a78299216951fe14a82a11e7551d60349474a7eb15fc9fa547d8d521afaa3dc05d266151e6a3480e7011e0fba513d47913da119c513547988d2118c504547789de13b47c353a3a746121aa3ac06d0bad51ce08781011f194ec629084a92762122aa38c4a9091551be30684c8a8db1ba4145546b8656109aa34c0910662039aa33c63b03c1519608b811b1ef1518e095920ca8c30bb41209288a8bf0174019545d8d621eac3c5483d907a101aa2dc3670e4e029c18942cf863608fc17482cea8b303940699457850a00740405455840604940b454538b7a14e424e542d8a6650b2927c1e9249e056aa28c20507ce0cc4213544f87ce46faa26c30b06ff040c058437786fe03441bb544b8c8e02ac0f15449a89210faa15c2350c7a50aaa24d3430d45511e57083fb1a0547a62f191e8a88b237ca21c6a70d7951062b785e30b2550fe46488d8a87b050c1ce543b8f060e72a1cc63d0f8950de2bf862ca86b047c0d254339046233aa18c7c110e20f7aa17c71d0f8950b62288498a8571a8c34e843f268610eaa14c6bb11ae23ba240c257073511e623c801f0901509e2a59425920e508e3f18754a8430414058541f916624223cfc79f0f75507631b85790b3d506e12b83a0a8330e241f75417915a236c35d87770b2150562bc85a2a8270e241cf54118f5a177aa07c7ad076950362bb85a0a817455c17d5409920e23a438654078aee167aa02c387073d500e3d681650769500616c83eea7ff08bc21d53fd8c72135c31553fb8c764fd29fcc4d30c554fde4678684a7eb068431653f3915e164a9f8c36f087d4fbe41487c0a7db09849ae53eb9196246a9f4c5f10b261644098845d03c6146c107853f0d114f9e2bc862aa7cb18d43e252c386b24b0a9f1c1ff0466039a9f0c73b0e72039c10f85610d3d08b639d80e6843f08b410f80e6a7bf053c1cf53dd868e0be29edc3390e954f660a5859e8e1f1c3c3e253d786d210fa9eac8a111814f4e1c483e8a7a3091416f53cf829e0e829e6c90f11dd4f2e2a484f6a7930fec9e3c21503814f1639087c4a78714dc3a553c18ae2185a9dfc063111e498c9129265001609ba9dec08d0202039a9ddc6390c61240636588e5120120b610b882d01394ee602b80ae88130f5c20453b789ca13a4225918aa76b03dc07580f51fad4ece24493b1a59e01d29d7c0610b6a248c8d48156a75b00fc03080ed275a055440687f4a75b06ec04e53ab863e10bc20053a9863e10bc402887908014e9e32081e2a74b00f4252848927474b3c03953a1a74243ac25890e0a743129425590e4a73f012c057539d865a1d7c298874a8cd719ac9cdc57f0c554e66101812503494e5e3938518a72b18948a55235856248d29c9c37506f61d7415e539186564cec1bc538f82560e240d25365821201449b2538d83ea489a9c5c57f0c6a196c315538982d216fc0c45387823e07ec0e381a4a70b099c1c5839c814303c402184f301414e0e0d281a9025a18aa9c0c37901ca159a986c05b26194dfe2d58156a5e3169c32b511f8d6e4bc288ed11f0a4614a488e511fa252148488f537d8dbe1b943c5537b8d721e2a9bcc6450f894dde195837aa6eb198c34d537388aa114c3c553718a0e1f129b7c891090d211e044832307ae211a9b6d28d102609b29b5c291047a09b29b4c44f08f54d9e148931ea6cb0ad40405363906a096a9b0c23d04b5))) (q (ReplayFast.packedGroup 6 0x4b5e1fe92d6a95f135c28c54298d4e1aec27a932f9146238296bc09b2493241c45084faa18b1aa4a148706a15b1aa446c88cb0e0d23ae92488eaa0ab1aac38350538c0650727fac057016926fe09883a0929f0cec3a8460f8106183ca6489338f361bec3dc460f8106532437c89bf129e26cc7fa898f0c1e24cc4d749a791ae23e2499c9a707ee52bc49949a78f1a0a448cd94428c1f035c01482830f1a263c0498091011e42b482790c507b20f444d786a70c1e269ca189085133e4b5c4d1501191ae1af27d3c08d01220d847cac261061d020e041898e9d7b0e844bac177087d24ae31f92ee8fcf17848c247db8262164a1e0c63907811f66353878f22c11e7e0f3932e8ec3023404786452999131e3ad8568898b15248f943c181b2032c049808d0056006423f85130a321d842b442c588c6529204bc1310739020e04b84290126023c4df897507ea13144d584c7134e50c44cf8791121222cc8e889a30106510432581310c6604ce3c4839c81070fd43c88909116624ac049808d0106023c2f1856f23da083c2c88593008e04c40ed8933026606ec0d88faf1f460f04162844510ce1f6a263c08d011e131c4999055098e24cc4d5897507ea0234047899f0f2247444d1879f03c204c4a0f94408f3f26ac4d1864d0c16036406a8679133e032c01580190c8e266c4cb856508f615142319114898f06448e889ab0c1625d41fa80d901aa023c33c89a3251619344618ebd1211131604b81c3137d12fe300918483871e6c0e0c6070f7505562fd879e812f084c4ba8fa7295e24cc4d5809702aa3fa44d34155933e24ac1fa878d011a020c048808f03221f0448d88291176232c9e084c51336026c25f8f9b1f2a070c0e082c5026a04cc3ec8154898b06441fa863f299626dc16387e701331de43844097a862269c0c8863d12560fd43c68093011a020c048808f0f8220a442988710f8a5374a6f89b7058e3e6c1f0905320220f7c17b809701320e141c184c5098e0c7c0fa87d2a9bf0fd438f89af1336467c2328996a9bb06441fa825707360e841c081310fce0bc40e154db8aee198ca6cc7a50bb1535e1b7920aa9a308d421d54cb8126023401580190e3e532aa5ec4690d7552ce12b919ea94f22cc2c84fa792ea3e9c33d83f50f1a02340478933297a52cc4cf89091166089c0ef81db0c7604c4a5354bd811a023c82ac645044e077a7d3c97507ea1e34048808f29a2267c48d94311176269c0c8928b134652f42fc8fa720aa0b1c4db4fa7811a023c2fc8fa70136266ca6ac64325dd53464ba85f129a222cca6a87730b2226bc2338996a9ab17c4a69c3f523f553461fa878d1211533e32586329fd318d47f454af811a023ca5754cd828a07829ecc5770bf24f62a65c47f0a315326046809106d2264aa62c08d011e5312a63c63d0bee501a7fac79513653fa6049808f0cbe18ba7d7c0911fd23ebc0d981b71fe93ebe7f4808d01223e040d88faea98b190411781dea987130c38354bf89861842a55c5710b25529e2c98571134d50c6049808f0c6e50c2a51c6a9058e130c38654318af218c29f5c1312835436e01b8070a087192c3e74ff38fde21941e34f038d9a1e2a109c213004e03540b491d1137d3aee48387e30e9d1f9e048808f07c23aec3f349938e4a0c4a437c2c707c21c242e2c8e910dd084e86d898f004e03540b485c5042624cc7818ff31326064484289a693270354013816912660ffc3c680d701960234048808f0f4a4d643e785bf27d60dec11c89930c8652cc82c90551f4e410c176842f12ed264e4d583f71326266a7d2c09b1f49264e4dd897513260d1c2a49424a7d70fdc1ff878d08720cec47d89baa0d3241c81ac8df0d7523ee47d89069fe73c0c4c790db042624cc1ff8ff3206a10e282bc259288540d606a802702d2024404790850e5a1d744ba89b7134e0b1c0c890569fd30234048808f1f3640d40dd8fe89fe73c0c4c780d5004e05a486d821312660ffc065908526b21cb44d38239135606447f9503f91d21c227f9c091011e25d44c989b7042a0b1c81a4f03811a17143e1809106263fcc78180d5004e05a44c790db042624cc1ff80cb0f4a42149ac87cf0e5a269c11c85bf0ebe1d740c889b7135640fc04784c31336190ca59906ea07f024c0479069207e1a0c8334ff3931e436c2e2893307ee1e3448388df0fc63fcc3e18091011a0c5412b831306761d445418a93209b1aa435e4ff38b8a084c1ff87c30122023418a831301ae032c7f9826106f93fce3e18091011a0c54189809324fa4d127ced3eb0e11084e86d821312653c0e3e1808d01220da4189498187ea4cb2109cf9d0f1a263c01380d502d20fdc8428ff302d605b40b7843f04261cb41b49430842710fc19d90850f1a528c4d3814b032210a4046808f135652cc8218f031f4e084c01b904c92c726041b08962a9470fdc33186a10a7e50944dd4ff381aa009c0b4898f295642141fb878d0f8221c47f95431934e25d44db8191058e50c2842c093011e528a7f5c26106293e764c780d501ae109c86d893307ee1e3401381690196024c48487c110e23e747f5839d04720e049c58ff387ba06444d34f9d918622cc4c785c501aa035c21390db1266264c013816901260234047813102d605bc0a5899f210a4e2c31f89a7133606442b893c11fe63e72842d4b31356) (q (ReplayFast.packedGroup 6 0x4ecaa7cc131041e05faa7bc79b0f7153d635386baa9b70a6485c54c7a72e26524b7c6f30dde25baa61c54b137152ee012801708fd4eae2548f7492df254c2a5896ea74b15bc2c85189830e06140a19188a72f1e84746532d88864e92993c991069226e2984c06d00d215dc2ed4d579aae4612920c2751026055a918c0df019a15a43918564a45f1e843dc4f4f851e3d3a8e4c63b0f89470e8e48590a35b095ca214e8d80d601a47464d578f3601ac03486050bfe1ee46a98d569d6301ac75882a1053e425a758c06b00ce3cb414d8f1a9d2301b4033829505323d126abcd571d1b0e1c1db4e2ba9ba4fda3bec7990efa16da6b9c56f0b6e1a1445b88cc9aaf019c0128017132a26844ce8d571ae612144d886f3129a26b423f829908ce3d6a6b9c99d132a01b40128017135a11fc6b94e1b890a35ce23391069aaf2654036806b00ce009400b90bf1e6a129423f90ba9aa7037c06684c69a8b01ac03484170761222e3f7888d0952222a687c1eb2755337618e91aa8fa31f441374cb985ca0e3c1f54a918c76078a546c4430946121a535d309115129a600f8025005600c48a285a088e3147c27684c908e2221444e4a65a342126252bc44b09c128a60f5842d2461279e08c81b703311896312920c93cb093c14149cf815a45a405849bb8c1a066a438c1ef0236055a434c06103ee2012335c581098311643c544bd864209d2162c1f502ad063e31c84d10cd504d63ca87930f1a295c9ac8663067204d40c784bd1c2e13046a989d1139e320c69b8747084a039c69185f310e20b144348d2a858b1dcc162487193a2273c0738d0f07f2452460a821f01461a7c1c395030aba15fc9c58e7d0f15130652b878d0f2a4d6409a8663031e12f419c841d084233d44dd89b9192e1d1c07384c107f20fec6008ad70146087c91744c194ae1e343ca9359026a198c0c784bd083a0ce44dd8421137233d43a380e7098232e4434c55d04661a7a260d1c30ee253fc48d88cb29ed12f631f86410c6a12f420e91c315ae325c65c8cdd07f653fa25ecd531a5635148a4873d29fe355a0c7d4e50822320a09aca5726b20f2409a83f7031e190456b84172291063e09a83f707e621c41fa83c914ae198c9ac8795097a063c8c38c26831f0ce4a72841b19ea26e43a3818e897b04d41f98a5726b212f465c84171ae512f652b9359026a0fcc70b84c10f2a1dcc3b884bd11de22bc43485f3248121c64f394c5128d21a665584171ad9130666484171b0512f633194f513ca5394a6191c2826b0f2452b93590672198c3ca8869026a470c21284c1151a2a2c758874310e212f45a2487194ae4d643ca84c110d23a341ff87750f1a52ea260ca5726b21e5409a91c3084a21a41e483ff0eea1e3439e8e91098252ec5a444c1a6b20ce43a3873d15222a4c33184bd8c82087ca83869e826b21a41e48a5726b20ce433187950f1a04d467a89bb137233743a394ff197218fc0c781ff2359063e31f842701ce063611b855d0d3d04d64348a5726b20ce41ff87950eea1dcc3b8878d084a4c9c31e863f0c82541451494f91c561d1c9968a6514d629a470d80e701d21f0448d890910e2232c45983db07ba1c1c16582c9031a063c26084bd24ca1f5423581350b294cb631f864129f21dd4a5d4e2b9d1a53fc715532794ae198c9938531298d4c9e3c98a571c2e4d643ba878d07fe4cb438188690672198c3a5932729b60064015808d130e29aca7f8a2b08fe4e5aa6dca5726b2198c19c8869084a536ca8495010d35542652b935906721e3451480e70cc6043ca80869c945328a4a7f8a66aa0f039c10f81052a05541672094ff1c21540e0ef93a7023e4832a80c5fd14ad53e659a94ff163d536ea63855d01ce17f4a3a54c78bfa1a6a993c4e923621ac42c093270bbd21a652b935907fe198c3ba878d0c6a50dc0c58868a38733d439e8cf89cfb14dc389845909c5385e2fb94c7296e05aca6d4a578f2a1e5c3c98cd51cfa295c732865f0f9e53941ff841d0e7a363c69f8e8107e6385a2e2c7750ee218b4315818b09720f742e287069c2f18d43c687750ee21f0448d887111960f74383818b097218ba52bc7950f2e39f466a878d29f2363c8e183ff0846109420e8d3f07e6295c52a87470e7a385c07354fd843e539a70bce810eea1dc49968c5729fe385c39394fca9ff1dc426194fb920e23a438351c38f2e1dc43b987930eea1e54a7c8d8f1cfa295c52a8cd50f1a1f3c32586690cce1d2439e80e7238634fc1c78e810c16295c52a83e907d60b0c0c594fb1c2e453c38588c191d22302a7dc0e70aba53fc16f80a70e4e53eaa7fc27f0765470e74083f322ce385ca7e872718ae470c43754fd8aba3a0430591c310de315c05394fba76e46428e1c18b0322470c59854f999aa39f420b94e50cd21d243338a5714aa039c11b843a93cb53d49ac833913ca36944f38c970e8e1cf4212841d01ce36a468787070e12130c25c82c71ae6309c31f855d014e1c9c28b54f5a6b253dc20b8da51b261cf49c594f51b5153de67a8cdd0e7a4e2c67c94f589721c1a0c0c06900ce08d40c054f380d60a1401480e6a9e315dca77c7ad0f1553b623394eb8d521aeaa74c1650f5a538aa73c6410d3d53963d384170f9d538e2bf862b285a177aa70c4650d75537e0ff9468a9bb17bca66c467282d163e3bb858f0d7d) (ReplayFast.packedGroup 6 0x1e0c3dc41a18c760682b0bc56f0b25130622b84c0ac2b1ee43778df4ac271bd43dc561188d241a63549068ac1f1bbc3dc560d91ae557ab05c7ab2af1502e04d940a89f3026c48488a309f1582602a80aeac0f0cec18855a18be211a4ad091feac0b20a4440821507f60fbc1f4818b07fe4f1c219809506760c4ab01c8b30b2d58062c381a30c5950a62a29428abff14ac27155fd883a1e9c3e755fb8bce17cc6ec55f9a83e165aafbc56f27e557d674d85e31cf157ce10a8545123957c623493a4abdf0e3ca2e55ed88a214cc27155eb842a3912af4c57322c1579e354926aabcb1aa4a7d55e38f4a1e2aaf0c52b0d35577e32691ecabbb235ca3e456b8d0e15ac3d955db91de235ca7555d9a70e1a72aebc5f50bda39b29fbc8bd27ed57561b08316aba7160401955d1843a039aae7c7710f654fa6323890d122a22b446a93e8aaff1ea42ea54098b2a1dbe45988e08edb50243b6876f0e1a230430b54099236502445d957eab9b17c42f98deeab9717c42f98df0ab930ed4ae3c203024a069aae2c10f0ad1570e2fe85d4a79b4f3482a55c18a7e1d3a0e2d3ef038956fe3539068ab7b152c48e55bb91da56e647b874eab6f1aaca0455b58a961d3aad9c17d087d56c62f091eeab5f04441be55ad844210eaad5c3252a8d56a62f585f51b81569e01983972b4b160c3c555a3875205fa0b3c58302ce5042ad0d4171219567e02e847e919b22ec466559d8be2165aab3d567030d566e9628438ab33008c06e82e4a60b4c14219559788ce46daacac5e10f75564e2f28e04ab2317bc2f18dd8a49f0184927558f842a24729e6d3cd23fd404680888eeab1b17bc2f88dfaab1717bc2f88e04aadf1e3cab741bf842a06faac4c5e91c71561e1b48438a86708543449433037d3fe6125832f05c93fde7fb842b1ff156163cd87ceab0717bc2f885e31bb955be3549408aa071904a81538984164e22423c1f1108d5546252956e843303b410c488b81ee222a1e0d4310781551e14c884088e31114238542988ca50a2437c3f510dd5236291948ca76303dc9d8553783ee4eba204c32308114db6192936c908b03bc422529d863a4a7289ac0f52269546629f9518a3fb0fdc8fe550d8e4254da09cc1190271542ea85950c937707cc4dd54af8c7252ba9bfc1f726fd4d8601d9360a9170caca4550398bfa40e291ac11124694d5e0789356859b0c8c166492380ca248aa9ec05d2aa154d628f9546aa470ca4a9e54cb840e548aa36c63f29954fd619b946ca72b18ec9fa49198212246247ac0eb11e9189610386248da31b44a9a52fb80964bea8e0c207272914260298508a2bb1c548e050d9865e4572869d0d921a6129479f558189ca138c2bc844b0b4555fe3bb861683430684316878907dd55f619980e6aaf7152434254e7845e539a8abd15705f155e61c783b2aaef0cec21f51cd8de64732abac8f70ea155ce194828890032004000800d274555c61218286aadf110c01e829900ee1fa444392390912031c1395255a4aa09caab6d22d00e555ae3c483b6aad30e241f552138546484aab3d3390311559617492eaa76714dc19987170e951f469d987d0897b090425e55638f4a15fc33685d4aac319b4a1b5447a88e0fcc1fb8af295eb0fcc1fb8af4aabf11a4a3e555d8c7a167aa8cc4a92a31556e084837caa130fbc17f91b491e354047b888f11ee55406a849500aab311a42338ba08c4b04b43125557818e031413695559026056aaa9c23d064a09b29cfc0ff273d554615882ff2a9f0914133554d8af218b2aa5c6b300655526224916aaa8f111427684c8905b030c05c81b305e2010441655458daa4d7a8dec24b2379550e0968629241955063d285d4aa7f03cc038553d85561b5c144553b812601a41d783a7049e1e2c22c8032aa73090c145553785b20c42a9ac77f0f0a0aac127953386520a12a98c057015954be00f8496aa5b54b451a85eb145d54b62f885e7149954ae32381e2aa2f01a4a8b84a5095240a2a94c6430b45549e2b88590aa4b233c3444219807e0862147c23d051d247648e8688aa47189c0d355218d2a1f12a4bd2891096525aa8fd1a9091954762c4878aaa3707dc9875519a21612bc89152b781b6033432392b68efb15bc3be4139807e06dc09c480b9016206a10cc1bb04313c3e7878f1509423c42a8bc06900ce3bb4a8ac4a11de1544e3f287b2aa231e243c185deaa1f03d414b831d113205743f4800300e1543688584b12249542e25284ab2231542625584a92259541e12091aaa4870c84921530785264c1a42bc83510ad54167b384a31ec13da639287c4851f0a3c66e4a399ed213c476a4a1f944e287c2328a38a10f421c2549088aa03448c2599124a9ff223493191a724ca00240ab4f4f9e9e3ceaa6dc7630e01531e1928840a80f190ca03503d801a12327d0cfa1207a06dc7db4fa1837606c47d05309901a489a95ec325249d3b6e0f792bc9db31e949844d579aae3b6c76181b31db1355e6ab8ec9036e3bd26abc1bb03623b1a4b4d4c729ee355c4b486f5272e530ea6189a892d346143028969230a17fc30294c729ee355c036806b00ce009400b9397135226744d0854b13721bbc4d889ad08fe121423391c3a9b63d5a4b7c6a70ef925a6a6394f7230a17846ab896112b217fc4b7896512ba25a4233856f238616da9d9c013000a)))) (q (q (ReplayFast.packedGroup 6 0x3d9a812d0250b6a43b2bc9c33705095e4686f910507ae41babc7c1c9039a0622a87c0632a1d5e362a286889cc715bc731578b833a08740ee57898f5a160c1c9878a83c3078c0f0821d24195e1e0b296290bae160424c578582860e82b57d6af19955ab6b568d6f1b0a17bc6ce56adad5a17cc2f88d64af0708a4350480180ca2002bc0c7212391048609081230f15574611295d0aeff1e448f9577d8c7618aabbdc241108d4d1e2a29346aef3028c0ef5777843e039c0519502aeeb161c316534788c617bc889440d881a4d1abb9c58509c546468c893b7099e465aafdd5fb1b9617b471c57719abe17b46bb576f8a021f12814c46720d1409e9e893d29ddb40a477684a9204d5db635494e0aed751540ee57698c821f12bb3d19b28f95d963c187baaec7112424d57618ab21584a3c575f8d521c1a70cc4c31c3139962b8856f1cc95d763cb91faaeb75d0c1cd4d878ae215bc6c3575788d25d5abacc6412e6b17f411494b6ae2b5cd4a9356d9adb2246a17ed71505f95d5e2338dbeaeab11a42338db2a7c319049f05753883e0ccc1f4455d8aba155407348c19182453a8f2c24523c95d4638388c10c295d3e3d4878b2a971ac4aa546b38d6600ca3edc2570ae21f6c1cf574d88ea168aba5c05d08fa5d260188266ae8f17ac2f88c46ae8b192c8f6574384ba098c019571782f25c5a900c7ad2401595e2c086b12cad5d0623496032abd5c662c0945cad735c6447355e791765af23fac8830fe90bceb5c88d885df1e3c17787e11236579c47b88cb0ea20ba4b8d42ef85e623dc46d88ed209a0bbcb8d55dbabb65c6aa4bc31b292d1c261618708ac1b1e3cb06573f8ade5bd28adc7b322b64132b9ec90d2e77236c456904d2e4a164ab40c73b06be5a04073573988d2119c6de57378bc222cca93573188d25cc2b9ac76f28f94f569ea84f4a5ff4bfc46c573388d215bca53955eae63119c6da515182ca4544b14572fab0a5c4433c572d815254aab95c4690bc6560a715c5ef1c55225e44b88e0ae53178caf8572788ce5292b92c1312e47095c1cf572180b24b72b8fc549123940461a4875085e71aa43a882eb05e64044b8d56e7868e10ccb73970511cd5c763c79068ae371aa43845719ae2a4132b8bc16b0bb55c5642988e2ae27269c3aa4e2b8a9638aaadcc54b29ba56e281fc9070d5240fab88c53d2b09134633884d10c5d5c3e29b84c109d15c364608706adbb15c4b6e570b883e0ccc9e957098b2a1dbca75570788d253aab06d60d12415c1612b91a2ae0717bcb26570188d2560ab7fc8bb11b15bf69b9849eadf71e3caf356f988d2549cb7bc76f0d815bd62349650ade704c42f08592a21f118c889910f09de3f72b78c33713c95bbe25c9054addb121489256eb848a468ab74c8ff0d095b9e1ff82c327a55b962c095e2adc716043c556e192425b7e45796dd812e164a47dc34711f55b6e09891f0a2c7458cb5e56d99176184ab5cc8bb2d715a162a49684adaf47446ed48ff91aa23fab6ac5490a8a3732b69c64b07fe5612b68d6bb00ae0782b67c3470ea15b361a38343172d5b2e12b82fcad9314d427156c78f2e544c8db56c588c646dab61c57f2cfd5b0629f864b0d095a3e122968ead7f1e94b4556bd8ae2184ab5dc1dd03c2040405856b98ae2453ab5bc77329494e563369394ad6b0fe449056b38f2a3312b58c34305ed5abe67485ef19595ab66bd85f51abd5aa666085f3194556a61a39424a963023404980cb01b252c2ac1c56f294939c60338069030d38ce71995832b525aa2719ce332d5a39c2719ce331c9a17b46e256ad8bce17cc6e956ab80d2019c0c24e719be6179473856a99c7a17a46e756a780ce01ac15f56718c8a051430296710b3d477e322814523be52640f053f7a51619349fb56a58a6e1392b51c6ab0e115a861c4814f073944a62619128ad3f51540bf569d87d60fb40488396ad37023c04883ecad33034c33c4397872a0e5c0195697811e02340f056958f2e3232b49c41108755a4628c81050ad15a3e19382dead1b1e5c666568b88221f3ab44c91b1176453ab43c7890f0210741da513f8c9a4fdc89f56858a8a30eab41c4c31c5944a62a29128ad0308ac21e567f8dda59f629d8496a37b0e3c8de567b8de61ef2b3cc38f083a0faab3bc38f083a0fa2b3ac38f083a1e9c8de567382f210eab38c781240d59be22584e6acdb1784a0e566b8bd617d46ec56698102061a8ded1bd07d11ace3d586b30f15597e3ca965eaccf0fbc1f5833105bd59962fc85d4acc719140a285a2acc31514342565f8bea1af4b2ed15b0f65596e3919348a857180ca1553c781364f1ab2cc4651add595e3d4878aacab18dc2bc805d00b2168ab29c38f07e15946a5394eaac9f15bcb26c46729da529ea5388e0ac931904b24564b8ae215bc7335649834e0fbab23c5e12949591623484671b75590e23494a4ac8317bc2338590ac7314acb1c563f8ae25292b1ec469282d582e13e960aac770fe448456398ab61392b1bc5f119c1588631f9620ac6b16d47c85603ac062382b19c01d250158c63c087ceac5f0dbc21c562d8f560eda314c6290f1552963c894a4ac5715fcb14c7ad02ca1762b13c55b0d3d58961af843eac471e84b0956218ab61a6a1aec37106ba039a8ded1bd2af1587e10a93c705da10cab0ec6f529ed586e02a80b4ac33) (q (ReplayFast.packedGroup 6 0xffc8214a5d81ea01d2526c71709c528d6113814502fd280e03580690761277e0c8928a93531c0c3a5497f894a445a4b0c5f524f647fa4a0d81b14ee607c5398795135229340368069306e25043c485db0bc217e4c148a03146a2434456983314ba549c2338a6e9283606c53b89df12c2607c539878d136e0e6ca1e8a6f12fe095c4a0944307fa466ac1bc9a90f4a2932c19c7a500da01a42bf9832b06b1eb474658338cda177ac18c7e3129d26a64d4981f14e560be3d38e8c935326a4c0d8a7726ba095c53786a70d7a237c4898a030bda47fac16c3810fbd60ae0bf814b0c1160a6c0d87b314ed609e2b794ada95a1ecac12c5b51115608eb8d825705860c42c10c63b015d607e4d487ab1d19277e4ef8d45135160762b784672e11277e4ef83bb14ee606e9cb89a8ac73169ca968a470bc629da9dbc4e50e4658e49db58198666094465c58178dd25e4a0dfc3fb037d10260f88408af87192cbe144d18c721342a57c71f295d5dd631a9774833f18ec0cf4e178c7a385ac0ac7a1038153fe3c791eca57b018c95e53a983d64ea29c9c32d27254d1617f93448a2b0184a7f45138a2a1f0c28953a3895e00f40394911907e1fbc038800504dd222e44584a9234e244400880032745604e0438edab01f013c8f557f98f1e1f821abc36706ae039ab76c6352ff15b1e02d9368a2630ce4ac249b784c20e6a3f2c5fd296d1a36b63868d136e26d489896170fca32a2b0bd35908361064298981301cd1f9689881c319f65b1c66987970bda585c3018cc72dda603c2aa8cb70f661f94b6256ed8bda1e5c34689b7136a5bb420d84190f6615744868cb7115a5b12c07c68d136e26d4c0797fd3027044421f580fa73a10dab0bc1c319f6334c2f687970d1a44c4b498c812d8e26dc4da980f2c2e10eac07c68d0cce1a7432091fb07ee2b52b76c7a30f9e10dc3a4866925a9585e20d97fd0216559a898cc95038633ecb63853f07762de4b7685e10c0617f46638ca919a61e5cb0b87b319f2244c399855b112a33cc65b846322615bb60e18cfb2d8e1a3465496ed296e18d431e86410c7e336c6638ad5196e15c42f9846307f65292b76cca90a7e334c2f6961719f21ccc3ad8cf3290a5bb2b0bc7970bda1ecc4868913115a1f8c8a18bff04c20e84098814b2c2e331a23dc05b08f55fce0b4838d07395b1eb6381c319f55b1eb63935919a61a34c0986a30c6a18f466d8cc72fe615cc654935919a61e5cc075813ad8e4d6466987970bc2180c6638ca90ade603ea5c868d115a603c34f865f19b6549c2338cecb01f18fc2c88463196d5b1e34687cd0d3e1a8431e863f1952178430385fd198e32dc67d8cd308c65b1ac01c10f24e51a36c01980f0f9e07fc19c8235084e1a344db89b50466039c298869b302305e48f0580fb00626dc4da8667301e325411b97feb01f603c67d878d0cc6334c32f8cdb0ae6199c33489b7136a08a41198ad501ce0fecc08818b0322320420f9568b023336c32596d8b01f1a44c0187bab01b0644640580b84ae1b02c04c2372ff9601e301955cb0071e043c987a50f3633ec3d18cf33006243446d87830736095ca218cecb0071ecc2f097f302965572c00c3f9068e10ca9f1c3f70fc108b639c822c8d1b08d431e8cc70f22190456a868d041e32541fd980330020ffc0ff842727c61ce467c87c1110210cc1a3834917fe2de4c02c26123456006346863d198e190456a8c9507f660029f1c68d0c7a331c11a864115aa32541fd9803136e26d49f15803867260069ac87cf2b0a334c3c98cfb0bce47eabffd7fd0f9e10ec21c9487865a521abfec41b0832039abfdc419065a49dabfcc65f0d3d5fde1ad8436afeb085434357f3998e179c66957f1ab9a372c2fa8e48afdf0cb41bc57ed811a024c28c57eb811e024c31857e9aa163dcabcbd7972f495f9e0af83b681ff03fc05857e582fa078abead7d51b095a7eb4f81da84ab09dc12a57e390321faa373c6e70f155f8611793a6afbf1eac37656af845610fab54d6a92d5d1cde395873705c95f7626195b6afb707fc0ed4565819a037c2b257d98b02116ab71c7ad2dc50d6618a831706b20b92bebc9811d055f566b785e51b215f4e1219200af930e1ca2e42f7858e0bdabb8d7710bce17cc6b057758cb650daad2c14520a547de3ba83dca14b1ea4ad250a181265f227ecc14323ed3f4610683ea9f873f0c8668fd905e242927e1cfc305d20bd47e84fc39f860bb485056c38f025b0a0cfc19f2ee90b8619382e0a9df15fca7757d1864e0b72be7c2c707b54a460709290af9b091417157cb840a483270cce671c323a0abe4c44b00655e9ebd38d1b0be634babd3c5f12f4d5f1e08b8156af8b0da418b57c38a4e4472be0c33105c95efe22b84e0af6301a410481292ba605a28acc79122b15aa6b5485f52f61503e0b29201281e5ef619a8284af7714e424c57b98b6a3b6abdbd20d03b95ed61c394eea1d33d2487184a521d15ece0ce862caf63327465185f119595e66bcc8768af5f1eacbcb878aaf5b5e7ca1e57ab88925e7abd4c5792ef95e9e2fa8d14a757449c9d5912eaf4b1eb4ad257a38e361cc416e413f827e00cabd0cc330be230b2bcfc38b071a00cabcbc3912f2d5e7661e8c630bde3142bcdc57f2ef95e662988564af2f0e4c01957958a5e159280dd0b10b6a406a876cef30b6a) (ReplayFast.packedGroup 6 0x51949135937a4763de2a83c0892a0d637e13991a524720004c6f59358a4a14847c58f8d01264b4ac99c1711eed64c636a8f92b25f4a747bb592d90823ddac95c20f03d2079c7bb8f792a565532781c2a525b91b4e3698f029edb1e9c20e872d23793d767b68f5d0952444a7b6c4a1094a3db2c94c2c7207d649e392836531e917362e085b90f15171e2e385cd049d648ec918288b24b03cc10b5923aa720b02c90c5d30f155ece31d97b2a017648480584f11f19648627984ed1f1529ae07b8a6b0aa1647e20e8ff8b02f14ecc0b86e90062127ac8ec1e9323716b40ad510381d6440ac8cc29900f1645e27584788aa313b42a8536d847a4db2c8ac0510101644ea50949b062964460ba83b6b21f112c23f558f87f6563ac86c15d0a2a0044243509fa13e0a7c79d590b87de08141f4590984461a82b86c12b0349519e1fd83f315b947f61fc83fb15653fae25484a11ec13ebe10a91fc90df1aac0c8886e92ef0dbc1604935926a25da527c1432d2d278e046808f28cd276e4ed85e70be2293a4edca310bd628da4ecc08f012618e43179431011a00ac00c91832e1927062a48688930f15bc2f38592928f023404781db128e261c7d74935926a278c4ed89d91382273616389cc9f3702340488fea939b024c0468091011e026c7e68f9b098606444e6530587e64c12c83d3ef23f9641632594e4ae1b11fc28955e589865c3430850378f1e57927f7c9231f4e020a4c9c08d0122264a7d8cfb1036e40da7d0cfa11fdd50ee06b80d50106109aa0cc7bf02f650ec3dc535381964d4a9d7c1ef02364eba4e8d69b31d1248e048808f2831222649188891375261e4c38a93058e2742c81c57f0c6564061309784ab330c5418b9599258963fe0178585277661e431558fdacba53aac7dc72722d1543616c950d31f30c54c7bc103015d63d61308310b1e7468c8f0805905b563c61fe87e0b1df197434f58eda5f605fac75c68103da086a947d28f11e963a6a648082b1cf08d430458e5847a0a4c13844fb89f64cbc36045038a0604142958566b1c708bc34e5229a4521aeac70d35926ea52dc20c841b3005637e3f48070b1bb0a2c15b58db81ee4e8ab14c6632c5154b6a968a58b1b33954ac68e9ab1ab17ccc6a58d79bd656346e35823b04630b2c6ac5f51c89634e0828768b1a30cdc15f58cf844e0622aebcdef2bae3a82ba8c4c32ea10b6e16c82db04cd63361b18316b1970cecc1156b9858e5ae2c64c335242a0a0c126839ab18f16f48cc58c5866a2792c61c4570c4613a2090c121006563062088438b17f0e041cd560b883a582a17bc3f505ed4436a0b94b889cf1c0c26184e722194c5e00e9316b17b014c05a5797af2e00cac5dc41729ca62e621d8439290f14f4a4358b7853e0a84b8986c0a16b1e9433b87ce9fa3081c7e84f4fa16a3d3c79450b5a16a0a5c14990a6a16b427c14e90b4a03307bc0f381f3203162d60f781e71dc9215e07a831b047e00ec174829d0696215c12d58b380be03d418d80c8b1631f0c0ef5887b10a0a74c435843b086105c21b98af846208b28dcc7970c9a46e2c56c6350c82069a07fc7c30625012e02580fea8430154a1052ff8ae21aa423486bb09864bfac55d4ed0be65972a5fc573297d18a631483eeb1531d749d958a78c8a168ac52c0910666600ac51c32504e562863a5853d0f9d627e19982e487db0b0c0c583d707da34e2c4ec52d0939626ebfe87ceb1331a6c087869ca0771e443f04fb5a07606dc0d88fb4a0773e7c0dd903a9fdf3fbc7c457f7821645ac015801f01ce020420997f6b12f3fb40d98ffa9fdf3ff40d98feea08f06ec0db9046b10b00ecc425895807601cac49c29712216246015847cb11f094416e588d840a0f9c9c15009a01a12a4804588b8dae0a12c44c2ed06360d2ac43d2950695621614e8070b1071f14283934d0222159ac40c03700e561fe3cb8c9eb0fb033c0718566b0f70694c39c01b30e561e610381a4b0ef0ea421b58758112021c7cd52b99f063df495c8f80b0e700bc23e5871821210fa942c1e9250a489ac37c08906360ba490e586d84960cbc141586b82120ca41be58698a66114424f5867a5ba4efe1c38059073946ae9df8489001a004c8d5586588965b22c31c74f2a6a5d7ac30c7250621617e31a865f0c59617619b8288abc31974af0862aab371034acd93d2b0b70cec3aa5617846a198cb0b86a0b0b305940c358578c9a1a1a2a8c51f0aa15866b0c839ab0ab5e7c019813b07395f4e3d39854a81f0e1cbe9940eb0ab0e1c8f8841724fa0ed2c29c78f23f61dc49355851829e47c2c27c25726b961363c487830bb1612e0a7941ca63b1d3c4d386ba877f554c98e83beb093052c1d05847acba1b02c18c4373062244ac22c91323fd610e1108415086d610626f862ab0471aa446f88e930461af2addd5bb0e0d60fe02e90a0af3719b4bcd5577aaee509281fc78f207d5a76034969d024a00ca928c1fb011e043c928583d83f606920e6c1cd034d4ac602f92b0b077093c14358398dba45c2c1bc2a504860a0abe3c1f70b565f1ac14c5291519607e29085ad15194b4e0858067041a4b4ac0dc091065e039abcac525088e121aaa6c1252995420e085868f2f29404e841907f0b6a404aa89c6372a9949ee3cb9043aa26510251ac06900ce28d253bc3f723f529ce456889294df))) (q (ReplayFast.packedGroup 6 0x55567bb86c30b4e0904aaa83391f0965c68bf8f92aaab0c640fa955504e965be0f481eb32db3ddccb5c3a91f0965a62da994a852708fc190829304dd659e0888f8d0a3e14842918f8b1f123e4422885cf2cf948ae9158074b12b0424761803b021a3dec0888f8d01d203440f499671efe625428f85210b8e3e2c7c4828530d20a342d38071245a056ac4ac0e902123b0c0868f7b32ce3dfc0f4803b0112034c06898951f1265a4142828b051a01c449487e9064620347c2815b07460eac2d396fcb12b04347bd81091d8607a402f81111f1a03a4254888b0b6a62547c887ed075a655acb4c03101a612622e3c51f0a42148c7c58f891f22171cc34596783d20c84aa352db86360ba4c4392db2511647e2d385b5323d65960fb81ed1eee3dec0b899471d85059e19a802d0256059c3c597a50f520a2a0b3c02f005a0cd4370828b26be1f340b35963901a65841d4815b1eed65868a0995f8dae3e4a438c8711eed65762e78f908aa7148c2a9595baa8e3dfacacc70305c95fde7c58f8d01fa03ec7c18f7b26ca0ad40be8f870a2651dc7c797d5895a2e82b3dd2f526d63df2aa6c28d24ae02047be801f28b20a447bf54598dba516424c554980ce042407352cf875248ec7bb4405879210747c2842d080949569d3954ca4472264005826ca2eb0f24781c1af0349188e0f5831f1131101e9678078875b0224191926484e71c0c95c40bb82c201a428e83ad1d8602ec7c7967b04e63e2429292231f163dfc049833701cd09ce0b2851d3262127205dc3ad1d8602ec063851d02ca101c7c685210a3e3e247c5932b30d23e1c36186e927463dfc3f48299247209ca203c3ad1d8602ec063851d02ca058403491751f123c0c29485251f223e2c3478407012619e47bf87a70c460e9c19b878b01ce39f438986e10abe62828bad32b313a125c7c386c30f564dcc01e83a71efe0a6492a43ad82ea0eb2203c0c5018e14fc0b08f031f0a55247bd842d080e21d43f6926f22e95526034817328e6488c7c752c7863a0c847c192c71f013c0e294994a875b05940b895491f1a3c0c7c283a5075a5f547c4833915195f569b9916aaa930594aa4567b82ca59ec0c4810b2a923e32b3dd4732a93148428f8f891f1664c4c344f039e06517e08581889e073c0c0c452238176031c28e84ab0a4a3e2c04980e706660cb47c08f8304820a5c9854f039ef605940af816100d2031428e8f8f085a29a47c485250a523e2c7c8809301ce0cdc199832d1efe3e047c18241052a488c90f81af29963de2534d7f722d65524c4e801f14d20204bb8967b2fa91546227945e806b01acc4280711efa00d4121803d0066113c7c3435180ca147c04580fb0aa212842538f871f1e01449b28f8332aa1ffc44c882b10aa653c2a5843106a60d4414a829b05ce3dfc7818f7c8fff07a40ba8f768aa303ec032851f011615447c199550ffe4994ca6c1eb03da3e14ca5c7cd1f211546033810932963e442a881eb03ce3e147bc808f232954ce1d48f7e8aa3652c7c893651f0e042415a80fb041e111c032851f011654cc2449263115249942a883190e9a0df43e6843aaa6714fc25c93650a2651dc08482b50d86495c0408ba11efa007414895331efd652e9b2947701f6147c340854f1152498cca647ffa4c65e543ff994b1f211ffe3ff81eb32ad1ffecaa851f088e498c24486c32f2a169c07d8065011622643ff882b10aa226ccac8f7d24ae653c06880cf01a619ec21895570cf23dfc3058295099215241a95959867649bc107995908620a6c5c787cd086d656614682ad1efe554ccabc7cd1f09654e0458f9309423e1c9b28f8332aa64e47bd80fb0a4201940f6889932a5655618c831b063a3e047bf824b055a622aca9d9391ef61a040f684a11f0e3e4c9b28f8301f66542ca0c31d0a42019407e853d0a6e3e447c5808b32823dec0f6868111326546415994f8862086aca6d795329716d42d48f77329305d47c759418116148403299393282498c93281f73265651ec9c8f8301fa0a7401d80750fd2221c29e85371f223e2cbca85b50b523ddcc9ac1731f1d647e0b48f76b23b1b747c9555784860a9414240b7853602da546c529326a3e4205bd5571efe02dcca383190172030c063831b063e056c7c08f85234e092c3f798851d862a347c684a72f2a122c7c586c30e2e647c14540b7911a22448d387f3323a05640ad8f7b000602dc03899491d85651eaab8f7f328e3b0c07a84ab310a1fa4406815902b600440628486b28f651c29084a701fa121c006924f1ef665261c88f92b28f3e3454680c50a52056c7c88815066e64d443c8f85328b10ac2034a8d951a3e1c9079943855a3e4aaabc31d047a4dacaab883f108648e48d388910fd221c4c8e815902b63de47bd8011000602dc0fa81f7011e121c0388f851f2264e4761833925a63e32c0fc3911efe041c0be99151f1e3e1c18e829532863df497a8f8d303e223444791a7244a0564007826cb28708f49b595571086224454643918676041c0338483066e1b5c15694a1050a0a24a4a817d1f0200a41c88f7d061e3e3c0b882e91eee0a6c2d68b5b0bae4654a015941af2a64fec9985ad2c6558d6083806725c2039c7bb82012c6964f607b8074b2770c7c7c259398952129c761963382fa3e3aaa1c2a92c66020220ac415086a102c7bd954303d2) (q (ReplayFast.packedGroup 6 0x3dfc7c981e501c2531caa992cb01ea3df49bfcf811f0648d617f9234a6a31d7c2b452a7a45a01e2438c25105c90716293887082c307140f2952f101a4a9c7c182a91d8605849a8937f1f0a3e443f7883107e23dec079842d04361a4c33d8f8d0ebe515e07180cf0ad14a9e953930f81f203d476dcf7b01fa3b0a0b0d52f101a05840f28209040a4c3c7bb94651f12055c76d93f4a54f4a9c218842b1ef607fc7c252a7a54e21643f69522a54f0cec0b081c528ae547cab28f8924823df416086dd22823e0418d92a6aacb547ca97880d038a4c3c7c292411d8654bc43981e5078a3df2987c1e5041208141068f7728ca4c3c7c8552f8fd2548e9bf8ec32a3f650c0e2537f838a3e4c15582a71f063df4970c0f5310905860e2816124830a9c7c94161838a3df40b092e0a2e73e1c8b98f8887e307f40fd83f082c30584761803b28ae079407a80710fd221cc4068401078a3e12200c209040a0fc6c9b8f76878b03d4215831f310e100417382e907e105860e2827d03ca03f415482a502c23dec7be8f77078a205491d815b1ef2169c10294851f0a0d347c443c59f063df4a2b887910ba10947c283c51a1e55941f8cf8107924362144c49d1f110716144937f019e007404081c524823dda0e2d37f1ef607fc7c281fb1ef2515c07180e101b6035475c824d04963e041f883d72ba2088454f8b7f07f60712a6fc03b1ef9516607180cf2a5e0202a2bd45932be0a3406780e128ad51660708ec31f26657ca4a897ca6ff03849445351841608047bb932ba4823dea144c0e102c2657c14453258b5260a432b88c711194c0e3f492eb901a4e32970cf8325bf0aac7c952c9810e497294dc2ff06f14906107920f82a605fa8bbc1e524b944e69958f869db7657c2d38031093665a47c44a8d841205a24bec29f1ef920f608692e08d2703dcc7540b7851a14fc15682ab054e1b5c7618f83276a3df401d86931f1212a4290993d0fd21fbc3f8927110e6221c40688831062217405b99470a7a3dec7c881ed080710c496440b79d864ed47c183370e961c0c1678f8122824ecc7c584472f2a133430580b71eee0ea47c2842b063e100c1a583c905ce436205bc5a71f0601ac05b85b524763e3c7c88f79040e606c33c869102251a4e01d86d70a7e14ec8b886931f0e1c0c257993d0fd249c444182cf1f024ecc7c5900b0a3e11142654693866e14ec3a54443803a0a1220ac0fd1ef603ec03384150d863e4c1a88f8b088604247c1831d08624c0a221c53701260ce48ca80e71f2208142da8f79010e22e476d8f81063a62a47c14415847a03f47bd81e900ce09c441f91a72602056c91384310b6a51947c18f91011e04248ca437586ea0d347c280fd1ef607a420a8f7f088620fc8d3996902b5110e085806726d64b2c18c831d1f0214c47c18f9328d20ad420d929a882b650c19a810b01fa3dec0f49353241e02049698f87003a3e4422182850b6a1b0c20a4375869a3e1407e8f7b03d20a34148829b26a63e4c7bf8f8326ca0cd4084954301023e1c546801d08860a1436183751f1a4b4c7c885b5082b547c0ad43758da20eac1d1878b26ca3e1c2218335151a042407e8f7b26a607a4033835109423e2c244888d234e056c91384150b6a5194c3583751f22081c29a92c2869b03f47bd81e900ca0d347c6852101f61a4c7bf883d051a0a6c7c98f8302120ca4040801d311520f603280fd1ef607a429080fb0d263dfc2169301107a205443383bc907b03f47bd81e900ca056c91385b5001251947c880c9011e081c18f8f8302124b7a349c23d05220c94136883f24de469c9328009244d0d3607e8f7b085a07a41a68f7f047a0a44192883d04d90f1621682e725d60e4642c886307790d3608580fd1ef610b41ff8257280a03f4aa18f83086e0a6cca18b66816f16b405b40fd9f26041c1a68f8912fa3e1407e8f83056a0cb43ae817d06fa3e3c21483911efe0c940b88f7703ea646c9a8881487231d7436b952323de1be21a6c107069a3dfc1569459003e02021a6c10724ae3df413492411f0a0c941c8828d056a3e0caa9842b107e49bc8d3886510b20d34aa28f8108a20ba40be834b02e23e3cbfb8f771f0a054c0fa83b1078a056c2d591390d263e421c8c1070102007caa240fd87223dfc07e993f26fd25f69928f7f22ee0ad47c1897d0a6265047c65177b27e041c8bb8f8326ff607cc995177867210d48bb5325820e4c94ca18080a64b650c00e83352513657c14251cba64a056a438d42d1f150f2e9b98498869b14ec08380670122537c1998f8501ce4b8419281e5040207ec7bb8f9128ca0d3440a8879244a4dac7be83cb328a3e0a1e5c2af05fe08848e5434da6fe58ca07ec10724ae3df4146955324de216441f91a71076499c15a8f8308560c9411e80fd1f020244199834d01c607ec0fe963510e23de21a6c3330122041c03398a51f1a650407340fd820e495c7be8eb905d24a241a6834b079603f475d497d820e495c7be823d00ce07fca6f8f81064265cc14682b51f060c3c174826d107620fc93391a725120f249208f890672039cc9f808f287625f47bc816510e165ce033810703fe020400c833901cd4906033810703fe0ce4aa2853b0056039a66ec1f500c2002c932815d24de003c13a400b8012002c920428f811209041478cdd1efa0a3414b93331d85) (ReplayFast.packedGroup 6 0x3e1431192c501ce3e040478241108e3de2311c32500d23ddc0fa95468a83058407e82b51ef64d4c1a88f8b0a6a10561969548869b0d343ae8f82869b1b0c1a6841505363df220ad25701a2525414a8f7e869b65543a680fd1ef61ffc361852101ee01941a68f7d24ae0344a4a84311efe0d4c42c885524de488a1a6d95506761d3407e8f7b06a23e2c29080f700ca019c12b8415069a3e0406885350eae1c5cc6187c704a20c5c16f44158a6a024c29080f700ca0584073919506663e147c0842f30dd0d3604482e9243509c619680e684d7145424341e581fa3dec03381610a720794017801f089211447c989191f0603e4085826b03063e3c21885cf14d205a207cc01f12323e0ccaa80fd1ef603e42288f8b011611247c38453005e05847c685132016147c1388f8f0d0612b42a789eb114e229444d88990c4654d40f481e71f0a182c7bb8f792642173c0b495ef2f9509c636a945284d714e42de868f210619e48b787230c721462105d91d1efd0796c9897ba838b55147c9416183ca05847bf81c51f1a03dc13587d11d8603f47bd82711f22082c10682071eee3e147bc9465064a021c92e8541082909c60e28f8d0fa23b0c07e8f7b0d02148c07b81611efe018c0f282711eee08241018f851ef20c9404380c91062295a138c1c51f1a148c3e88ec301fa3dec07b834d1f1205847bf80e304e208147c28325124a1b0c24e942d0b4e3e2c045924e84e305847bf87d11d861ff418e8f8322f63df411e8f79038a3e3407e8f7b0d02148c1a68f8903ca038c91d8291102a205c912887b04e21b0c24e942d0b4e3e2c30686528ffb3de40439465038a3e3429180f722ed1f4613581c51f1a0d347c480e3095e3e1c7c986d522e109ae0e28f8d04d6147c7c585231f220d347c487d1318e3e3a3e8c1c51f1a09ac2918f91041a3e141058f7704023dec103946501ee1a0c20ac42d250909ae0e28f8d01ee09ac20a8f7b0fa23b0c3fe8f8504123ddc1068f910d020814a328f7902c23dfc91d9285102a10c49128f8322f63df411e829104e11ff60e28f8d01ee09ac3e88ec30ffa10547bd81611efe018c0f28325019220c44928f7704163e443408a57885a086a492c1611efe07147c680f70ffa0794192834d1f1233748d285a7051a51623fec1c51f1a03dc1a68f8902c23dfc071808b010e02fc7c58f7908a2080c1028f771f0a33742d384968fa307147c680f70fa2021c00080091ef2080c1028f771f0a55b49c647d19f2610547bd81c51f1a03dc1a68f8902c23dfc07186d522e23e1c3e8832506420c747c28f811f060834c548f912746402c34092a88fa307147c680f704d605847bf81e50ff910560e28f8d01ee05847bf81e501fa07f40ff8ec31eee56ac7c240f781ee03ec76d43f181fa3dea135c6c304d60fc47614401848a0bfc16f43f181fa3dec1a68f89038a3e340b08f7f01c6126424e942d0892114c2d38f8b0a26022ca3b81631eee4af47c28205041a3de43198f910c1a36ca135c6c3069a3e240b08f7f03ca038c1358499285a11247c58f87011600f414c92b084d705847bf832504d63e149538400869b05847bf834d1eee08247c28325038a3e340fe8f7b01f60fc476184a90a4210542a9c2990fa110560e28f8d069a3ddc0fe8f7b01f614841018f79010e07940b08f7f00c608247c28325113222941058f910d020fc476184a90a9e13ac2a9874d0192231c07186c31f26561432a86ff0c1618341468f8b2562295c01e8f8687e30d347bb8175038a3e341a68f7703fa3dec1058f910d023e3c35084a70b52058c6e9434d838a3e3429081611efe07941f88f7b01f60d342da8f91041a081c7c28f7928ca0c94964434d838a3e341f88f7b01f614841a68f85040a3de4c0981611efe0c747c1834d1f0a07147c683f11ef6148407d888b1d8605847bf917b1efa0a4420a434d838a3e341f88f7b0a4203ec4458ec3019e3e4c92b834d1ef90fc60e28f8d0a4205847bf80fd03f608040ff8ec31ef23e447c280f70b6a24920e2cf93038a3b0c07e8f7b02c23dfc9468f83063a03e41f8528d81c6033c07082b50ece0de42b4915530f90fc69468f912a3e4cfc04380091ef2080c7bb937f07e14a36946820b1eed4a361038f79041a3e140b08f7f251a4dfe409937eaa3f14a4a8f8f88a6ff05847bf81c52cf63b0a99fc1c51d864bd47be81611efe018c0f28805244a05849b58f7e87e3079491341c5838a3e1410482051eee3de499f8f93038a3e141068f91040a07fc7bd80f307e23e24a8f8f79010e05847bf806303ca1fbc94c8f7d26fe0322a8fc527098f131c7c5537f82c23dfc0708321063a4dfa1f8c1c51f0a08147bc808703fe3dec079820d1f2208247bb94651f2605847bf81e501c214a42da951b2a1e5ee48d38f8306421fbc7c09299246a3df20e2cf9302c23dfc0f280e3019e0c941f88f770406082c0fe8f791f223dec04380f3038a3e0c3b3842d2a3e20ac10d867b0ad1547e0b08f7f00c60794a4888991f1614a47c484c788a255120e2c3f11eee07f47bd80f31f2605847bf81e501c6033c14b842f038a086c33d84c6838b0fc47bb81fd1ef603cc1018f79010e082c7c881611efe0c9403181e5105620c444c89110a521b0c0e28f8887e305847bf832503ca547c1f88f7b01e6551aa8fc1611efe2054912829902c2))))) (q (q (q (ReplayFast.packedGroup 6 0x454017883b24de499c40c926505a2066c2928703019107c609481270ca5032630584e91f15031e06080d1024a3de4010802703e607c47c891951f0903060608129024e00bc7c980c722fe3e22063cf93064a3e140638f81024e04a4369802f005a1f248d2937a818f00bc092812702520304013802102c2039c0638f7f1f261b4c66e80e9064a3e140318f79010e02fc08a87c90f161f347c881f30192201c40e88c7113e0dd47c5871324690dd60f98eb9088e18344dd84cd07a20f6438292a10cb103061928f85018e3dfc03181251ef2021c05f8115004e3ae4069851d0dd603047c0853b1f124bcc29e85371f1a3e447c581f307e2111c0649265103a498c4dd83752f2a0f441ec86c50d8e4a7a38ac2991d85102629d8f88818304947bc80c103e614f47c840c18a3a031c7bf8063024a3de404380bf0192201c40e889f01810dd628e848911fa129cca48ec28183147408a802d0a7614f429b8f891f223e2c30689bb088e0302192c0c71efe018c0928f79010e049c05f8115005a0ffc0f886eb101e2074192851d0a7614f429b88071f123e447c5889f0c1a26ec22383d706ea1332192c129024e194c01792230dd604947bc80c71efe049c0948027004205840738cdd101e21dc1ff802d0e2a0c942048f808e2b018c38187c70f161c5490d52238dd604947bc8087017e07c40638f7f00c600bc0938129004e00840b080e719ba201c44f880f103a0ffc08a802d1f22488c7c5860d13760f5c7c083250e2a1c0c3c584cd088e3e242e9849aa4473de4911923589d2138c31c862ca447018c381871724375dec7c04cdd99ba3e4429485271f123e2c8bbc49b22ee648266ec85b1f1214847c68cdd0a4a3e2a66ed21b0abe1cb4b64485b8b9e126a407c6eb024a3de40f880c71efe018c0438129024e02fc01780c919ba3e4440785210a3e3e247c585cf26fa61a2407c02f024e04a40928f7903e2021c05f80c71efe018c37580c9004e00840b0851d01ce33747c8885b107e0ffc0168f8d28e64b540858f7b1f063b0c217829706a61d344078f890a4a3e2c90d86c324863e0438b8324a4371d2c8d4c7130f8e1e2a66ec5291f12203e9be935e8dd70084013816101d203dc07385311f190dd63818f81064b0fac17240c782be031a0b3c6e30dd61e2a063c129024e00b4192828a818313341e49958817f0c64060802d017e031c39e828a818f030439e839302ce3e240608703017e031c05c8319005e006c0108027005a0a1414692df1f060c6c18f8f811f0a1c5438b83a907561e2c7c58f77228a04b42238f7919ba3b0c1528f7d259e203c44d837508fe132ca3b8f8c99bb4a8c01d8cb99efa52547c947d5a5be0a1232ac02f005a4fd4374871307261f520b3c0bf0caa0e4c65c8f85075200bc374849b0b06059c0974cb98726030405f802f06463e0437487150fab5e9424d46e78042009c08592d88cab02fc18c802d072f647414540c1822a0304298853b0a7a14dc7c68f891f223e2c1f883971eee16d4a8d91a92f290e5e01680bf06320e5c145812502520ebc1d48f85303233721f8c4a932a63b0a1cbc747018302fc18c8021004e00b40b080e701820b947c0831b1f06657c1b8c74b06e20a12060c027063200840b080e7017e00bc00d802d072e0304192828b0e960a141b8841d32763e0a192c6e10dcd030601780270042006c1cb83c9017e0c6408a802d0252161c0968f7709d23de47c580c10d861ba47c483eb1112652a060c28b083a32e4b2940bf81720c6408a802f00360084013802d02c23dfc192831d06423e147c18f81017e552476180c107920e5c1f38f7907e20b7ca8492c31efa1f343a58f910ca6161c2748f8b25325f8c4dd46538da63e4a1f8cf7f064a3e14ca58f7f06423e0438b8f8b0e060c947c280c107ce3de41e4831d1f06009c05f802129163dec90d8f8d018e030c08a802f0d0218344dd8821113e21ec2668653088e169cb3e8f8881833dfc18e8f8302c2009c18c80bf2a923b0c1928f850042522c7bd80e724363e341908f81018e02e4017802d05ca46fc38a8367084e0e4cbd287cd234a1cf47c8812909363ddcc128f88817f3dfc29b8f8b0a763e24223853d1f22008490d8f8d06423e0418e8f83064a3e1406380c3018202fc18c8115005a1d0c16f82e505fe0f241f38f7d1ef208f430689bb103620843ea887b00761954761868107e1486e0b08531258d46963e487150f1545de29b8713292545be9d98f80a107018403195331eed402e196822d01ce0df429e94e49db73dec0748f8303d20cdc0b082a10862496443c84051db6489c8d387ef310a3df47c986d729293b6e0f4811500065194781924a99bb0c8c7c0401183ea018407b8cdd0da21fa43f68887101a056c91385a70022605c7c4852111fa0eb436194a11f011b4607b93a31f0e113c03984a909663e247c98f8f0da21b742e6849a99bb07d400380030076489c7be88172936224436188fd0dd23e2252ec06301ee0a64965926f075a07ac0fa8f7b1eee05cc492d3151f1d24661939234914f0a5c52e48a58a7605841969549003224647c9485582220ad40b0806726a6211e19692728fff03cc03947fd908648e444887e90912001c03b47d182c21b0c3e88f7f06520aac29e94f28fa3150476186c30a4203dc03281610a7a0cb43a587cd0e06) (q (ReplayFast.packedGroup 6 0x334068947302163dec761815d1efe0a3c1758f81064665341508431065e3e1c01e953f06e34c043f7432f863a4c3c9838f7d048a0a8402f84310016017485080331f1611240458f890a4a487440282e710f2101416e43239f063dec7618f7f12163ddc18e82a1261e002c0b0832285d701dc29f8f93025251cc7bd810b1d8614c43ad815d05d63dfa191d38902d23e442ff951f03da637c36186f685d701dc7c1831d054210c4987853f1d724b2c89a926f10b20d2c1758eba851f04a429f947328bd05767c182a11ef610c4068930f0dae52543a58f7d0e06621495c87e9228221cccb78edb078a65b2094cf830eb614c40b0815d1f1e0cbcb5580e701223e041478f7f0dae04a2147c2951f1e4c3c3ad837124720c8c3f484311ef603f41474371a4861b0c0944323852a0c749878322865f4c3c18c833906660cdc7c28f811efe10ac14a92cb064749bc91c88590fd20d2c1748f7d25ea0a3e7618079096212ac7c38f8904e71124aa2415d8eb614c42b485671f064c3c0b0868f0d323e447bd951f03da10c41398f7f00c60a540ae86c3051e0c8c19c83331f0a3e041dc83ac86471d2c19180e6851f019c034992f1d8509ce7c1930f02c201ac19b86d729e6606c153874b051a09ca0aed30f02c20c7414a828f31be3e0476180910666019c07340779f261d6c298811102ba1b0c42a86d70daa3b0c7bf8f890ace15a419280771f1e1a3c34c8f911ef6547c079932d31063e1a03bc299095655447c384fd1f16149422384890ffa224492187f31f0201dc48c94de864b159c31f856882bb3e4c2988111273a1d6c0ae85670ad21c7ca904323a8da180437b420b855653ca0aecf930eb604a68c286f6818f16a4c9a40c180be4504a9c8f811efa0224191803b247d02fe1949288804f002c01480190056024c7c58f930a4a3e2436a8a64801700bc0058f89018e3de4095812d004e147429485251f223e2c31391a909d1009e0ae8f91017e4c3c013832d1f0502fe0608f7702ba3e440cd80c11eee02fc08a812904164972094c12901120ccc7c04129818204a47bb427b851a01e20cdc1f532ad009e010802702c203a407b80e70a5e3e320aec19b1efe0c9419a80c11eee07dc0058f890b6a031c7bc812d025602fc08a802d2a36205c448827b02ba0224045800d1f023e2c24683e70d863fe4145871907561e2a13dc02d261e09ec1978f82864b066c7bf802d064a4c3c7c1832904f60cbe36187d4864b3e140058f89022a03047bb951b102e2244926819b1efe07dc2da80c71ef204ac03080bf005a05741d6800d1f02123419786c305161e9c1da42d18d8640f20cdc19b1f0603047bb81f700163e242da80bf022a0cb4375815d0417031c7bc802f005a02240458f8104163e2a0cdc0c11eee07dc0058f890b6a02fc08a930f03363b0c07e8f7b02ba00b4044808b1f023e2c1688717313d0b460638f7900163e240608f77022a0f241f38f852a364b9c687419ba61e066a105c5370e2e0b940d184e8833703047bb80bf03ee551a064c5292f71031e06380c91efe03047bb81ef017e009c0b0832d0dd6066caa495471d85066e0608f7703de021c0058f8900c202fc28e85370a7a14c44038f8b1f223e3444884470b6a0fc424340c79f06031c98780c91efe082c0058f8901823ddc010802702c2147429080e71f1a042ca398ec312163dea063d30f01923dfc0608f7703de002c7c480bf022a00bc072833906663e147c083d7018e082c0cd85250c163e2c3a284e8859b4ad47c540c9805a657c064930f1f060ca43ea42c58a5e1a3c33c40c9810e03047bb81ef017e0184caf80c900163e240608f770042009c01681610a3a14a42908f911f1a0cdcc0192d50516039c0858edb1d8509ee0058f8901823ddc08a8021004e058407480f701ce3e34297852b1f2254dc7c5420b81823ddc0f780870253018405f80c9822a491a005c00b0a723e440608f770a3a07dc2968f8d01ee045405f85331f16022c92e400b81823ddc05f802f0036058424b84990b4e1b0c0058f8d01923b0c07e86e702163dec04081e9051a09ec8e58f7e819303247c1930f005e12643618497017e04a48d39893041503260058f8d0042009c0b08111108d002e01784990d86125c05f80f700163e442de8f8f03ca3b0c162812909663e0c40a91a7019248943f78f7f00e6001413a42c5805e125c0058f910b7a3e3c05f8129102a469c91284b30fde04940f88f7e801703dc01784990d86125c2c185a701823ddc05f811503ee148c0ae808700163de47bf812b02cd049698793a31f0e60e47c940c9804e00b40b0812506524b0448b80c91f1905660ac807483e30a5c4538159800a09b2094c0c11eee04542d38158824b03047bb8115005e0494194832b064e3dfc7c28f81092e12642d386c3058a204c25e412581823ddc05f8115005e0084013816101ce03a40868f7b03d249740438f79025604b4cb840c98a3e3e2c374865506e1031e40f88791096206c9378241059a09b41a092f8818302fc08a802f024a049c0948f79010e0304063832d06720ccc19b8f831f0a3e047bf930f07ae018c0f880c91f12216c7c891771f1626ec2939236819303041968f83066e3dfc14a83331f024b2c06083371efe018c0928f7906723e141998f8107ae09041968f83261e031c0728087017e) (ReplayFast.packedGroup 6 0x4b047bf82cd07a608ec1a68f80847707940328ec3064e0dec1be82ff051a08ec7be43d384d6058404992c11efe3e2407b81e500ca3b0c19680e700460f4c7c0871705ca10443118f8487a714840328ec3095203dc1a6c3210aa50bae193929a859b1d747c9426b9f1207947c9826b05d60d340f280651d8610a41f88f7f08063dec03b8f8d0a7a0b347c883d31119100e0328ec3086a3e1414c98a310862244166c0651d8601dc29b82cd1f190fc61f887c303ca09ac7c986d732250fc60f2826b269e3e4a1a8c0650e290bae0f28f8904d603947c982eb07e20d441bc43f180ca3b0c3e2830912f90bae0f28f8904d63e4c0328ec300ee3e349a785371f164ad444887f305d60b3a1e9c8310d250d463b187c485d700ec9a58f7c84d73e4c14682b105563df41358f7e859f12a4c9e426b80ca3b0c03b8f8d01ee12a411d41e59f260194761826b1efe0bac14682b11efa00ec1678f8903ca01dc9c98f8d05ce0d42167cf930d860b3c7c687670a5a62742b481550ded0b3e29d80651d863e4c17582b11efa00ec1358f7f051a1b0c0b091711f0e12bcc9e87e92472554c7c2832b059d0ebe29d82ce83cb09ac7bf82eb00ee3e341b7842900ca3b0c7c982b11efa00ec14684a90fa264f47c887e90fde48e441895530d2607947c24351895264f41a7c7eb106a4d821a6c75d065a0df2175cf930eba1b0c37d8f92859f01b4073802b093109ae3618f9302c20aac19494f301b255cc035900a8477639401d922a8417093c14241e5886a3dea032c0651f25055ecae8f7681fb0ba41a740f9875e0692032c0fd1ef601947bb806103d201dc7c680f701f20a3415a82ad05663e0c7bf8f7d32aa10c49b5883f24de48948d3883110b2489c0ac83530012150c40240f980ee3e3407b80fd1ef601947bb81e900c207947c1995502ae3e2436a9545285a03e47c58f9129221a04ca8415780ee3e3407e8f7b06a23e2c29b80651eee002c0b081570b4e16d47c8820b010e3de4a658627274e19e2105c1e51f0665540328f7700c203f47bd81e900ee3e3407b852124ca493444c882b02ae16d47c885a706a23e2c29b8161329e19ec33c86270f9a51949c68f8482af03f47bd80651eee01dc7c680f703ca3e0ccaa8521249e07947c1995500ca3ddc03b8f8d0a4203f47bd81e901ee14540f58f8f06a23e2c29b8089001200347c08157091a0ccc38b924d0d861d2c417834d08063e420f5c52103d2129c2d681eb001a64320f5c4a7041507969a980771f1a03f47bd8161114a07947c483511f15019603281e780ee3e320acd30f329d01960ac80fd1ef6002c0b0806503da07ac0f38f911f0a3de42e785d11f120d447c585353256189c270920d07ca19aa032c16100ca3e0c15a935303ca056407e8f7b1f160d447c485c304763e3a0f2c5370829056607e81751f1e079403b8f891f1a0564253826b1f221a842d48dd284d701dc7c680fd03ca3e247bd83511f1609ac03285411f0509ae7bd816103da079c7c88f790a6a4954313867883cb002c0b0816902ea3e3c07e8f7b00ce07948cc8f9103da08ec7c6810b0a5a29a421888551f0508ee7c5853f00ca3e0c15a936502123e1c28994772a9a5f52032c15932aa0cec07e8f7b01ee14fc005816100ca3e24218817503ca086c7c886a11056148c11d919902d23e2ca489083086e277211dc0fd1ef610c410d882b118a07949788f9080cb0194253994880cb01940acc0fd1ef61a0cca4406581fa3dec21883511f16002c0328f8700ce0144850823b32aa09ac937817502b248cc7bf426b81ee20bc10d406582ea128407e8f7b06a23e2c290806532aa03dc7c78683086209ac10d8f7f106620ac14a885d113246ac1a980890d861d348b7426b81fa3dec1a88f8b09420562105c1e90b5a09aa0acc0fd1ef610c419d82ad0126019c005815905363df41219257009e00cc0688457306e54ec0c14159887e2e3a063cf891efe031c1058f7c818f0c7403280f70a3a034c29b853d1f163e4404583f1018e201444c92250fd23e4c0ac92571d85031e0f681f71ef63ddc07e80c71d86101cbca420b863a0cec29b8f8b0a7a3e441f8808b01ee1474ca08ec30076651c958819b83da3dea0adc33b0a6e3e2c29e8f9107e2111c045823b00ca03dc28e800b02c23ae4134824304963df47c0831b05d265944029265292e212c93182cf090e1224382991f0b6616bc2da89011eee0f4ccb541258a760f140b0812480eb058429c807506520f14092c20b1f2501d629c8f8300ea127c2d385cf1eee04943f4880d0336056a03ac03100ea0a34bc9407588923e1c01e84511f16514c7c784b30a7203dc03a833705d50ebe1e48d0e84f33e0c048827704f209f421882a1261e12f47c2831f075e0b74173988719710ebecb7930f00160f241c78d0f10ea21e43f69259006a0ebc7bb44bd841e01bcad143c5878a4b7cab94405a7123e421e2d49b1efa00ec0868f7b02223e3402f80e901a265bc14f8f9300e20aac3f682852942171c7c083ad312a65b21dcc23b25b63e021bac03b01d21ffc03a8f7b053a04347c1432f852e4c3c96841c588920712191cf7703ea64b2175c7e91106147c8b88f8728ee00f4535844509961d344d4428f895612c48b9415d866e1b5ca794129821e1d6c29892e880ef01dc7c18f930eb614c429f81290196))) (q (ReplayFast.packedGroup 6 0x7d401380e900ca3b0c02f889924ca20ac926800f001a3ddc0fa802701d20194761805f001605847c6947302223dec7c1923b085e4ea47bc91753249003e0068f7703ea0194761800f10223e0a008c2430aa1003e01380e900ca3b0c02f800d1eee07d4932924d0016058408683c51ef61eac13e923b00223de41c78f031451000e03b889924ca49743f4926f0006003c9d1807304ea3e1c25486c322e23e2203bc02702223e340068f7701d20194761808900123e04913953d234e3e1c3f793a28027003413483b0801b031c0b2800d018e009c0328ec300263dfc1e287a901ed004e013800d021a031c03280770026221c013800d021a3dec0888f8d018e169c07480651d86002c25485212f2a122c7c586c31f2662a47c08321100207b420240f78026221c013800d02223e3406385a701a2019476183c524261b0c7be803b01ee27942e58f8932ce51c207bc02700ca3b0c00683c50d8604447c6810d018e169c14693b100ef06242e18f888027009c00681111f1a031c07480651d861fa40098f7f078a1ea403b8f8f0b8616ec7c4824f095203dc13d928081ef009c00681111f1a04347bd80c700ee3e3c2df8f910d02004c7bf882b01d20ea4cb78a571f0901de063802700ca3b0c00680131efe0f143d487e902223e3407480cd0196002c259837527463df47c3921304860e9c2a840138fd201947618299004e00340888f8d018e03a40328ec3262a3e3c2e18f89095201e2006c0c700263e242e18f8f1f0600347bf831d00ca3b0c14b802701d203dc2598f8d00ee0a3c41886c3122103de06380131f12173c7c885c31f1e01947618f83001a3dfc01380e9065e20bc45480771f1a148c33e854f038a51dc2638f9280ef031c0098f890b9e3e442e18f8f1f06009c0878f7b03da19fc0ac401380ee031c2d380f70fd2221c07e8f83001a3dfc18e80651d860a5c91c8f8d0a42121c009826c81fb019476184a903cd03de0328ec31f0600347bf8297018e169c01380e901ee3e442df8f8f095601e207bc31d00ca3b0c14b80270a5203dc0f68f7b28e664e416781f1000e4dbc42140f7804e03a40328ec300be01dc7c684a926220004167400d818e009c0688165001a3e242e585d3049e0e5a006c0c702ca3e0c01380e901a20194761800d0fd262147be824301834904141400d910e031c0b28f830b4e03dc7c8800d063665847c0400d80ca3b0c7c182a124e2009c07480d102c203047c2800d0d86648ca4a914105160ee47be400d8a52221c01380e900ca3b0c02f848b091a12a4006947303362262060c529110e009c07480d100ca3b0c02f81f911320b4406040f7818e169c01380d100ca002c2e485d12712093ca39993905161484361848a818f002c0b091f102d102de2f585f11aed009e0638f890a76031c7c4806d01ee02dc7bf80651d860a5c0b080270fd248e49658f81012255f2013c02700ee3e340638f8900ca3b0c07b80b71efe0a5c05d9138804f01dc7c680c71f1201b40328ec301ee02dc7bf8297261e05840928f8528d23e0401386c3248648e43f480fd0b86249207ec0b71efe05840638f8900da04947c294691f02009c07e8f7703de3de4047955501cd009e0928f8501fa009c0ae8f76804f01dc7c68027018e3e2405b8f7f01ee4c3c0328ec30b86173c7c78f91096619f4a16832f1f1622a42a781c528ed049607e80c71f1207d40fc815681fb03f47c08091018e3e2403681612afa031c20440fd80ee3e3401380c71f1203dc05b8f7f063a01947618297261e017c044950724ca1b0c3f680bb1f0e11249af40bb807a12bcc9e402781fa3e4407b80b71efe0c7498780651d860a5c05d83231f0a031c7c4806d004e465207ec0f7016e3dfc18e930f00ca3b0c14b80bb06463e140638f8900da058429185271f1a3e2c19c92528177031c7c4800b02c202ec0b485cf1f22148c0f340c783ce120c07b80b71efe0c740328ec3052e4c3c0b080c70952148407e8f8101220ccc07380691eee0794496812483cb07d47c2815d83ee652a0adc61d034d049602f921881fb02dc7bf824100ca3b0c25480f7016e3dfc18e8297261e4c2a05bc33703ce3e4c36b81251f1203dc0b080b7050a056ca7940b7824a3e2407b94951efa0194761829d00760b3c3f8885d261e02dc3a680fd1f0205748a040fd863603f20aec06b01ee0cec0328ec302c2606c13c99471ef5049636e8161075d03de0328ec31f063e4c0ae80f71efe0ca436e812481ef019476182991f0605740368161059a03dc7c5809304e103de07b8f7d05263e047c181e5248648e43f482cd04d601dc7c6815d00da3e4c0328ec302c2147c52e8f850656039c36a896a859b3e0c29d815c852709ac03b8f8d1f0605740368f9300ca3b0c0b092c505d654f4299874d1f0e3e2c01e84af14d503de03b8f8d1f06057403681e500ca3b0c0b080f684d701dc7c68f8302ba01b40f28f9300ca3b0c0b082b105563df47bf80f781ee1fa491c82931f0214ec96240f780ca3b0c07b929882bb01dc0ae423b8ace0c948c3415d84d63e240f281611f1a08ec7c5815d1f0202449608f7f00ca3b0c95a88910fe612a407b991882bb08ec7c58f891f1a09ac7c98161059a3dfc155815c859b07940328ec3256a223c9128299248508ee7c48f8d0a42019476184a901ee09ac0f281610126) (q (ReplayFast.packedGroup 6 0x15c4484963f11860eac30846ebad6e09d2373c56f27d11b6e44b913c8da31a9cb94876f29791ace35986888d8f1c949bc46c5803e0f12359d42311a51a4e8cd90568d0708acb1246818f2a47ea2e4c5c9274919f63c893f28cdf1724acb46618c8251249ff46598c06476a32ac7a72cf20e3c20e95c88ca70644b6c46278c82638a311d85b087d1886298800e8c030fec49045d18f1e1a9c8cd94e08b9f17f42eb45c98ede1aea2e3c3fd124116ee31f9626818f031c89045b38af2595498945afb132159c34d45ad8a624d422d4c1e730a9160e3a180e68aa719bcbd9454f8f1e1e446e34543857e51fc5f14541856e14e619a828a8a6b0fdc9f94533aeca0e6a295c4c311821c1a293c04b02fd06f646188bd1212233c0de86868a4b105c0ac4515b1721f3a27ec791260a5b4c8f644f98e3e45a2277c66d2c5513a6336863929d1133612b9784899719b42bf93fc8993503c9ae44c788ce102225ed7391b9a1194708449f8ade1e5ca56448d8a42222a245c5e90c9a47ca244d7fd216a08b223bc6d730b9111e2238ab107e62aba223c3f907ea2b6a217c3fd07ee305a20ac06d2f5510263c895f8880f06940d582070c55100e7ad84ef1eb10f4e1e98403176d10169b9849688072ecc1e9846317550fc602d933087a755645d943c58a3618e42748512877314a42da848c875f1e8c3e743ada5261f3a1d5c4ed23e50e9e293946e83bf077c02981dc874707fc11c80d1084d0e5e06580d504710dd616396a286a311a4b84434d8246574a197c23124050c8e31e814b0b3e1e242bd857d2e860e7a18fc3872f921aca17ec3f7320d0bd608f81a685a3424483381b31fc507ee08f81fb034d0b3e08082cd80a602ba14ed37309350a4e1c09722851f427c14c82911e510a2633097b284f700c413cc33305b909d62f891fa803700b400d826684e30bf435e426f8e420b6418a426d8a921d3a135d8ad0f8909a63919152849b47843dd81310bc2165a125cbd90d522f520abc14d02ad090639283690ed107d6398933c83e311dca9441e7a77e4d720f2c387028e0e7a0e6c27d033107163b993f2835f01640278184833700cc09d91f083330e1c9004161870e05942fe920128061ba48ca85d682bb1c9c18b4159870e4d748f8843907660164a4e415784ca504a0a8c53f0d41049620b935881fb1c84c7a40f998e2318c2a48c44801300247ed8fc705d23f4a07bc2072419031e7ae84af1ec90316353931c8183130c9ea94be802301ac00840bf8222460205ec3fd09f102ee1fe940a80f3179caf8407788ba602a03ac361087d01cebb5817e80cb1c8416c871a80bf135c9aa403584ca05441cf40278066451423a98a680271e448b1400f86725222006c11f0399001e29180f109de18340cc8821103a227c3fd84c9000e027a005c60d1c29002600490cf05e2429a004c2f505da428a002c2052fb5000e2898727236218e428d4001801a3ddc032920f0002009c0328ec3021a3e0c18e8f7f000a0a740018f7c800b0004013810d1f060c7c7c2831b1f020c747bf80c3001a3ddc0028f8900121fa4cb499628013009ca3980651d8604347c180051f1212a40748078800b000418f8f8506363e0418e8f7f0186009c07480d301960194761800b0dd245341d183ab2dfa169c01a99630fd100060068f77004e03a40328ec300020314004800528e500260068f7700ca4caa002d95b000a3e240328ec30a463e443748074800b00347bb802700ca1484a39932a8007090c14680651d860a8405f8f828003019476180031efe000414682a1053e3e0c7be8243017d0006002800100063dfc004800d1eee009c07480651d86017c3eb400980160584044808b010e3e047c58f7904960f9ca278ff9241a1c8431087c480070d44000800d1eee00240ae8002800b00347bb81f71f221f34000400380063e0c1a8800d1eee009c07480d300ca3b0c02f889924ca48fca8787e924de00142d3807904de12143618288801300347bb802701d2019476180bd1081000e0068f77004e03a40328ec3021a3dec0f49546800300347bb802701d2034c0328ec300be3e140fa80011f0604447c680091efe4c1c7c980031ef900260068f7700ca3b0c01380011f0604347bd800f1f0a03a49098f7d0076004c494807100124c0a009c0651d86484c7be803b004e0f140068f7702223e340fa80e900be0a34940986d1f2609347c086db075a1fb43684001801e01947618001053a0a5c03b8f7d04863dfa000c02701d20194761800d1eee3e140fa8001298e3dfa000c00f00ca3b0c000803b1efa090c01380d1018100060068f771f0a07d40328ec300be009c074923f001e3e140068f77011200040048f8100263df41228077260601ca03bc02701a20194761828d052e0a0c7bf4073804e03a403280711d85004e7c280651d8600240068f7703ea009c07480ba801f3e140098f7f001e01cc7c3800b01123e04125808b1f16009c066983f1efa00240068f7703ea03a40328ec300ee3e0c05dd227245a621203bc00d004e0194086817e80e7003c0048001001a3ddc0fa802701d2019476180771f0604447c684af293e01ca03bc00f010e3de4004800d1eee07d401380651d86002c0b0807728e63dec2179227250e20540d7887901f101de0068f772612019476187e9054202ea007c00d1eee) (ReplayFast.packedGroup 6 0x263c7c38c749f631cd40074f91829647c432291dd2d76089c293c1e328aa149a7c3c05d08ba095c4c6983f0066204c63b85450e0a3e1c27d864b0c8a5ea404a81e09f0f1e3c36088df120e2fcc1fe8ac498fb475c0a591f118f93a1e1fe919e9c23095cc294d9b8716475243cd329282120e621290b48f7b5d1c62985e718911b862fe99088a6b14d40db81b31ffd14d600081b11f710cfe42982f6854b1974bce41239d0e549c723400b809e090c152808114d20344aab800b0f56032c033838726e616a2005c243009e0a94534808101a2555c3d586d70dc21ef41c3878b1f62048cb43800a82470a94044d17b020e10fa005c04f0102019c06583870f563e047c387cd019e47d43c5914b228a15b497d87b90e661cf4c4f970f0112048c033804f0102032c1c38f8d23ea042c074917b020e4bec12b851323e204c40bd800b1f221e340f58d5f19fe14d457741eba2324494250912c8017144c005825703d621e41fd867d1b9e395441c8e1283d7144c3c681eb27e6519c1f983fb221e2b7a0f5d44703d637341a48ba283d70cfc0f59032867f384438a8e5283d70cfc892912d03d64252005c00b2045364e6c98d9b0c9a363a7d1c5730ca5311e6238fb28f7b0a94027808101a2555c37086d7048629a408385e10f56042c0658067070e3e343c587bd228a38cc35087cd1f463e1a7d8c2a5009e090c5348fa382da47c2045c5b51f150216042808b1f45002e87590e521ee43bc879905909da002a7c8cf9116013e4e1a0834918e13e466c28d111aea368c6d583f72c193e3e3c787911ca90226044808501163f327c6d6e32f2d032604380c89f172dbc66b83bb19193e2664583bb16d93e1e3d58f85870e0ed27c1c5731af10bf61fb82fc88af024c22b85a89f031e2c7bfc5870b0a00ca7beccf116ea0eec6484f7b953a2b1c1dd8ad888af115cbe4412f8f0a04ba0a9c15303d240640fb90449ef3179c2f88bc89eef2fc45b18347173d07ae0f4852103d6497408d906e9ecb0a7ca9f4f5d821a10d41bd4f59ab5e039449645998b32464a7abc6ab2bc93ca63e7869d021e1a6a781c7a1240d3b8e2f386808e131c24b3b40658a6e019276dc07f0466044a761d141056d3ae62428fa09c4735b458982151be138568768f749c1b62d477a81e91dc5343e347856299bb0b6495f4cb984c20e82623c42d07fe10ac7d88ff697b31fc434f4bb3a1b248841d94b179772026c5544a4d8a6e29321f2c20507ca5c3256dcdb91c1a119c7114ab1887210fc118800e955f2d7c5ac846716a92a468dd96c127f929ce3ca98fc94d710441f4465d8be617c461940638cba41ba030c06100c6407a534c08101a20a0a090c067009a048252ec5ed0be6311a1d4c3a90a71295e02793848cbb40cc87c90df248a4322176c3fd181504de31a865d0c5d00fe01f80ef05da04da0fec20903fa10ec9484a29a90e1f3a4eec1ff086a0cac21383870f4e0eda4b5c96b03b526ee0ed81e30c765f2a4d4d70d0256036c31c88312f3d25f68f083a1073a098497d9333019e4e3c906863b1fb125ae54881ac82471e2c1ce81230aa124b6088856892532dcc5be85f116d9249621c9809087d145e31f855b0ed2145c081851092334fbc0df49178f1215ec2be974327bd09c61fc834104b209c2485c4692c0652f2288c5172a62144225ac5e5236e29cc25a49018d4e538247ec7a70cbe1f3a466c5e10305231e3c793e2918b06ac0d495c7025a00bc07184990bbd0bf62b8819100264fcc33f82fc915315243aa48a7a3ee1eca452c5f12955227eb5e88cd2fe9041e08393328a33025428c48998f1a41a244bc0193121224e04a93c8911f2c24bc68b16911b152cac7488b8f4a198c3e794b7110707fc1d6487995560d245a6487790ee500a075c0eb21b521de9ba810f296d04be097954a90eb40ec467879108c615142f784090d1206ec9244873ae1a471c0d2485d8cb6588242dc57f0cda55843d293990bb1215610283ac90970aac7fc830e908f61cc2034843ab163a82420ce7d0c5512de2df94e280df118c2a284b72f1a567403794f88b7f16fc9cc9436907f1e0c3c48870824f049c546483b8f061e2441ac251313d101e2038630825704ac0d544e78a8a44a4273864d08ca39e2308c4b51126225446d89130c2103063268545018118863268549018105262fc967c827b04f40a48032821f043c3104833863a51820f5c0fb03d520c626998fe905703bcc444821811262ca40fc6352bc11fce3c287f28b5b04442d6481d8e4e474a40dc30323c9205608495429027190cba6481181d66202407c36930c1202e1489552859f1c94be2418d8c7e06320fdc63727cd074e0e982ce838f071c0fd4203810a61d20d6c2030359201e1fe961e900b019cc07480187f25b9a3ffc71d2f450d6639283588ffb0feca1947fb87f24f1a3f9c5852d851fc631a96488fdb18ecbc544538892114c2d147d78e3614ecabe47d582024ee209cc9e7101604e23e8c05923d51f1e31f86a282b7081c08f81cf02b51dbe199871727a112ae3c0956a818f031c7ae84ab094e128c7ad40c7818e1dbc25884ad1ec51dbe88384b31ead031e06391088e631c9cc6545c98d4e179c2e4471988d217c488643ab8f1a17c41d547158f1a24848fd88d70ee25382382c5f52cc2233c46888db121e1846ae794e08757)))) (q (q (ReplayFast.packedGroup 6 0x2b49c7820f1306286c3ea8a8514b21e3c48e91ed233e128425786510c9a3bfc76e81391da1260e035878d179a2edc551836f2c5e0afc1ff86f10e5a2a244c1898114f92a263d9890d11b6456ca218a88976f2f343d98bb713592f363cb89a0976f243448988db0fc61b04136874f08ba152ca9489ec954729544a2897f8f2e29da2a1c0630c0a47c42a1897f19e127960c893f692ff47543c488130742098c65c8f9100c6180c302825723e2300c6748cbb15b225fc65649dd8f860cca4bfc4651f65223e3268fa28fab0fd41fb8ac28a870e841318cb923aa1e244098f9100c617e430191f10f1a150c3cb968d199e327c6588bf9159e151423292d68a870e841318cb923aa1e244098f9100c617840c0825723f6150c1fa83f712fa2ad42328aba8b370db439b4543a3f60fd41fb98471575092e06091d50f12052c1d0824b0fae168a125c7d50182184403185f90bc2052c8ea8789300e1e0c90391f11b360e848eb87c30c8618dc2cd8267003e05243fc91f1074255c4133801f14ae095c3c18515024e274c0bf820f04625e6412597fc89cf29a47b8897f2245092e2b1947f232a14dc3a1824b09ce223c3ca8b7689cf51fc2a18bef1762139c5dd488f8496223c4ee8be119ca0bbc5ae49dd8ad6456c3268bcc84972f541258bd717b62f4cb2f8ba68fab184403185f923aa1e0c903814b23e20e848eb87d5242a049c4e9843f083608c411687008faf01749c244538ae6335a060c61100c617e48ea838d0f12366c0a583a123ae099401988130182114c22886450faa1f0c65c878723e20e8490a812713a610fc11882212c121f5c38280fe93a745ec4ee817e8fab475430889d2818303041b38737846210fa060c14b23e20e8465c91d50f121e0c3c3920700c6184439b87f92ae20e346cd82650066204c2fc85e1300e060412b91d72666274c093919502fe27741078227307a043c007947f2a261d0c29b845b08ba1f545f18bef17a22ec45ed80c117751f563ea888f97ba2eac5db8bd5179615148dc47d58d82467c3ea88e107ee4eac46a8aa5111e193455149d38f0614523fcc7870f061e24b7886ec8e6f1c0437e93d72b0e08c47d8461180c647543c192070f0e1e240a591f123ae00ac06b8fef010605244f2860f299213ee38086ec80c7052c8f883a123ae5aac03180cb1fde084c999818480c7052c1d091d50f12168402e84150b3e190c3e191d723b60e34a0e81ab300e06043c1920723e2366cc1f84fb0c22158c3fc806319721cda031c7870f061e2419982e30a2a01749c2878d0f060e043c483ff0f9a17540938185001645ec15980632bae260462985ed18651fe61d091f10f121e0c1c687c300ba10543088563307e1e1c39b8cb906660b8c3fc497d87ea0fdc55947f98f0e1e0c3fc897d05620abc90981890dda3d74c50497d8ff21e343c183810f1210e455883ff0f9a175409387472a721bdc03185f50bd659ac4be8c2f05de376a4becdf7130230d23fcc0e5065a2ac2199c71b0666623a39bc7c300ba099c3808737268a1d0c558473788ba095c39b843922f623c465287d5a33e0fdc56447378e0a1cdc8bd843503111cde21f87d506251c16198883e8c230174308826727ae561c08787368c230dbc9f8962f04625e648bc8185151a46542ea44fb87420e34c1f81ab0c2213ec382856327e2043cb17470599723fd41d08257071a06ac308845d0ff21c146fd8b431d1631ac2a281911f491c163828ac307ea467a3fccc4516423a1c71444fb80ba095c13384fb1c3a36fc59081911f0e1cdc3808e310a9641b239bc73727ad13ee22e84fb1bf61c1458a47378faa1cda27dc54509f62d0c74581911f0e419c83684c30e021bf43958eac89f7151422e86c109f6236c47b8705012a0b9c7c387370e022d34836900d0ff21d52382c3f7233d18468f88ce889070ffc28a4181829647c48eb898f090650ac3018180890747543c4814b12fa168c31b85a10bf21784a948c7d0f06481c1d0825723e2475c241853f190a18443828d43237234f2382cc7b0f2e46e46938465308d184668b91b91a31120e8eb91d50f12052c4be98a7071a168c31b81ab2a5231f43c192070742095c8f88d2918ea052c2d085e12a5247c48eb8611090631fa308c54518ed120e0a591f123ae274c63b870509061842694cd511a4a34b4576854508ca13ec82e81b7200529a6a8c8feb1ecd274e63b8c7508ca31fa4e4c9c91a26152469149c98a8a152c695497d98fa475c0a591f1131e47543c192070742095c1c687891b36117402e89c905ce32e44e98025102634a46a88b8d1a4a34b42a284fb0d82025446d88f71f0e1cdc6ad8701316e40343aa8f71052a1fe4534897d209d1cde1b4872504820c4c39b86fc9f0f158c9eb810f2b0d34a68eb814b23e231d463e91d702960e846cd91f123aa1e243c1838d131e01744e98813082a117412b87058bea31dc63f98470e0a1e5c325966518f5274e4c680329393052c1d0805d18fa475c8f8898f23aa0e346cd89d31a5227240194d2982960e8402e845d23aa1e0c903878923ae204c6948f91181e34746a8854515ca1e3496b49d382960e8402e845d18fa475c8f8898f23aa1e0c9038257071a1e246cd8f87182e274c0198d2510263e446968aed1f67151404d84fa9f0f475c0a583a11b3647c48ea8789071a) (q (ReplayFast.packedGroup 6 0xd844c4894907fa0dbc54b820f046a260a34ac6110b4e15944b98067085e0dbc06f806d1a52286c49688f08acb18440368067004a005c2b2871500c634a44a089b108fe5fa434a45658e2a17842b28695885e169c308806b00ce254c49b8361057a25e412b83fd30a628222b2c5650bfa25042fc982f12c215942fe982f085e169c34a894c925f257c8e989548d2b184406f806d00ce00941b7892d261a139a2b2c5e1305e184438a842f0676169c06d806d00ce00940108565134a34ac0988f91034a24bc1b7930d1f0e243448988ad0fc61a544fa8a4314d21d5234ac5e101be03340368067295625442738a692a421a5434785670a021d543178a6692a3261c4fd492f92b225744978951133315bc4b2c3f70cf915962d3860902960602217c611241610bc4b29231269215924b2c94112ca1844217853f01be03344cc8a85148e15a450d85ef27e25334107952493335a9c4a086110a7e037c066856927e21bc410789b113321a224d8c5f50be227d24ccc8d1121e233c45691ff0f66283c53d8a3d0ee659024b2c611085e14fc2d38973133225044a992310aca17d49a491d3087e25644af820f0ae21a2446788ad2c8225924d6c06d00d2019ca8b8eed1c3640ba217c42f1db226c44d6842f0b4e06060338069030a17843088a3523e206045e689b514ee24ba4dac1390c2126c64d6842f0b4e184409c8972935b052c217c06d00ce10bc4d88131136a26644a08609135a2a8c4fa927b13f526d64da9835132926d60368067135a184445389b1936260bc4ca496180ce01a40bf820f030a17844b049b180ce01a40bf820f134a061430485e1128210bc8f88961873a3d743258961133a26364c689b0935b52ec06349a58c2201a4033823502fd26669058610885f1844217923d129110be523806d00ce286c03585a712e60adca5d80c70c2210bc453c179087d10be12b85a712e6273c8f0842f150a119c8cf45a7937a169c45389318bfa34a2453c8a7305e2682453c9990b4e184411a806700d205fc0988aa30f2e60bcc13899c8b4f266445385a72c7218243cb89412d5604c482186111a8a2672453c9990c2201ac0348067114e182455181871ce226841508299140610d485948a7933225040348067305e26544ce96a90e2a24c4c1989a5114e192c4c68a2713612636c1989a50ae21cf44da964d1359229ec1989a50f4a18447ae87cf2d7e0e741ff898d02620fdc0c888a5115622cc9368915114d26664cc8ed9029647c44d04ed98bf23b624cccd2b128217ac3cb861101b601a40338021146a475c0a581a502fe47c4107856b0c9619344cc4fa392261f8c1364f91a3c205e4b494c5398a60e7a7c3cbcd0f6539c6033806b1e6e184473882951e96268421a8a029ecf58e4a964f5d80da01a4a884f1d81be0094390872709c53ac61fb865294fb29f414c8eb09d1b129484647158c2201a403382270e293a1e16395da939f1844035806706c2273a70dc4af1ddd25b68e6873d12b22594b27896c8cdf119c353866e9b374fc43084d438c0e34a2695c6031a5318440348067046a061a535c38914d5349e30880db004218ccbbe968b034931f632487c498f718dca0a4c778a42121a629c7890b453116326957a97af02ac0ae4a898faa22c24e7c261056d2666a8989a48fab1a9c81a4715828605fa375c14f0266629a308c61115121784c178bd70f1a26b438a8c450dd61f544c6899d0712468c8f0943d04ae04c449883fb038a611a38ad82f132a26b422e84670faa2672375c61107e660bc5eb8995151217841dd894d135a1e3462287d5133a1bac8348715136a266438f89cf026210224e7c0db019a01a4033801702fe32e411c92b7015a1a6428d46eb80d2019c0a1817f04521bac4a047d5939e2a2406d80cd00d2019c30185f902961f540bf87892cc608e2622cbd7305e2a242f089ad01b603340348067004a005c986847f02fe180c2fc8239179a5e1412b984697af273c4ded82f13792f561fd8bd38f2257da5dbc95d130e2562544d82f15112a8e55185f30bda28ba551c9fb0bce27d2544ca8900d2019c0c2814b1546198ca3a4aa38262273c4de8bcd132a26844ce85ed304d2a2603480672311289e8ff8961121a083c4568a8902fd273e9cb94f7230a273c37a86f3136227b64ca89ad01be03340368025002e17fc3028607134211fc4ce85692986386a06ec0df01ba03340128017141e28242ff86050c0e27ec23f89f5128225a42b4864d0da227fc4f691bb0e95273e8c28605230a17fc012801729ee273c23f80dd019a1bbc1be873d0f36461406f80db0c0e25a42b4864b075a47840988aa3176d273e8c285e10f3653dc06d8025004624cc2ff86050c0e25a432583ad0eb61d5c39686b923c2009400b847f0262273c50f8bd31339287e5138a1f13e9273e06f80cd004a008400b83c5139e0e2440e951c97a7165c45888df135a53ac4da4bb792a625944ae8959303a25b2551c06d00ce2654a61932721d12a2609894aa94fb019c758829114b30a5478e49919dca129480b4983ab7a2502308c9910c223a323eac0db019a01a4033943d047260ac0c346118f4e26422a1c22b2ef105263c795be8273162c8ea83a10302018c308826323e232e43c483810f060e3412b85e10c0618142fc85432e8620140a48069019a036c51a894102fe) (ReplayFast.packedGroup 6 0x23621d5c4690fbe38045878d690c820fcc1d58dec8fbf53d44a488df137261146b743cf879e0f343ef90ff0f2a105c65649b9ad5a1904577470f802e1bdc6f08d1d141a37ec6fa870f1ace26e43208b0d07ee1a0477185e12c2e37524dccdf90ac637ac2a485f1225641b48ff860d122a2354abd470f8f2a0fcc3408ee304ea17846ea8deb2c5232921ebc70f07ad26d66ff89790bc22a24a9349b192ba359a4d6c5e10cf926961fa93c5185526866da864b0bc21d0c2d7499d87a21c5c86b499587ea1f143908c2c931b11a46928d1f12a61724a7a8d1711c21e94b9b85d492a34f144a84989877632744c2d3ed17450f5e39e83d7278a25146d98d131b5e30ac6dc857107ea46142f089619b6e36bc2a7890727e6237c098941b2885251639e93c5128a1cf42a7896112e634546e68c2d07ea23ec6af8983802e25ee4fc98bb193925ce234897292f347bc6554973a30a1784a9388b1115e237ca7a8d1f186e0fd4490487790ee25a44b6c7e72c7d25a61fa83f3183121de6038cff07f221da4b0c79b0a9e347461a8df907ea242446a87bb23a207042f08dd5188a37aa4afc0170f3653dcbff859b0df5257600b8a0d31763292492c0172ffe0db449248778292347a1ebc0170e221cf42a793c507ae36cc6df89f11a2636bc6158db71b7215c41fa86a70f2a45848fd8275070217842f38db5193621dc6d843d7a78a1cf423c89450a9e1bdc4a883d71a2a372461683f512b3241c46f944304ae4d7464e43d788d2435c4a0906112a60f5c4aac7cd21fd254e2348d251a3e1e5438c85c91a36198c68b4951802e34745068dc7186a37ec6fa83f50f2a3b8c34082751baa17846f587a5129b198c794494987e605224a2cd191bc2370c6f18c312eaa0fd40a447118e221f121eacd231c0e37fc1ea87950d4e48a24a0d11b22221834830493f8262478249ec5ff2ac524de31c84d700be623431749318c6a1e9438a492f84ae04c4a0948959b9e5d5c6fd4849802e3dfcc208032906718d432f87850e2618aa40cc017223d1c5600b865f1fd23ca234ac5f92839194609d85be8c2308ccb7645bf802e5d6a2d8c01704ba5d0c35a8f808b4f1ccc68f45659f4647fa239c7a50cda216c2df873d29c510be20b94b48807197c34e425b829647c463a41a18e5a34820c0c63925dd04fec7d8c0681bf1e6c06ed7b30759036e33685d8819b005c0d093fb05ae3dfa04cc3af07fe02641ed406f87f65b62036c849106501ae239825b288501a600b814d027d019e086832706f9018e37983d2804b118c010c4031d9d005e00b8d4300c5005e0318941004218449cb8533004a10fc00b8d9b239a612406e89ed00cd009603180210a6605e41d0401780d6018c010839b0f061ee4066934f00c625a4325861106760da400b920900c600841cd89690c963d741d08131128201a45258a671466152c012944080d3018c010839b12d2192c7ae85330bc20e8409889410c9a28bc52a94ab0a960096a1188b0802f2074010839b0f061e240668025002e01a4693406b80c600841cd87830f7225a43258f5d0f1225040668025002e254c4fd8a7d0c9a27fc9a78d27103a01a678e8a4d0f8a608418a4067951628f4adc8a7a8043018c8e8939700422682011c4a5217500860318d4312821c540c0860512d2192c308806f04ae037c036806b00ce009400b80230c9a56147c894f71aa652ec21789ad0b6a16c406d8021239a25b439e826700d249a418483c5143e470a034c06d00d601a40338e9120360a8479840db8f9218440378063019a005c01196130e5a4bdc3ae875704ce0c4c057881d14be28ccb268a628043018c6a189690302181430894f72976354c12b871512823e4421789ad0b6a036c01081a50c9a19449cb87af0852033403680170df60a344e782b1078e26e4056843f10c2152c0bc88191fc2401c4f39062885f018c49b89c314120fdcb7d8a110e5a1cf406e4181a30a018a037c7e700c726f434a894100de169c031895d0bd61e5c3d9890d115a0604098814b176d06064de869500de169c0348067030218240c2406380de26f42b2842f056224c438a8063112a0e82031c6110d2a01bc2f080631ecd225644a890d0f1a052c49e91a3125d24c62178565056218441b0869500de26f438a89410be2225448688ad121e26fc3c6944112f6171c49f469580de26f43c68565085e036c0108d29134a34ac2f081310d2a0ac444a890d115a1c541cd91a3034a1e24c2f89312956261c5254931927a24be9f189c6912b18446a28f868d2b169c4de806f134a04c469485e11a56257424f895880df24c40378ed9306a2672037c9bd0aca25042f885a70e2a1a543d9890d0f1a10bc0378953126e0ac48d193e3138501be4de89410be21c5434a87b3122a23544898895121a22b4308842f00d201bc497854b12920dbc1b08945130a0ff4bfc8a80929325044de85650be2169c34a87b3121a22b448a88d512262254034806f306a3b6421794db12aa258409894ab129124be4de85650be2169c34a87b3122a235448688ad085e01a403386890d0a083c325817f1eba04c41cd94ab0562536c4974949a3a6257a34ad8350be21e544c689948acb159454286950bc2286c21786110b4e25cc1b089890e2a25241fe878f00d2019c4a6817f0262052c2638a46929b10bc30885a712e6))) (q (ReplayFast.packedGroup 6 0x1bea096c11703f21cf4095812d03a2073c6af8dc71b921e6c0c5808f0a9e005c483891b11be49b4a218257317e120c1ee41d1932a1dec49941cf825a045c39e8dcd0256153c1f985dd278a072e47d8c2c825b045c39e812d08d2072c6f194f511c222cc8c285e12be225ca0e5c1f9022e1cf404781cb0e86257a0e5c12d08d2045c39e89b5025a11a409581170e7a153c0e581cf2b7e35a20e7c469129258fc2f091ef194d072e08b873d025a11a443b93c50e4204ac23c83f307ee2bbcbb481d70ac6359437d89b8825b04ac0fc81170e7a062c2a78de11bf204b48c285e1123658fc45d89c7278104b60ec83cc8257045c39e83d51a25045e39e81f90316045c6d98dbf1a2636bc6dc85710f2a04ac1e8801323f609d432585e71b6a36c432087a5118904ae3ca89a5002647ec13a89a0822f1bdc0fc81ad08f2153c1d5812b1b9a371c6e4895907e60fdc4ca8b050c82073c0e881cb0ac637142a49117206240347f2909308da045c07681e9101104ae0fc83ab0dee06b40c584790aca11a4816812d07ae378c70084bb297a1b043b882570e3237b432081ab0256047c1cf43d788d2062ca7a89490b5612ec6b1412d835a11a4816818b0c260f5c3c08625025a5f2c3e74613802e11a40c5808f0b56378c7008571097652f43b887191bda184ca5285e10bce63846eb461387ea1f143908c368b57005c234818b011e53d446f8913097637a42e491ff0be237442f096171bbd12ee47088b311b222ec2b893c12a4e184c2ca84bb0b5607dcbe3881710f6195ca46867b0ac6445a1ebc3d71bc638046b4857107e6529400985e10bce192ca6c8dd687af53d44a488d911c235bc6b188bb116617242b886132a4e0f5c6b0456583f20eac0d6818b1bc237ec6fa895113da15947718681002637541ebc5e10c9653621d5c54f1a3a345468c8d251a3e11a42b887950d4e172438c92291a2e346c1c093592f96047c1ce41f98e7a07e41d5856d07ae344c4f38db91a264f148c28c2b0bc20fd44b04615a0ae30aa1ebc3ab07aa1c3c1eb85dd9b9a153c4e1893287af07e43c283ab07ae1c3c3e1871b01221d0c1ea856d0a9e177423486151bfe25e42f08a890b21185634b861512651a5e23483d50e2e1a5c4b647179bc625246b1470f928a0eaa1eacd1d0e2e34521d5c73d07550f361fa93c518690eae0fc87890ada153c1d58dbf1a2636bc6db8db90f2a0f541e883cc87ab005c4f88781134a09d48fd8db50bc2179c79486631b610eae37b81f908f2153c38783ab1b8e37241ea899507ae26f21eac789079b241c46f848128850eae0fc86f70e1e15b423c854f079a27b4234906107ae0eac6f383d512aa25024f6c0170f0228346fd8df50f2a1594771868104ea37542f08deb0b024d64331874326be585cbc385d712a708241d643cd83f21bdc387856d08f2153c4a8846920c2254c1e683f521fe27b420b87c50e422fda4f6d3c512d1254e83089ed12a63804a5285e70be2375c81c8dec93db27b40a48d6893db2524a528de31c02179c2f881911bae37b4b9a8b0e92a70f3c830470f88f2347468a8d1908d2254c4a083d78e865efa0fcc73d03f20f5c3878d1313cf24cc0eacdaf1b6615c42a781d5139f36dc6dc890711be510c12b89ad874214cc09889ac83ab0fd41f983f7185635740ea8b028e1f07e41eb854f0e1e37344998d1513871dec48387e3038626761368dc48ef70fd41f983f7185a357c58281d586c209841d081d5087d1c3e0fc870f08d21dec4da8de68ef707e438784690ef6378ca7a88e1116646142f093a512e717fc6e8477b83f21c3c3bd896d88d225b23bdc3d703f21c3c38b846908f21a5c04985370ef61bec4ce90608ef711a40eb861510ed1a5e23484790a9e25cc0eb86fb0f7e25042f08d0f0d16549c88b88b10a92237ca7a8dec83af1c5c1f987c30ef646141b085e1087e5be434b82570c92075caea477ba7da321a38bc4691a32347ca7a88e111661f9ca93470f87ae07e468e854f0bb9185600b879b0a2a5ffc1b6843f301208ac32445dd83b237e448387e304da070c6f541d98f860fd41f983f7186a359c58694f70df60984aea81d9197107e639e83d70a9e07e46d98dbf1a2636bc6db8db90ae20f4448388df2886613c64d43d18f2a0fdc58186411b6a17c4a56813123e2326a0fcc6f707ae11e42a7870f1b8634546e68dc71b9e37244c68d5f139e12e42ee83d10d02052448d88bb24da270c3248b050cf6064430b861520ca1dec294932503f20f721e8cdcd07ee2c1432085631b8a152483683d10e2e43724e7cdcd131a357c6e189bd0292270c582819120d6271e2768eba938719046e28549044e55da4decdcd07ea0fdc6168b050c82158c6e28549222e44ac83684f107a23f9486e81d906060e824c6c3f312b11f7ec2794428e1f1bdc23c854f0e1e12e42ee89cf08d241844e189c70ae211a44c68191137a0f3c3ef49cf8a9e378468e8dfb1bea15c42b286811dc645942f08dd50c9655022b2cdf51bf237ec1fb8b0d0c8237ac2f885648e1f1bdc23c854f0e1e11a483083ab1bce271e6918e071bfe06443ca8b130e3219046f843ab88d20eac4e1cd191bd2378c3ca81490e320fdc6ef864116110eae2349061222215c44a0860d12a606441d583cf137b2c3c32085631bda26e62a49116879f1a9ca7a8149079e) (q (ReplayFast.packedGroup 6 0x5bec12b903f11f61d441619607180d045e08b8c7480c7153c00a806303a20e141e881d507ad117e39e8e0087af0f5c39e8d6887af153c1eb43d98ae24fccb92985287af241c3f1873d1bfe23ec3a88c3706924fb45d641d583a20e141e881d487ab04c4a0243d187e60fdc8fa8aee870b0e1439e8ca687570fcc1fb916915dd0e166438cad07e61e5413a91fb194617842f3863f1116327a0e8cd2503a21cf468f42c9a7e6614c0ecc13104ae50120e8c017138a1e5463a87a7022e47ec2f097a70bce18fc4a68d16822f33fc8fa946680c7359c031873d1be9018e6fc8dfb0f2a34741f9827523f63aec6f585e10bce14fc31f93751ba9005600b811703a2005403181170e5a07646e18d151b8e372c3548c9d245e5394377864b1b9257943b982c883b3005c00a8063022e1cb40ec8385140262ec65083858f36584c0958baf195247bc20b85e12b0e5be412c8c3883b31e6c6f08df70ae20f443258f572c29045e00a879b00c6153c08b8d131b6e357464d81d92c1e36e219fd05704b20d040efc33f11c507661f981d59242235c3ef411780c6045c6e18dc70e5a372c68a81d51abd045e00a80630a9e0764396811703be11a46f283ab1ac50e0ead896f483bf11a42b8812b1ad60fcc0ef8dfd2c8e1eda0efc3f32b7d045e08b8d1883b31ccc68e8d671bc237d43968df70d56130c1f994fa824b47446ea401580c6153c0928daf002a35740e7c9f107ad00566d98d130e6636fc1f985711b6e27bc4f58db90d4e1e543968dbb2df641a4484891b0fb20f648fd804908c2230c46483850706179c00a86170d922244bca412580c6073c0ec8733002e077c0928a011b8637a4baa8de30f2a172438c8dd11bbe1ce424486630ac208dc2fe86a0824b077c39681251b9e37243ca82c9802e372c35484c313e627e44fb84290e72075cbaf84e508be11b447788f311ae237445194430d921b2c11e82c90ae615d46e08015091222440678373090e31dc29484f72ea20644582925f2d021f3487842c985925792092c12502563812092c46903ae11a46fe87950b921c646ec8def024a32a20efcde11b8e1cb46fb81df0e6637d20efc5710d560f54af241d9839e018c2a781d91bc2370cbaa8d6307e61cb48348de483b3073c031854f03be11ac2a1873308d2153c0ec83f308d2075cadf8dfc8a87357c4c684bb8e663722235c72d00c5077e0e780630a9e371c6fd8d670ae20fcc3968df709865a243998df50f2a1aac95295b6839f018c68e8d151a321cb408bc12b1a4103be09893f280c7005c0778117039e36cc6898dbb00c635740e8c9f10a8504b600b8515083604b4bff4193802e1e6c28a841b0e8e626c096c3572d5d018e6d78db71b7a153c09683f320d2241c3f187510692018ca7b412d87e60742077c117039e5a9423c854f025a03bc0c98dc32eaa379483480170d5228043cd83f518624614a7b85e112165944098856d0ade32e41d0839d1ba21bec12382650f0e0e348ec8032832703bc0c981df043d0b2632594e51939087e261903683bf073c0778193025637344fc86a90986045c09683f507e60fdc6168d5f160a4614a7b85e1043e077c6e28549227e17fc6e0421f9b9a1bec1b095bb24c20656b6a8dc4832703bc08b81cf025a372cb228571032606520efc0170e8e1e6cbb481df0e5106563f394a48327372c1fb8b11230a178426696f881df045c096854f1b8e37dc25d8de1098615c46fc8a0b140e246c483968922ce49b446588a10fc606440c981950c9641545868df50132087c38382cb059237ac35688eb0c9e4f2c454846b01de1f4a25dca0d07e6359c1e68ca4825b348468e812d1a29073e00b81170a9e073c4f88d131b7a36ec6db84bb1aba150ec5d8c9a8a575bec35487950d964d9cb5144bb8976326c48387e305de1d44615834927da2e821ecc6a922c20f6481f44bb93e20fcc6ae83d799360f3600b98ba839f045c0e78d15002e370c6e58dc703aa25ec6af41d589860fcc81b41cf802e153c08b847903aa073c1e6846907ae28046f2906907e6358cc5d8ca087af153c08b847903aa073c1e684bb07ae11a40eb8017142662ec65441df83be5fecbbb80cf040e626a25dc57108d2153c1f98907294a237c2f0846929d63814ae695fb0cc60eec6549151175d0f5e23481d8879b37dc6fd83cd13610f5632583d1a9ca32921e7c26106c20e844ba82c083bf005c3a386410f8a08bc2a181df31625ff4a26843c879b37e46f084c30ae20fccb448907124224248b3818b0322228445788d50c962c3410f8deb0be222944e093cb0262083c04a81da843f005c50687a30e8e1f3c19c94fd043e61f42b381052a0507e600b87a30e8e1f3c19c95c129f9075637b81cf03aa005c23481f9079a28046f48de31bca1e542e490690e3263f46e883f71bbe17843d28b090a2a1f343208f28879b11a40fc8571079a37f470092ff2dea41a42f8864b0bc20fdc6f68627161d0f362b8846929ea0f3c83084bb035a40b20fcc3cd129207e46b143cd9bfa35a41d5c3f320d107e64a481d99ad6075e26190c483ab37846fb8dfb1bf237d42b884c3279a1aac7ab852b2b761784ac6864b032214fc6f597831619073e6908d1d025b3464095c4c308d2431208bc54f022e1cf4095812d1b5e073c39e8db303a315c44e741cf87ea30aca7b93c503aa) (ReplayFast.packedGroup 6 0x371c6af87331b9213dcb0e8ba30c261a4c61645a78c9a227a0d0c6170b4e01bc00a806303420eac38385dd0e2e37823bdc34109f91c5e9ae82572df61cb46f245dd875615c42ee87171aca2bbc8e88d6113be22fc45781608e2f1c5c2b8816123e24d7445888b50262095c46f8829209a3ebc3968dee8e2f4d7412b96fb0e5a2c42383cca1190e2b240c88ca3230a17842ff8717113d068668e8cff027e31d49ae82572df6068204bc381012d0e163cd9585110616ea037c01500c61edc0378d151b8e30b427b872d3252372a037c01700de00540318723070a1c1c71987390fa617c450e877a8fa7005c3838e330e721c8c502877b8912157c1b982310ed21ccc9f886fc8e0f17842ad863f25050e163db806f00c6153c0e5861712fa1c1c1c28de88e0f185c2a7806300de1edc0e58565195a25f438385710ef51ede031854300dd1dee3bd99051d611dee490890f0d9747fc3998ca68a87005ca64958727ae106cc57406f80c6153c0378d150a86371a329c921121e12ee8ff84ba8c2f00549a08062838356346f5406f8b4e070403180150a9e0eac0378de91bbe17c41c2c921121e47fc3998de280df0eac2a783852d5a38cc39c85e10ae21c8c8b48617162a0644037864b0e665e1c65646179c661ce42f085710be22c2c329864b2d521cccbc343858ae20eac39191690d9635bc58a8df30322563cb1f891b0f8214fc22e88bb1052185c1c293c88d970eac3658921121e1de639991ff1ad11b2e2b8872322d258fc9f9892108ba04c448791ff0d9614fc387958f0e631ccc6f6470f8e662c3a365c7c11052246c45d872322d21b2c0c8861709721ccc28988931bd91b2e8f88ac88b4f018c13480148a5346440808511015a007c8cb41c1802a018c2a78d2519fe070460383f90a525e9c2d345299a3a153c00a80630382301c2ad863f0a5217842f393751a2d14a61fc97f9121a14a20e0c1c10b575e9c09f85a79242243c294d1ff0b4d070631f8f6880c716ac0318982837b145420b8caa8373005c2fd98e080c7005c2a7801500c616ac0de81b90f3614940418515083614a4650879b038247442b88731159106e668e8d190ae2301c3cd91850bc21b2c56e83fd23a2070468b8d1b0c9a06e2365c017138a1e6c28a841b0a53191c113943d0286518c0ee41bd8a9e005403185ab037a1c9c8a982e70f364614a7b870f140214a46ef83f7121222cc8e8864f1ba21beca2081310d951c3e39391530a9e15c438791d12fa61cc67588ca30e2f193464f470fb1f61c1e49c83cd879a2b22365c017079a1454c64839d0742049c4e9843f04621d1cbfe41bd8e4e454c68d8d190ae23474c7d8add230a17848e88d170c9a06d40dcc01329fe06c433e41b58c9a06e4a5591e9115606d4af341b9837206f4b5e464f86c2229c65c45ab8b5637346af80151a2a13dc6e1854f0c2630b447d8d5e8c2713dc39387c531f618fc58289091b8a209c7d7813123e232722d5c063002a153c2d583ab0c26193c6f38d6311f630c232bc1df2099193e1d5864f0cae32ac8f785e10ae25b6c33e46ad9c061cf46ff469785de35aa32bc5710756241c48d890911be1f8c93688b30cae0644329864b2b0a0ffc3a883dd07be1de435e82e902c22fda32bc3ab121222cc2b881610756321c47d83d88c9f0eac6fc8d6711f630d2309c3ab05ce1c9c8a986131bce358c2948ddf042a32849f691ef174e17841a484fc8c271c9c8a998fb0c2635b45898df1032246142f085ff113e19346ed46138ae21c9c8a982e7075624242ba88b302c2321c1ec8ca316d208541a487e709f917766b38b0d1bd606448c285e10bfe227c3268dd48b57346467f813f121222cc2b8816118e915d613089ac82c347bcb7991f0827f519c1fc813e80c7018c0b089828a57235c3bb86bc89ef0fd41fb8c2d31f62c120b0c06302c228741e68cac88d70fd41fb8c3d31f62c520b0c54f002a018c0b084f708d628641e68caa88d711ac50083cd194111ae295846b0acb1e9c292446b8a562fdc235871f05de32a2295c7272fa611ae8a9857108d65aa470844f780c613dc0e54529986263ec58444f7802a0fdc24387a7079a1494c7d8938890f0fdc1fa83d997ee63ec5644315a2d22b220e5c9c5079a31d20b0c95d00c7018c6e68d5f1a2a0fcc2a78117839626246e74063802a153c031811702c237846f38de91ac6379465083f3120e41a442887e308ba0c546188347058e450c17c956f0a7e0e1604a84b90a250c569f683bb174d05862a7801500c6045c1c2816107563814b7d825726ba32b2152c72701560c520b0c015022e0eac2a78063070a0a946b5890711ca23a42958d6902c2321a1ebc7e331961d420b0c01713ae0e1c1ec85e12ee25ab431f81610cc662621d5c9690e4e0eaa152c54f00c6045c1c283f3054a380cb7d825726ba32aa152c11707e6153c00a8063070a0f5c15287270a9e23ec61c846db09e5bea152c3f3120e1f8c47d87510692241c3f1875106760e1c1ec846d2df640fc12b82c325da454c152446d975e4fb461c43d787e60f5c654446ba2a65aa44df93f287af241c3f188fb0ea21cc45fb43859bf20e146b343d1858e239a1c2c3f3194a241c3f188fb03ab1d4461a834927da2eaa08bc063002a153c68e8d2319fe348408b8727180e07461fc88fa822f33fc08b89070fc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e406e8ddd0afe132c3158e0509725d7a06ecdcf124222bcb6d9440814b005c32f8d6f07e628743f0887d195a1e9c3e783ff067210942ae96ed041e600440e8c3c808b03bc0318015008a3734052865f0cda572c6ed879723f60fd440e8c3a814b029402287d2814b01146e68063002a153c6b683f3014a192c32f8df12b9632ac8f691f51c45029603180451ada0fcc00a80ef0c7206e405287971bb615fc265862b0cfe380a052c0451b9a005403180ef014a572c6b683f323f5029631c80a50bc2179c38a87a51bb5029609a8d6d07e61ecc81d890c808b03bc0dc8063002a153c02280dd014a192c3368e33062a0b244c14315802e0fd40968487082e0c543cb89fd3175029600b863907aa1784719885b0f4a42140c7989b014a3f621ead4e5090e327431c82c90afe132c315867f195104b640e8c3281bb01140dc801501de018c2a7870701ba19b409683d52eba37021eac66d0593614c8fd82570ee61e5c9f983d5193d04b61f9896907ee357c6b28d610e4e2bbc2b7879701564fa43d940dd808a0054077854f00c603740dc4117a3ea327206ec639022e1784719857f0f4a216c27780dc822f04b416481171abd0b26096863923f61dcc3c9879705921f3c1d68c9f040a5582022c0170372005407786390cbe3fa4022818d06361554ae0989b11ee23e43c087930f4a23b448793fd0c561ecc25c975f2bf50c6e11a96ec808b0054077863900c604b40228d5f07ba0c6c2e2c5e10e2a1e9c64e43dd8cbe1e4c3ca87970f9e37246e083ff0e7a15fc2e28dca86371ecc48987e32d9e0ba640e8c2c808b00540778639008a17842f387150f4e1e9464f4045802a018c077812d037218e42a7865f1236241cc2991fb24da1f8c3b987930eea4fcc3e783ff0ea20f741ed831b0536062c17480450c5e19fe25c9036825b20744b440ef81de260c00b80ef08f206e400a87170ac604b450e8dbf1c0e22546f985490fb21f7c8898e330f4a19b4ab191150a7619fcc4d823121111f7e00b8a1d0c121e9433680c51c021d1c2cd989a8fb31c0488b412d8e2e03bc0dc8063002a153c3ec85e10be238ccab197310a7604b483481492b9a1cf46f6412d9c661e942f88a0507ea0fdc32e812d16151f662a181ce8fa753946554717802a03bc38c85e10cbe53940dc854f0e2e1edc6df8895294a24843bb88d729791ede49091fb11ae1eda38cc6350cbe1c623dbc771297a326a38bc0150c6a197c07781b900c60fd41fb87171b7e30f458a87c50e42381435486270bc2539c31a96f5121615b4098862b0a065f8238bc0170c6a3fa432f87170bc2179cc708627160d1c5e32f94e51936150e234854300dd03be031854f01de357c38b8dcc8e331c542d78781103d1c5e1f98693920e1f8c64e875111f60d244c28c2c81df06e407786130d2636f47038df12b9615aa349c06307e600542a78921115e1a4c6df88951be623ac2a4972909723774bcd8b150e0e563a349c54f0d261c1e2f08e3309de5aa2349c92111ae614c8fd82570ee21dcca5e93f307aa326a309cd5d1ade5ab4239c56b1ac903be0dc8063002a153c31a80ef1b7a381c6b683f3124222bc03c8ddb0f4a17f438a40ef802a06e4031854f0c2603bc23946178ee247ea239c0630a9e22546b789491242380446b873d03f353ac70240ef81de07e464340ef8c6a1e9c1c387150bc2614c8fd82570ee603bc1cf41f9920e1f8c49088af0c6a3fa432f8c9b08d201e44a49069193e329c65481f908e5184e31a8fe90cbe0fcc4b483f71aba35bc3e28aef08d21c846b594eb11b2238446d88cb116623dc03c81f91ac235a4b77938a83ab050ca2541b98a9e018c4d883f3120e1f8c0dc41cb994a47d458641b99bf23294b6781d480c7072c031413f85423cba031cd1d027e018c2a78015037216ac68941b99a2a33fc234872d18ea348491790690eae4724a33413f80c6347400a8d23027e34540dc8d1323a6207438f8c0705de348209bc0170c721e6c32f91312b0a063420d989b0aba14dc09b94e7270506e63cd81b91a365654292c469282e23dc13641b988d21e6c4e2863503721c5468b85e10ade4e9445888df29ea347c39e96f51a4104fe69180150a9e33fc292813f103a23ec60345dd8c0e1c52292cd2319fe34740318d15002a344c2928d1b0fce11a4a0b88cf11ee22a421889c08a4b005c689846919fe1e6c4e2865f0c6a1c5489885e10bf6345c2b795f1294a22c4a3383f911be1f1460394f50e42347c69087472abe53f412b987d26ba0eb2031c01500c614942d5c72323a514962a780151a3a018c2928d251a2a344c2ee8d1508d2349431a87331a3e172481c8d168a4b349467f86131a2631d42d580170f4e1ce4391865f0ab614942dd87cf08ba1cec21293bd2315184e68a846918ea1e9c29285dd9a365e9c2b5c4690e32150e3b88773294e1aea292c6350e2a1ccc39685e11a3e29cc69040639a4a0054691806318ea105ca72864b0cbe19b468d97a71a2e1e5c18ac56b0f66083cc1841a18a92444a037d63d2971018e67f8d250a9e31d40318c0727da0eec5c0406383a2348a00ac5dd002a018c03781a10f36257418a84172b0e149218acca129ee1bbc65382690f36584c5b48315194647442a18c9f17ee277cb7f9056862b1c8c18a45dd83960686037801500c6153c0d08dc31a2a) (q (ReplayFast.packedGroup 6 0x37520c9c0170092011400a865f1fd203be31a831b0ac21564bfe989b0f021cec3af985f0c56494421b406b802e0124022801500d615fc3d2866d210a1ce4bd98683313501ae00a8045009201e4031854f1c6603bc0c9806b085e0d163db8cac81df06f45068dd51bee15bc0778c3507ea2484b6f801707021e0c2418980837b18eca174079802e18ec32f8fe929ce1f143b285610ab25ff493b4049808a018c00a804900f206f413a82cb0e660d121d5d5ed0c650d162a78921121e0d142a7889520d238121a2c707067b47fc6dc856b1bd90ba623497312fea2c0a165c3f307ee2bba13ac72d0089073e64d8ca32e52327a0decdfb1ace37ac1f987331bea02563ca827480f301240228063002a153c32f86350e5a1ccc04c8f69012a01e204cc7a5096e216a04ac0170cbe3fa404c87a70e721f3c39d842501ce1584308407992d237dc6fa8c350d560b1c7ce4049802a01242bf87a50cda5e6cbd98e7d2f6a0eb2024c0490326018c4b4854f00be24844578095325230f46158079185d064e00a804501df18ec7b440a5802e1e9c3e7842527c102664b48921115e32b464d8079193d02566dd8e0500f2376202fd1f51949012600a863b008f50bc022c015014a01140238639230e159464e4047808a37346e380a500c613dc00a860b0a9e357c23580471242235c02f8dcb29d65bec02482e92b520b1c238956e80bf18e426b873d1b92052422e91bb0132515c338938309a1011e0c08dcb31f630b46af8dcd068e133432b4045802a0114052804700be025431c918700c625f4418854f002e4614a7b83c10bc218e48c3879b0aca47440778131028e04ec9f980332f3e15b4123839a81df005c28a83a1073a1e241f2838d024e1344402817f04625ffa04cc71f09ae18e4b4891ba812b005c02280470f36025450c81bc812b0254023854f0fc223dc113894f087d02560528047002a18e48c3806300d70fd42b28bf680bf3fa409b4047814a13ac0228063002a153c1d5846b008e017c50b8a151ada37c47118b13103a30ecc78891b0f8221f48c2926d1052178448e84fd23da0d1419e864b0a46561495983ff03e6201c1ef405f88d6011c0528063008a0eac00a854f230a53dc2f0806b1ace2bbc6b288c70f82241c467885311be207460c805f171e1bcc6b4814905de11746b584cb23762a44a578d610ada041405681470129017e12c96b12df61af41618d6b0d4a017a04ac90711be1a9ca21879904ae45841c0839e80d7029403183ab0a9e23ec2a78015008a029403183ab08d6011c8c294f7012a03bc2f080991566085427e834916aa1bcc61b894908c211bc03540ef91f630ca04ccdeb161a30d410a834709f90256052881d0029011e02391f51955011e02280a531f611ac03180150a9e02540238c1922d21c7c34b40478a9e00540318045014a0eac02394f7013263ec47d8c2e813315fc33684cb031e037c89895850e961b543668878808f11ac022854f00c602941d598fb002a02548c285e129ee15bc9f994a5008e1184035c45d0a9e241c46f891b11961f8447b84eb0c163aec47d87510a7e0d248dd8aaf18721bcc81f9863186e0b2c44e8837110a01aa04ad8fb0756359c6f58c35068e56a448d87c1121214fc93688cb10a622cc04a8dd50cda132c0c791311bee1d2c1638098812b63ec61a85e3274a510427e845d0262083c8dd952b1bee025416382f8814b0114031854f014a11ac0778dcd1b5e3714b6a81930c9646142f08685119e234c9f187e3090e2c120c9c0ef1b9a11ac6e28daf2daa27e4052804500c6153ca7b8ebb07ea0fdc6168b050326640437d40ef88d602940228063002a0f54325866d0aea46142f081cf08d20f74b1e88cf08d2192c29280ef1ba622c42b788df2dea53d42aa45758a9e37e46db8deb1baa15242f18685119e234c9f187e3161a121e113862287ab01148e88487014a0114a72846b0f361eec2f08c9b07aa376c2928dd287ab11a42b795f12dea22c446f83d529ea14942aacded0e7a37ba243c0a5008a11ac031854f1bf236dc6f585491bf228343cd87bb29ee3aec1fa83f7186a2c340c9864f0df511ae0e1804481bb4e0c31740a5808a018c00a854f01ba02946e68dbd097a35b41f9846b1be2248445797292dad11ae6de87190bc217ec1eecddb0ade57c445888df07ab5bd4a7a86ac8373005c071987d29f903beaf8957b1ba5029606e804500c600542a780a501de1f8447b81b9133a36ba0dcc0450fce06e218ad73120d237ba0dcc54f002a018c02280dd014a03bc3f088f7037235741368d6483730054031804501ba153c05280ef03720c546d891d100890c5649088d708d252943bb94bc837323ec49088af2be230ac49088af2be215bc3f088f70ea20d242ba8ba081df0fcc4b483f71abe35746b28aef08d218ec3e287211ad61aa435d89a704d903760228063002a153c6b38db707e637e43f088f7014a09b46f540a58c0e1c62022c063002a153c0dc80ef0c7201146e780a508d60374325865f0cda37cc7198ddd0ade1f84a5288cf08ba1a1429f91bb1c0a461cc948c3c81bb539465640a59c0e373c6b783f3014a37cc3f089210f82233c457885301ba192c3368e331bba47b434297f528824e94107853f162a04c422e952b2376512c04a8e05187a0b1c9ee40dd9be632b41f9891b1196) (ReplayFast.packedGroup 6 0x37a41fd903b042a233cc2b40bb826e0e24077892101760fec6b281b51ac502ee1c480ef1242037c45f87970ade2c2c58481df2516062ca0040a59c6637ec6b38dd51bd62c346f082150712615c07788d080c71824719806280f301ac02280150a9e18fc0ab80791ac22c1c6d880bb07f611a439e95bf1bad01e6022863f002a01ac0ab854f00f202946b78895162a0fec0a4845e82af153c6fd8d671baa2c341fd8389009303bc49040458a9e0114719806b039e012409bcddd026e3582024c04500d638cc00a854f0ade055c6b780491629055e2a7801500d6055c1c480ef124208468c380de83bf1ecc486973b1ad6180458841cf808a01ac71980150a9e359c6ea8b0d0ade01220d0c3892dc1055e022806b0c1238cc00a80638a9e018c08b861300f204de58383fb0591045e6fc8d671bd62c346db821507f65c7a031c56308f2381c6df8895034237ca022c0150a9e0114035806325de045c6b08b071bb20fec096d7052df5045e00b856f09d619ec1c48923230e037c49087e10f8221f442980ef1c0e35bc58a8c3d068e200410782112ea6045c9f985e10d3a1a8c334855c822f04c410c96cb073d03be2b785e72dbd037e8fe8aef07fa3062066c65f27f9018e03580450a9e018c05280bb9ac22c1c6d88dd907f65842052c0150a9e029403cc5e7071201e2052c54f1ade22547028b1507f641a203cc56f0f2e5b7c0378d5d0c022c0a031c06b008a153c39e87c50e42029403c8d611b6211a403140798ade179c03c40a58a9e35bc44a8e0123fa56fa03cc0791b7e35748fe82c880f311a4a5291fd0a8635ba035d1e30029018e3e2854f0e7a1c846eb8c2f07f256fa022c0150a9e37ec6b38dd50ade179c022805f961a01261c496df0c0101162f3856f002a153c0228db70712461cb6f8047ad6a30d2022c0150bce15bc506854f07121f14b6f88bf11de24841fc8c3502ae1c846fb80451bc2197c0664045a29e062c1f782c30e150056022804900c6474400a873913f2017a00ac0450092018c39c801513fa017a00ac0a5002a011c31c80450092018c39686350e7215bc05d85e3022e63a402fc0170f3601e2023c0452676011402480630e72011c4fe80170f36037a023c56f008e017c00a80450092018c03580a50176178c0778117802e48bc3ae984313e25bd450940ef802e011402480630f361ce4c7480df8f8a53dcbff87630e6d02ee6f78db50706328a035cfe90e5a01aa052c017141a018c02280490f361ce403cc0bb2ffd01ae3cd87390cbe04dc3e78733014a025a031c06b1b8e018c02f82cb008a153c39989591b9101ae02f8045002a01243cd806b0c7201e42bf866d0e5a561439980a50c6657b449e4079802a01ac31c807900c6017c16580450a9e1cb4096854f002a018c022804900be0b2c03c806b0c6a18e439680ef0bc615bc024854f12125294459846902c2326a035c05f008a0054035807900c6017c1658045002a01242a7827501be58740778117239e073c6b08dd9174a375c19f881d185d073e2f1856f0e460b2c0e78d6b171e35a4354965108ba207460c82c704b2415c46c88e31196214c38682fb097214620e7c5e31242235c0ef8289039e2c3c7b482150ef630da0e7c6a90bc615bc9f98131039d0a266fe8f6920ae30e20efc5e30ade4fcc0988baf175a1aa40e7c79922c20e041cf81bd84ae5bea08bc54f002a018c022804900be0b2c03c827501be03bcb0e91cf022e04b66d896111bb10496b7a8d6a822f178c2b7854f1242529446b846907a62b6c82b8f69185503beb0e8d651bde0c543998ded17520cfc09640df802e1e6c39c865f0e2a1f3c8988733014a617c04b85850e46156c2dd838502e607fcb1193bd0a3612ac221847e814b08140d2858710e5025e32f985f2ee618ba03cc049024a011402487331bea00542a7806300be01e46f582cb0ade178c3cc82751bee1aac9f9809722c101e63cd86350bb9017e022801500921ce4031854f0c763da402f8dc700f218ec7b48c2d0636357c3e08853285e372c64e9623174609641a082f680bf011400a863b1ed21ce402f8079a96a01e420b808280f3005c11394b50836589202fc04500920054031854f00be09d49a0807901de18ec7b4879b014a15fc336979b2b0a1ccc06f8e7d2652538a052c969022e2484457961d037a35846d88dd9014a2e920dec56f02c2073a08bcc2b2e5630ba077c63b1ed2359461981bd1bde03bcb0e8ba881df0cfc39840a584b20d040ef955e80f3005c31d879b0e72197c7f4872d0f9e4f8489880a5040a0a24a7e83850c5e1614aff406b8cda1ccc04c4049802a01142d58017008a018c00a854f009227e46e3811700d62c141fb8079120e1cb46e5833d0f4a19b439c989b0e660dcc04c903f0f860b1cc114079802e27e432f80ee80d7045c31d8079037a372c18d806b067b373c6e08e332eb90c6e1fa87c50e4a30b208bcdcf1abe0fcc08b8b0527c624340c987070ca5064e31a87331b9217148ff406b8cfe5e6a024c017008a0054024806b0f4a19b48428739313602ee1b98ab080d7064c13a806b00920114031854f1c660c6c4be80bb0aca0d1205dc97d1c66153c6db8b0d1baa37dc61a856f058e4fcc9f580ba8637532418d83cd067a36fc6ee973f1c090cf6490890f0e660cf21e6c3f707990c6e6fd8b0d12fe))) (q (ReplayFast.packedGroup 6 0x478c399961d0712153c0b089210f821f8446b88af1102233c03184b709a20854bfa864b2b0a0ffc21983412bfa2fda268cb0f20ae2aca25bd6dd174d058600a879b01764cec31c89230e76039c0d0854f1bc230d42b8963b1166058465241a18abe1c8c49183890342029c18b8cdd2e1e09949988512849b5c3c28940639bda377c3ed944280bf011c02280492c3a00541c4854f00be018c8f184ab01be248446b824d0afe1cccaf186a5096e11a41e9861515b512de204892f0d7d12ae39c80bb12460e243cd87251ed2068439986490cda1cb42bf95852bc639f4c8183e70622097c35c93731279018e0358063049b19243e2875729ed018e00a866d00c5017e024879b008a00542a7805f00d612ac49088d7115e1ee48d1824d0dde095c234944315b512ae1fd872d160e2c0cb9f8b1080bf00542a78dd50ade01ac02f4017802e4652244c0172ffd121e00b8f808907005c7bf412f802e04ba238c0171e5111be00b8f8c88af005c22b40c1802e0302125c017049511ae00b87d088c3005c48b445f802e28a209ec0170279110e00b8582821f005c087442f802e16a2206c0170cc10f7e00b851486bb005c1ae4323802e0c8a0cdc01703350d3600b834c87bb005ca7e43d9802e552a1eac0172e9d0c7e00b831e83eb005c0fa43cd802e12221c7c0170aa10e1600b983e801f005c0074027802e009a1c1c0172f5d0d7e00b95a686af005cc4d4345802e0d5a19ec0172ff90c6e00b9616862b005cbd642e9802e566a164c01730a908b600b822c8513005cae84275802e428210cc0170819084600b979e83f3005c2ae41df802e5d820ebc0172c49073e00b97428383005ca3c41a1802e4b0a0a8c017268504de00b835e822f005c49340e7802e039a019c017006502f600b91448093012402380bd022e005205ec0bd008a005439187c50c72478c2a78137162a37a41fd8571034104de00a8045008e02f48f1854f026e037c49087e1121e233c8ff81c10c961cc4bfa870e826f00542a782e7026e0fec3f088cf121a47fc0e0864b2fea1cc209bc7230f8a18e48f1865507b102f60248047008a005405e806b02a23db4b5440bd808e012402280150a9e01ac09b815101be24843e087e11236243c4578829119e232c0e78c3d1be636fc44a8b15017a1fecb21963f2fea12e40c5856d299e37a20e7d1ff0382192c33682e90c9258fc2c8942f1bca32843bb870883831cccafe8ca682a3005c49183890f4a1cec39c87251ed21924336857f0e661f3caf1842128f239f4961863307ce649c18986fd31a504de00a854f1bd62c341fd82152e8a018a024c04500921c8c0238e33002a153c8b481511bba2c1c1fd813682a3012402287230f8a18e402391691c66153c0a88df3162a37a410a83fb2bbd05460238e33002a0114024856f02a2153c3cb81370e4645a41c483fb0e5a2c44b9e87b282af0854c2b404982a2011c7198045002a153c035804902ae04dc6ee41578ade590c09b8dbe80930fec0248b1482a337ec6ea80150a9e0e24077806b0c022c32023c1c3008a00540238d671ade09a44eb8d5d08d202946b085c90e6635a2052c0170149011e0358047008a00542a7812d04d2054444a8ddd0ade055c45888df0e5a07e20a8c269025a0e240248921026e22bc0778db108d2054431a8dd10ae2055e49f859482a309a46d8942f2bf65c14b06413787121f84490890d01de47fc3998dd680930fec5838b030bce1e5c0374047808a011c58683fb0091029633193590bfa10841168561014901266fd80150a9e0e2409680491ba904b600b83890e72198c9ac85fd0e761084bb09479014b08cc3504063abfa3292023cdfb008a190411487e51baa00542a783891ed203bc0234045808a37342a7806b1abe2c141fd8692808b00542a78045014a359c6b680631aca01ac57791e1026246142f085ff0a4a35846ae856f27e6037c0da881d1ac5029602280150a9e02948f08131230a468c2f08257025a005402291a304ae53dc8c285ff0bc2478409880a5071201ac031854f16162c1c2b7944127e622c406f88df136e413437d873d162104b61fd86010a564fca05dc38908423f44ac240a580d6018c02291d1161a0fec6f580150a9e37542b785e30341019635a96e480c7070c022c063008a005403c8c8680c70294032806b00c600542a780bb162a37cc1fd903b10fa0fec70387c110a608541c48801187a1c9cb0282d9025a381205dc0a500c6011400a8137022e02ea09bc06b008a00541fd807915910296022801500f23292032c06300d6153c03286130a9e01ac03180650ac611e40228015014a381c6df8895162a37cc2a492d70fb2601461e40a5814a045e03c96a880cb070408b4063808a005433195fd190e018c31f80450cc601ac10880152bfa153c655863f11f6461c5fb4063802e011400a93590842107c33181370e32018c6b38d6d13ae35746b1846903ae35ac39e87431ad2039c062823302a1018e09b806b008a018c3e180150cc657f42a78ca51956005c33195fd26b22b241fd8601120e3aec47d88d71936265c5fb853f297a0f5c35086a50d1a08cc032800e826f17f402240a5814a150c1fd8b0281775c14c2940a58f6e01e61c7841d2805018e33193750a6216ba022c0150a9e011403580791c66018c31c80a5026e02ec6b78b151be6) (q (ReplayFast.packedGroup 6 0x184e7bc86128e0f0bdc379c851116102de05b8d890bce35ea365d60906251afe0c281070305043e120810f2b0d155e2af855701cd1ab606980e3047110f63d3842508791a5e1fc83fb15751a4e61083f51a111a0e61183f51a1519fe8e297888bf70fcc8f68a6f2609111e22385fb07ee0ff460246618062007c13345538afe154a32ccc7b30f6544a329c5790c6e18be203811f0c61189e05e878a8c4b0fec57146238af21e2a30ac173076d184e5de85eb177d182e1fc8c0c8c0337542f38dc68bf70fec22345dd8dd2175a2e4c11f03551716119800e8b5f198c23845ab8c6a1c522d4c7ab04fa0e4c2ba831e87270e4cbf345a78e921d1c073450b8f4e107428586548b4b0f6424345918b0a4fe22c3d3732fbd160e0c885a68aeb098c0f24571870e47c42aec1170735155664383bb16d115462b783fd0cf914ae8f08389073609741318523869a04ec1ea451b8b020f5211bc23706da10fa0cac1951b5d0c8e301832289fb156c3e3440d87ea5fe21eec14b20a50b2e1b0920a845f08bca62840d0c4d094639f874101cd072e12882e281474dcc8bf4015802a482405141a18cf20eb2051c0150272009e01384fd0029009e0518027002a052c8f88c86804f00540e583dd004e068400a82cb02961e3428d86370c8647c43e08ca11936328c5fb8c75105206443fd451b802a4f64013814b23e21e343f0890d22761b2a165c14b23e20eec65c8b68839700540e5802703421e34291864523ea50bc37597851952117412b97668343068436382ca87bb009c00a863d0296180cc0385a50f021e242be8269262e225c1ee44739182528a1e6c7a308e5009e01380150273052c09c824a84db2364465971a84b7166c24440278146096c6b68d6719fe009c57782cb079a005428d8d650f1e242446188c711ee052ca0e8d6313be3584a03826d1ab9146e12d8d67004e0b2c1e685190029096e1e69185002a096c27ec14b23e232b212dc015004e0f341dd852309fa146c165825b029650743c78909104e230c27b8ca319422da40c889df19724f2464f8bf70136501c64d452389ee2b2228dc2cb0a3318f40a5955d0b4a1e2422e94b3073d145631e8579283a617c32f95d88a1f06442b996888a1716c48de44f38f460f643c543cd8146005430280270596178400a85f909e60f346b744f3802a17e4279802705961784285878f0a1e14547038df31bba0854b8f91ed1b7e192c3268de90af24ff40fd867f1c09145600a80270596142c28a985304ae052ca024515859661fc8fd450f962a5d74583450b802a13f665284f7829647c2279c603002913b63cd87cd31420384b9744d18b46314c2be857b04ca097c01940998cda02621aac35506c6039a165d467059633fa25dd87d0d3d0c2e34f987d0759015e33a80e6804f015c0139693044e009a0a2c43508bd00860108a3909da13cc7694057804e005402b814506150cf620b943b067912debe5920d087b19a43e7430b8c8a1f1418586450f0215e42be8227096e0772185c645314e143c93a4057804e005418581450c8a1f1411381e309761e04c538057289a1f2421e44bb8c8a089c0ee84bb0af215f425b44bb8c8a089c0f198a72932166c125430b802a051418544b7af9618943e744abaf9642d4906430b804e005432287c5044e078c185843e88e71d1c49244438bd65d721eec38f073d028e8eb8014804f009cb508014804f0054b38802680931e6c89880790759009e00a8761002a053c051864b0092191437591f1073a0e8422e878907160e3412b805d0b3e009c2f093d9194a1e3c36088df12260f746928d6f1c0e37cc6df83f309890f76c3f87b2879b5d746b0432780ae0782138c189030a08740b441b981560782002c3ad000a1f3a0b0c2090bbd028e00a8645029e1bac1ce83a100ba0e2c1c68415070a07ec0f080a302c21f5a051c015029e0e841ce87830f121bac02e91f13202028c183870101021fe4c1d947f16d106864b48cff07f2301a0b0c14f0c8a5e141318385004e05840fd80cf01620782039c2b300e5064e02e984882c3053c013827523be07ec906404980920052092c0d501c2038c10281ff03720f7428598b080f3038c3a540498c8a19640a2860304521a7431281dc808b1ce41e64015802a0114023c4112d360e24535839b31825a4c17f8245064e0884118844305bd011602485e1230a153c00a8045008e371c02481251c6601e464e41259abe373c1348daf23c62c141fd87e1121a064c6e1821f0e5a372a024c0471abe012400a854f1b8a478c58283fb042a47b432595fd193901260e1804880d7040c05940638d4e017e04d82708093011c0228d5f1b9e12ec486854f0fc20fec0358b04808f018c3f380491ace011400a854f0712011c99d86391ac615c4092805f2df65c949f941258092011c0228063002a4cec31c91e301761e6c39d89d701be1ce40d080e6808f005402280491ace018cb0e8b8f23c6153c6ae8469008e037c60c96431242102412c88d70b1d011e0248d5d002a01140238d6700c6478c2558d610e5a15bc09240638092011cb568d6f1ace011400a838908e6357439187c50c72358c2b88779121a5cec02fc72d1ad5012602487e7002a0114024879b0e76011c49180bb00be478c99d86390e72039c0d080df002a1e6c05d933b0c72248c39d80e70342) (ReplayFast.packedGroup 6 0x50f4018801f0d62095c09888c1096e41348ad88e10ee61e4c3cb88b3090e164c32a8cbc912f0be41309901300a612444b944711ba25ce00a896db1561dccb26496992c230741fa8d0292c30fe41f98c0a92bf17cc00a495d958e0ff45fa495198e60fdc563494795ea34124a0cb27130e2cba49ecc1d07fa2bca493c92715e20ff460d492787f20fec55a48c1918230941fe8afc91830fe41fd8abe8e971d2c68083f715e1225e44b8d0d07ee2bf244bc3fb07e62ba23a5c3fb07e62b7a1f0cb1d00de2c9a17cc2f932024fb4130984907c2234c3a5872722a632e4098889687c30be44db8783197260141f08fa706c20f7c21f870503a63e521f0c2f90e9626dc65c8131300a0984c24990127da0f844528897802a1f1c4938896914b17f49ac866325260824c2643e185f21d2c130984932024fb445283e10f5e00547198926914b0be49f689510029212e8fd85ed802a17cc2f68cbc8fa71c9c05398cc8eeb116c3c086ec8cb3446c89384a51ee9140e378884b0dba0ab422d8503018d189e3c487d330bd185e07186588c071e8c313457d858220ec9cf8f9485f31ccc17c45198f1215f42bd81cf073d105e2308813102d0be617c97d3082e0be41c3827d2402180c09a851923f6227c3c680152bf640a42f68e3a8c07582c1c387ab04fa0ecc1ff92010f1a246c93686031cde47ec3ba879718ae34fcbe78e808c07582c8fa814b12be0e5c4a342f985f23fbc1e682f90272105c4a0889d0c2d096e33a825a80ef01dc37542f9882e0be41f08519113a47ec00a85f31991146619186030a322a0a30bce6f23f50f8644e88a523f50be629582f90bfa4d643a38663252624f444542f992ba105c295878d1236241c936885112c20e0446088970c2e095c67c8c01192e320cbc28981058e0f8456b842b036e0be24b0c95d082e0e6c12b88c10c2d257620b85f90296503470b83a108ba095c8cf80150c2e17d474c495584ae456a313c3d90c4d225e3c6892123f622bc3b985931991185e30b878d24d633ba20bc7a3112e09f44aa84f7070e0ecc20b841d07fe2584c27895c92c300543c685ed0be65dc452e95fb1c6a0d1c44c84ad2849257e0a5940504ba15d405e85a892bb1e34c2991fb0eea1e5c69e8c55130239d24aac1cd112f1e8c44b8fef0b3624be3a38488912f225c00a892f12a325544a84959829604ccc0349518f1a47ec490879711ae1a3466794ed12a1255600a85ed0be625464d18323197924be44b8015227624ba4a7c789102607c2497c78d128a24343d987972d2a5a344978bf8929b1d8440b84750dd525163c687e0912f14ac44b89419fde24fe3a3825a8a57248c29548978f46225c3a3866326b217f41d6943b0b5e24f606783250dc1225e44b80150f8e1e3449091fb124e235c3b8978504ae1af46708c9117f624be1a39426924f1e348fd8773124e24bcb268cc1191622345664897802a1e3470b85f927b215dc0a58643073a0e842d0825704c6117444b84150fc2467cabf88cf0c9633842fa9204927304f40e783a092670e2499883f104c6504a0f8c38b027a07c4108492f99ca2b544468c94924f3384569888d1921249686f931f21910dfe3d183df083610643a380e704560dfa48bd03b198523ee81d8d768383108420f81c091e747ec3b988f291f33e0c6bb488391061f3a016c211005923ce1cd839d04ae04c4c29867d19851dee3bd8a9f07fa2d42477c8ef15ca0ff460748ef87ea0fdc55d48e598960ff459148dd91ba2b941fd8d0891c7238c57583f51581238e1fb83fd1829234e39388d291bb0fcc1fb8af886ff1e8c1ef843f0e8e0db419e402d859200b42df425b8f4a096a183c30706fd234e1308361300a26dc41d83108ca319448f048d1846a5344464d5670412061a462cb7b192d230e131948e9113230c4448cc0918717c42f58cbc9183339c2f88cc8917f33142f38cd091532c8c4c38b2c914b339c2f58cd491474f6c9ac48a19986179c667489f9ca6179c73b489d8f2e335208ec189023a061a449c2090f9d22463ca8cea9113179c66648858236222243dd39f057521e61328147282515761c4855d23c121bec9182be8ec72ce462e8e971d0a21bc74a41d78e72075a341c68307f20fcc60841d7808a033c11581d68d271d8c34945538aa619b41d647df8ee61e54b598cb52c8633aa34bc7950fbd12de34b84b715f121de43b8abd07ee304243bc3fd07ea2b9a439c7b715420fe454d485b99c617c4662484187ca081441bd4350739207e1fa8d06902f0534131825d00d105361cd83a1029a0842404c20d0412175a034c21100d20e72403c80707f20fcc5f9480798e60fd45fa48018712468c9e883e88fcb08840c347df8f2e3342387c6350e1d1b2e36583108fb7040418947d98e4e4d223e9c65f07ca1f3a3e8c211027a0e7225bc3fd1841067625b819d0cbe0eb23e3c7af2d5108be2fe822e8f6f0ff41fd8b528f0b038420790268ef70fdc1fa8a9a8ef317b42f98e348ec70fcc1fc8c0e8e970984c02992710760e6a3a0c4631c4d1cfe65285f31985086620782190e6f08c40eb473180b2478238bc49304210a1612182848e2b197c31a8483278618aa387c7850cbe2102212c425255513863a184e08e1b0a240f145cf82ca173a385c66d27351c2692d8b608d371a7c0bc869a82a310ec34e81510d45)))) (q (q (ReplayFast.packedGroup 6 0x32a41ac8cc72d8a12069a08cb686b30d44669879719ca17ac3d9890d0d8e2ffc8f18c81081a33b2057c8e5015e0d621a8c4810f5e3df444b8ceb0f2a32442c6835112aa1ec439f91fa8f632614403448189025bec12b858d06a2468c452839a890316341a885fd12aa120431f896c890316344038997130a120464487730f625bd2403d7590b5d12064cb89853156321a1a8c9550f5e1e344a88351199e3df466188a10ade225c3d98ceb121a1aac481897f07020984a1e85af122d0d461a8895112aa212c4a8858d0f1a201c2d7895d130a323424085e729710d464a8895506a2324445091fb07f226145fd435192a225542c6884b119a16bc328895d130a47846468c89026215bc1a848cd845219040a1978503ba095ca2a88cd22b525b620889231115201e0ea880692ab25642c648238aa644ea2c6c78d12aa16344ca87e11242243446b898d104624c6a768014904725542c689950f1a1f8448687af19160eec4c496a90f6516364aa89310f1a25b44ce8823191e33841dd86a92e3a26845b9891b0b1a1ec4c1689b6904724c44aa896d133a1ebc2f889a1192226bc7be898d19726404c0289b7121a04c40a38ad318fe208c7d78211010e33624d0d6fb23f6095c3b983a1026219f24cec78d1916267c66083bb16da242465c9901300a26dc4138131028e2b3463c8faf0422021c65f496d932e261464785f112d926163d783fb07e60eec4c28651300a3dea4c2c143320226124b6cc9112da321a4cbcc8b07f60eec566990116d92556498878d0aa6254489d87b312aa24343f08995900e16ba4c4cb6d112e5aca4aecc8b07f62b324a8c7970f5e3e2c44b86968fbf1f7c8fd49318f1a24c44a88921121e25744c4898d8f5e3df44c1889723fe33aa4c4c95d13120eec49889510f5e5bec12b83a102625aa48fd87df038a225c5b6495d8f1a24c44a88921121e242441387af0296475c4ae898d132a2b4c6708cb31efa2fec63f88970ff633ac0c891ff2cda33624cad6fb04ae61224c6c78d120e237c6448c912eda00524aec14b197261240de8f7c92a326348eb86518ca2254202fc7970ee22fe434b8ccf19622b3c02f889716dd16be2d7895c931b26241fd8ad115962b4c2468acc9313323c6448c911303123464549318f1a050c4988989120e21441dd943d2f0a47841c082572df631fc5ba8cb917f6260421582f6931324c40a183f3100e64041dd8985a3c22d92403d1e3100d260eb1b8cc2926332246488c8f091a322c8ee8c8d2d2a17acc7e8465190d0fb648783ec90bb024404680cb01ae20de1be8312880718d420140db8afe1e9406d406f8bce01ba1e5c72307951c2e31c870a90134e3c41b45538c864f62294c7a50aa50f2e2fe863f09fa156c42e85292c4104b62fe893081ab04b406a83ca825b1e94331812d07590f2e3d287390e664d642fe80a5252622941e5880891f75ec42eb481f92d217c4305c81f07e6182a0eac22903a91de61fd83f90cca179c55c46258ec2052c2bd81f1287918063bc86008903236c240904d0ade095c47d91a30c49120635488db120641341c0848092ff1e342b798bf120523e66c388f892ab052c3d78cb9309225547be4395872a0b5c4bec3ef32160bd240fc81f183d25ee0f8839c92f318d47b442a580b2553a03bc077279d019e5eb8067054925ce70585491c89257e90a986d27a525069e7814f0fae1baa472c72501a20dac41f8310812b323c64580951925230672b8e0f1202372a1f0c3e1167d20c660e8d7f06ea340a409c3f307f230223b5cc1b07ea3402382c41101b2228a02bc67700ad1b86194828a8ccb0fec1fc8ab68ca30fec1f98ac48b5f0fec1fc8aac88c31184b3141f18f1207c22b5c3890ca110463d285ae867b104419e448d8be215aa079c0f30919189e3c186268cbb19943704599889a16622bec03b1ec911863b08460810f18e44184085810e02121f1c78d1f1d0e961f18704824f0e94093457b8af6204a1f6c78f124107163b581c485d30ffc1f641f392460ba2003c1f3000d0efe390950c86ff0a441df431b8bfa0c6a157d69b2d3909c644b97d3112e230c7f7802d04e2178415787a90b02124c12d85d485db5e8432e85f518910abe13888971fde04e43d783cd1c6509c644b8271055e0bb42958fef06fd0be63e683de85db225c138852b05f204e417682af912e1ccc4618fef005a124c2c087a9027232e416588d3002a11e42b1864f0bb605b40634271912e230c7f7802d005e04e43d7857d287a050cbc28227115218241388183055e049c21b48a99fde0f322bec89705f204e4454857d05db251c176897311dd15f644b88c31fde00b435881390f5e098465c89b706c20b2c469857d002a1e2430484790a0625d415b48a9b00a468c8f0895f04ae04c43d9890d115a22a48ad894111820ff461c48a991ca22a44c383fd18a92306456894111820ff4a668c4c85db25e41fb82ec92f32b841fa8ab692bf1e5c5fc83fd159d251e4a383fd07ea2ba24a3cc1307ee2afa460cc6707fa2cfa2bed80506c226dc13088d30af9225e17c88970bc223044a38447287a1e248ed895f12d1251e17c889711820e2429591d7287a037cbb883f914b923061309901300a61244af94468c4b2bd43128946912f0be444b88c1088e47d440348c1912e0be449183890a56475c32891a323c2) (q (ReplayFast.packedGroup 6 0x43145ee461fa1a6187c01189b106420f1c43289108c3f3cd47788f011ec625447b742d18ada18e430f82d10e1225742a289c91c4e195c62147098a8e152c70f964d1c110b4686989c711ee1d4c38488e505a226c47788f011ec64ebc7b749c791b622b4826859313290f164da879d0f7604a421a89c3073204c41959269067625fc2f082570a9a0de418482650d9a16b4998878b0ada1d1c497802b138a0f144e788f7138e1d4a4e7c8db115a41342c98a3a938f151c2a58a24938b29144c68a8293870e74093817e825326d43ce87bb0a9a10fc21c8179073a0e9400a879d0f7610fc0bc8439046247848f889b9137a48544208129011a003a4d3c467177d04a63ce87bb087e05e44e18439046226f44bf8129085203fc8c386d5001e269c04989ad004217c4512854b1455270e23c91871383143407f49bd81b224ba4dcc79d010624ba4dac54d0df526c614c8023804612bc25490b88047008c85f4039807200dc00049ad9d9e3b542508ed081933b2c79a80f10191269e32782a1053243a425790ae8c2b47bc1c387a10c2924ce7a184a11e8903267748ef91e62032479c4917857e14e421c491392fe25b22a6c01512fe153205cc3c710be219491c87ef2a7e01c407580b91f564dac7d648e3895e12948174763878e21943f7953f01d6238a10dce0d078e217c40689030fce03b410d45418a8210e2327cff3134d186e02d805d074117c67a48f011e7e00fc76f454d8a9a0a3421483c710be218c4328867101a21643f794f70632148615984cf8a660d5e0bd83a086330c648c2403d807a3f7218cc59b118647343da864f12da133c394831905620e6c9ae83a10f121e1c1c58fef2ce61f1416483e50c9217c430d84d906ad0c66461859b0c9e02b48e6828d085210fc21c822102f205cc3e291e1073a47c44d386490106488442087890f0e08443f382030be2466430d84d90ec6039c07883190a4117c62f88632825304a421f44cf9186166c32780ad0a26024c01684cf091121a601e8fbc8a4314847a28eff1e7a00fc76e45218942148477688691ebd1f9e762923b1d8d1d8e86990e910563b522a6c28d08520f1c430885f10c6219444d880d105e1fbca7b87e70a9a0acc15a95b30a65153623c87630c7214148c288c308fe112c220802b08f2234c2cd80ad239a5d8c14687b5089e24cc1c389a90a991d8e23c9371230a230c23f844b0b3611e446980ad089a1104017802b239a5d8c14687b5089e24cc1c389a9080e15363b183a1026205e40b7843f0676153407588e30afa3f042548fbe91c73ee42548fb68a9b11e4275845d08523834481821711c6239467389130812394a10bc54d0436085c2a5887705a20e9c780454d8a9a03b476a49039dca48ec77a48778a9624523b1c8c308fe00ac23c89a90f6a234c2cd80ad051a095c1588399087e083c4d3844b00564734bb1845d091214f43b1887711c6240a43bc8770a9626b406288ee90ef21dc4d68e47122e3a524d6c54b1d6e56f24d3d3b501d64cd400049a5aa1654124bdcbd1090a2faa306c111270116767b58e151e0a183473344758b3a11d44bd49a1918e55d24cec78708b5265e5dd84c317b5265669882c718952636233960329d9262690594d1065608d4be9841b11a245ec08483a1028e02047f783cd2a92199c9ce86a0930b0b1c628497fa4166054303853322f623424b6c53112a925766f88e4b2c9a3a624aac92d2b8a10fa4a8c32101912456b7487548ec70e741d0878907021e1c12b863308b6117448a89170ec6352248bd64d2e2a398a48acc491c8a3a1c6974913a9d6236445d890b1cca5c0a485ce3b1a6e277c7204903adf6394cac18e7691cb2d04598964f165123360468103125d22863cd8435028a5cbc4ec8a2a90972f145f3964f179d208e09c8e5f12ca011c6ac4807900e37646e585e31bdd201e40395910bca39b2403d5891c911fee0bb94c08f63473430391d1026205e421f833b05624d7467c873f1cda392474e866f1d2d1cfe2a586110eaa2cfc59394dd11ed1b9e2a58e6d1c923a5c35dc4672dee565a344d45725ea05a4094817e8c23152c3aa88f7115a1844a208e51118e011c69a46119c72537473a45f1a8a6116a2f5c791120e237c23386bb0eee52922c6c6a7121512d624284b4899b1e9c2d544819afa179c6c5440d887a18d4206865f01ba14dc2718097005e0692206c41d11f90fb621e87470e9207e430880e6870751741ec838286b31e543cb8d8c86a307148fd405f86a21a3402f8351192a02ac56a8ce507f60d6466385f107762de444b868119e50d6667685531046334c3cb83ed0f65017e1a88cb701562b546728c9507f61e34676848d198e052c1ac8bff00be15dc2fc86950b42336c22e87c1233e20a412b87fb2826603202fc351192a02ac676835919ca2b541fd8cd300be17ac8fd4359996e33942468cc7029632e41ac40ab86a21a341a88ce50156334c8ee8cc70be23254676840d132a1334c29440db2020d661dd8b7881570d4467285eb0f2e1ecc4868359196e33b40558bff23c6103464040ab8e4e02ac31286e7198d0d661a8835919f2339464a84810b1a334a240c5490f2e17ac3d98913122a1f8c46a875508621a221acc35109020d4467283590b1b4774663848d19d914a69ca852886b30d44669879719ca17ac3d9890d115a) (ReplayFast.packedGroup 6 0x202483780a106f20ca48648299243d028671986091fce3dcc1738265061202843e2847f08f2141422484eb11e2440a08ec021020e1ebc08e827104ba102c0c383a90826133e4c48e3287530afc1d4843688270a3421482a306b61004492440b823a098413180210f5e1824a6889c30732102c23c933122a618fc28387cb0d3d102e3d7860929a2482c1ad8271020e5f4c00a8fef0836221c1bfd52103f21ca208ec37f13120dfc0c480590042041c3d784291c663dcc08e954f25ba437c8648299263d047601081070f5e38cc7b9811d0312061c214825f099e10dc87c88c9054261dc205841305ca2492267c2e70042041c3d78e331ee601641cc92691fce028423f8479266211242759103099e4e7447844cf8f562a3493e40a19c663f9c7b9868922321fac3fb80a111ea44b4275856286ff008408387af0c12482ca68832b13860e6402c813b06fe099c1bc92dd00620444408847f092f126c10d437f8f5e1824905825f22aa0c24a908479020e0dfc248c88700290dfe23c801509ce1b9425c421b89ce0052083c7af0dee09c43804021820e0e8410d817b1312041c1cd83a1028e086c8d1817730e202040bd80210a0638cc21f828d0f061e24214835b055221c4492421b820e4d7401080150742051c098839b0716140c1bf8221046208d40bc8e3304360b0415e8fef06b64b0416484910515086e8548f73053e086a1bfc10726ba00841cd838b0a060dfc16082bd06b61d8c145437fa6ba00541d0813107360e2c21484972ace234446480e11c66441414190a906fe432224bc5e10c12482c940828f04371c245e34107820e098c1308497241653448bd82a323662624214823529a2270c11b80ad0cf60a341e388650fde218c417850302de011c20d8809043603ac7d48fc91f3222e47e944978852041c14683c710ca1fbc43188590042098413185031c66182424b8231015a20ac0bb917b23c25f34267482b8c1238cc14682e88ddb0d6c0738491892216b44784497a982125a369c4b90dd9133e7f390df105643e224bc0210c12041c2818187092e0afc21b98771191125e01086091c6610a4083828d078e21943f7850324d20ba67b980eb1fcd041e2818021092e08841188107046a38cc3048f7305d243e41508bc717a22ec4b278be885d310d417593d3220a437c404906f2f220ba46928d412c9e354224bc0890da6212c90594d10656270c09880591312008428185e110d2099c1bc803101a6044423f849709ce133a434c5e106124554a90847910d2221ea4284e690d3373c7008dfb0b1a36fa425c43f0852008428180891c6618247b9949b21920a6449282ff2d1d1b4e01085030da6482c21b8e330c12270c7b990f902620a845e38bb10e1326345f446d38a060084be992130e12534446889c30732016409d881122aa11e4369481184ce00c412487a32cfd1b4e2f0825704be0c248aa87c52a4218d440886d30dca139a408c4b90dda139c50e83d88da7373c6fd8de92df236fa344ce330c1244647f38f7331b62044896950b0a9b14b449645038a9a1b4c9ae8fef118600b41d0813107361e1c3c491a300421bdc00a884b241638cc304843f02ee0adc7fc85030d12485c7e1450391a611e4281484b8da64d74010854d1fde0e6c3c18145105b0ad437b935d0ec73fbc1e687098c121b66464843a8da700842a686f70566098c158920b0c121b6421f8221002a1bcc23f802b005e11342d48169030a0e6436946f38daa031a36cc54d0562482c4b646998a0a4dc2344cc51131a31aa306c3a1009a05dc2a8d871010115360108700899f377458a8dcf0aa230f225cd37323421012235c6d926e507f60c381fd2acd00862a683b9004253da1e2c299218612a486343b98112133a010c54d00421bea17bc2a1053e0a6484b42178c1a1a6421f4129853e0a648388fbb213a426482481b326ad00ee4d88763006e00ec43440c992223cd2012c291019100863618429004a0e8409885330bc20e6c1c587870f061e248d1935d0a9a25fc0a3817902de59cc21f832b07ca0e94c62833b0daa16b43e6802106f2020c074810305920054220812908f2112c27580b91c1a0b440648291078e218442f8863113620344178903042e212a064c0c91df23cac765882d1e110b467738ef71e423c8c9d78f26817302e41688299078e1d8c42f8037110e3e5c7df83b91f890b4684d84a9213904a622d861f097204a42a588e5109626c44d6891105223bdc0d98f0682531c24670891112a2431414889a680431f342d698c505ce0d9c4de8015125e106c466802b0126263cacc847f0c661c9c4e28129136200845128a211276288c3c882fc8253256c4b189670a4a255a05cc03b053e02e2012c9b50f3a1eec2a6897f025249a416895ad087659cc086839d23e20e3490986890daa4d3c1328015065a043419d879d0f761784b8880e7075e5cbc015864b13b211fc012887705ee151c5124025812629144b888a11362009217bc9150ea629c451b94cd11ed0b4600a8429025210d44e18147027626d43ce87bb02de0e640989269067625fc2f086c304ae15341e280cb019e034c074811106ce553c96e8267076e00c423f846b092e16243e6804710820b4406e84b90c3e2544670854b18d2394c73b8d4f05ee1bcca204951a15a4132488cf2f09423cc2384c4af1362))) (q (ReplayFast.packedGroup 6 0x96a42845a8043009401084290192041c168920b29a245ec084832b26ba0e6c8d183a1107e2054026817b01020a3415a8924820f009406480210852201c304810702520a340f9839b23460e841c58177079e0b8c21f82a9124907ce01080250192041c094826106e20f8c7568c6f16963a0c72f8e052b2e22bc2e3412981121832083c025020e0acc15a8ebc820f00943068089004903261dc8521283100960838025004203244bf94d1046a270c09882d103e64d741cd82bd071614e4138812883e70084064897f05a20094a688235138604ec905835b046e0b2c8d983992fa63fbc46881f3128e00541e682e911e6397a174c2d111e63a0c756866f1d6507ce1cc8785236a1fc40f9837f31de0bd2168d5fb1d06564c72f40c9820e0094010880701920b449ae839b23460e8416082bd071604c41ad828b04e22d2c7418e5f13323562168c021100e032430480251186041c7b982871fde00b400a82d108f2112434c9500850f0984461828d085247c41de88650fde0ba4056921724d20cbcc3b82be8193041ca7b402380460322083c025050e041c4bf920b046a20b218cc69723f5041e01282870742468c01083190a66201c0838ead002a2d2c7418e5f1ab2119c2b783f729490c6601086090f620052143c10704ae00842679185004a0a342148021020e0f1c43287ef10c6216442f880d10ce0ac4905826104c6095c30489130b3610fc21c80ad02f205cc8d991e10c9e251c42087e70be2005418c86e708ba467c755412996963a0c72f856f104502e6bf98184804b009405c812926ba0e6c1d091a311a20e2c38081ef06524a041754129804a02e438080a101875f4c36c40b9a2fa1efa012c5e10042030c9ae839b0742468c1c58131028e04a422e83910106251c20a80b9004a10246e540b98ff20a1c20040258e0204a4061839b0742051c8d1935d0722020c20a838b071a09d40bc816f0f5e181c21d843f06560cec1bc811102060e6c1f2878926ba1e0cc62838b0742051c8d18083059211040e58131004210a437d840b0d861f3405c80248253030c1d081790262468c2f080210722103c0948b111bb2372c4cc8d20881f468c0108947074204c41cd838b0f064d743dc832925020a3c5f78351178504a6380839101860e840bc839b0f061e249ae80210c0e10ec21f832b318a0f9419d83790222040c1d08131081604a4209873f1d5639742078c6c8827392474b8c5f081f119c12c8f1e88172a9c5ef861117d90e4606183a10736102c1c880148817030c1d0817907360e2c3c1935d00421ee4194928108030a3c5bc439182f21e0c01086fb0e02181c21f8367137a104c24440c38186186c1c883e1ae9211fa1c8c391018611e4a7b91550c110e46061861b0df61c0423c847f0f3a00c401582670816627ca2d892e8187178401080c307221ebc304920b29a208d419589c302620e641f0837901a604442008dd9093e372a200c4e7093a1e8c20243e187221ebc30494d1046a270c09d80590732482c19584010186178412f915506121f14a90868b081e005401084e709721e4cbe991fb07c20fdc640440f881e2f621c8c25700420e44267ce051d06397c35d8eac8833119cb7b4391a9ee030e08380150186008437d87010f3a181c20d804712da104c4a397cd07be10644208391138608c44dc439180361e7420d8a8d0722008430386c30852095c2f08131073205e421f837901a603a420287cd0c3e1b9c75584c71cb9106e8f8838730ce05bc1db40c380421bec380879d0c0e25b420980c307be270c20c841b046226f407340c384ca097c1cc813b02f210fc93483090f8a0f64061441394ea29fc52095b91525102e3ce826523c2248c1c4813b02f259cc2ae83d90f1610fc2078585229654221d4ca8d13a50e46909921508710b8688c8f732fd212bcc4e912c85a33dcc88c84af12da44b2126d0bd094a4302061c487049a1922010c02101860b441b8839b26ba0e841c5814702ee61c4040827105c210dc29c82b885c30dc41d08147234605dcc388081051a05ec3d7842905520d8417084cf12490dc63d7842922f6002c9058e330c12432487c8295011209841b8843702ee4784be6892486e346cc492418d85660222061c02101860e6c9ae838b05a20634138834b85820af41ad828a831b00843d780c326ba468c1d0839b07160b440c681ef885208d40bc938702d638cc83790331ee642a40f7829f069643e442b929d21be61b4864434b886a4a04882936d219106361d0814707360e2c9ae87af08520ca4940818d051e0bac23c98f707a653448458fdf1ec20f943cf90608653482c21b8609119106361cd838b26ba1ebc94082eb29a2455431f93910f9a0632175ce330c123dcc84a90a9219223242be91050fd248e440542d1820e0082141c3bd263e217c77592fd1df5009601282d083fb248c1c48486823b23240fe8436818700843d78429020e047411882351c661824050828d04c60984056837105d1028611a86091c663dcc1108429014243e415080c300360bac0b481af25ba0a0a175c42903ce619c141d54f1249030e87c80f5054210a4173825f01860a0c864831d07220d2a141c3370505030e07a82a1085247c41de816b10c6219c819885924b2030c1a540a1846a18247198f73046208842149269086a0bac9e9910521be) (q (ReplayFast.packedGroup 6 0x30c21c833105ba1fec8f0411da25a446428984a12332449205cc5310ad1003e007843e807700f405c935d07360e2c01d836f0e66150201dc03d01724d741cd838b004200ec160811d0e7a1bda08ed1cd0a8100ee01e88c301724d747f7839b07160e343c391a300420db41b0835b2fa2030c01d82bd2c320a2c00a811d11a216b437480c6823b182449594d1031a61f437484e68077008401e88c301720e6c3c3838d0716468c1b097d101864d7401d80150dee047446885ad0de5047601e80b900761bdc9ae88a90c1100ee05c853301720e840b78179007a0aac1b088c306da02b48d1839b07165f441c68787051a008421487af1226473421d83e5290a030c01d8014818711e413a93548077008c01d828281730084396803d04ba008405c80c324160afc08e86091c660a1c1948fef0462088421c818d84a214e208ed22f239a245a061c0b9007a230c08e818d018608d41108e33050e3fbc01685ad002a0db447886ed2ec60b82061c0c3031b00f408e82a306da02e412e88c300421824c73892b021e11e409d83992fa63fbc00a818d026e221a0c6c8190da61e0409b937d09cd04de2988566823b53dc05cc03d00420a9c158920b023a1bdc304843f0462088405c839902d658b47f78250823b4614010803d11860ac421f82a70c2a3fbc01686b504c2166c21c91cd04ba1ed40bc839d23c21e24a4291bf023a11e4c879354823b00f401086b51fde116c084c4db091100f6094803c814344cc7188e61268e3a8a01ec0a100421c742148109026e051c0c6935d04e20e6c8d19619007a047421f843b0f121e0c3c3838b31d22104304837325020ccc164892b015a0a3c2258202831b02840848137028e00840c68231044203cc0fa802904cd06360508109026e051c01093d7087e10ec397875f0e5612740f7818d321e086a0f7c0910432520a0c6d3230d6e099a084c0210142042439586fc82130ad41188221021247c48f098e903e90286050935d004210a41cd83a123460e2c0a38241049a07bc1949281051e0bac49594d108f263dc1e9884103190936380824181420e6c3c182410f71085e39e8020821b0434bf740a1842e0904a7b80a0842f030c12094f70c12043c02c8021125611e439e824d04ce085c0188496849b11e430487212a421242120c021045b1cf437d403d84820b3c2848f68806f016c23f4021804200dc01e80eda2f602243fd843f00fe47c41108fef045900de01b8021026e03b40a3935d07361e0c1c587b9049a25dc138c39b071604dc9ae91a30f061ee40f7424d88524f5c9f8843f087604741b9928107ca1824056828f04d211e4101c3d3031b422c8308fdf0f3e3d82076c021006e04dc076836f04ba1cccbe98916826f0e743c187b9021e088411a86090171043e4e1843a81db00dc010805901da088411a817902d61efc71980f3021e10e4a4e813707c20b8400a413788720ec44e88735026d043e010803701da03cc0bc87bf046a38cc214843523661ccc908947f124903cea64810e81db00849eb8353004210fc934837308764f5c8d98399027604c412b816f01e625fcb90818d290a1d6416591b5040609c40768537067903b6010824d12fe0cec9eb80370f8a1a2c07682e884e3008421f843b27ae03cc3ac8399031a521401b824d00b2139cc8785170f924da20c6c021006e04ec9eb843f087603ccb90897f02de49a419d91b3073204c412b824d0e6a1d6416591b5040609c40c687c50d1618d417493b701db03b4be1911d0a3e44ba138d67d0dca4dca0c6c021087e4f5c079803700b20634126c7652a4103ce01b94f70c1103b60768299218e430c865907b203e16d407940ed9e763d0478c8ed71de6385419080ed249d06361f084e6806f008401b818d007b0e84026817727e2154201bc021007a535c9f8836f0de21bd43048221017200dc9ae807187360e2c2a04037802a008401e962f00e2008401e93f102d60e64461859b04c202b4b1791b3054e1bd4a6b86091c661bc41b78037290a031c3e4933081eb0b44141403788524c6c01b850508f100f601080f5007a4d741cd83a10f121e0c098814705c6482c21f84391c66182411898c5074a0a5c40780ad1f862d8c5ad849f16b100f607a82e3241610fc3048221007a02e68f880b8807b0b8c21c803d00e3011c420403d80b2008407a82e3241618247198439087e0dc413883e12366485c14b816b073204c48da877b007a2e8c1a88bb0807b0a5c2148037018e466428983d320be435481588b9217900de14b874d006e6274235916a806f093414193a1063a01c401b803c84e310fc118843904e21cd437e437184861b5cbde4353afa60472197c05926250ba65d78b55174a2e8c5c08bb10e0e261a165c43b030e0b2c30442e38eba0082168c299263e0ef443287ef01d63f2c2578fce8597081413540f5804203d41d0853302f20ad63ae843e820f19342db40f58042041c21f810923e24784c7480f4846f63a411b410982f24612083c0210dde0da4a4d801b020e47841ce91f1075263a43c18108820f00841b486ef00b2099c1f08031093600541b4876706e6031c0839672852f0a5c14a82991e950a5e79b82a1216509361268f3684e353240074237887e03d61108231045901c607a829706a64a5403841f3a15e1294858410988be10ea083c7390679) (ReplayFast.packedGroup 6 0x4e40818059235e25541cc8059017e124c08b870104ce092400a85cd03e9040e0108493066102fe05f80590732097414b86cf0dc60afa05fc2c10dba0ada001c007027204242a6810300060e841ce921324d20e3410c851308a250b40e78701002a00e619e81f48007042409c80070a9a040c001942d007249a402c80be820700640468093017f46bc2894039a85a00841cd8783071608640a382c9091e24b428981030911000e0038139021200843d48495092624b401c833124d201641cc80bf04be0aa49988002817f0e6402c801b07b20f542e685cb021a061a01cc00700421ea409c801500720e6c1f8825d04c60ac41bc81f480730084003849311860842003c021000e10fc21c87cd046d001e09c823b000e008400bc3730089001e09c823b023200840f686ff059e001c02e8265002a139c174843f230608da003c139047604640f682cf017e04248f0839d1352001c010878307be10fc1188017046d001e1ce838b04ce55c437f926906ce16b400a8021073a1e0c21484e7321e051424486752756001c80483c5007102fe01087a5017d0ba6174892c817f04e41678399047604640f686ff021200841f880bf022e0be400a88a705690be6174892d043502fe1f885810cd65c5c194843f24d202fc28942cf827208ec01083a107361e243c182f9065107b60f687a5004107b60848139047604640f6839b073a016437b802104ba0d341f88329122e02fc10d41ed87161bdc48b83890f06230c19a8399135216b493480150dee230c14680210852139cc87825b028a4eac0039009007300e416792cd03da3ea4823924a826704cc8fd423b803200ac06580d91fde248c04198e904761c0423f821a82331ccc01087a90696046418e839d00b20d14124824309f50c7618e834b927e00821a2c3990a450626491818901050cd61cd838b0dee0d2a0c4c7272961046618e839a82135f4c084410f866a0a7c14c909c821304248e88020821304642b180210212043c7f7835b06da06241a98139068a097413182b106e20de4165801486f3173422a82c886e300841cc8211002a123c16580e70b8608840bf436f90ea3a8a1a2c6f706890d4e08c8563027209cc0c481190ded0ca619485de868b0e6c15e838b05150cc61cd8147042106260878189021109ce23c821a831300843d4836d1fde24ba087c109023204e40c4810f04e64784307839d04320e8437f85630042056400a826503ea08442e1848f02fe08841a2410f8212062408c8139021e01641cc827302760564010825f14ca00ac9b9848f068a17042e987e484e711e4139410f8dfe0a3c08741898212046419883a123c20e7490987010ff20cb429d833d030a0624109883c867b47841d080210b8616f44e983ae866b3c941488f34866304e408481190ac61c0423c810f051e01641cc8331002a008408c856305961b7c2e643318e02086a147c39b051e0e2c940415985d20562084c11902720424198833506730c841d043358ac611e437b886f057e0cd421b801502f207d2198c1091fde0a3409c81190ac60084214852b06620e841ce8cb904c61e1c1c68479002a586c10884932fb2139c06382a70ede14dc19c983d02e603d2198cfef00420cc402c839904ba148a198c0210f520e6c16082b70f121b741984109867a0e7408c813902110ce621b811302fe0ce49ad41098f061e24380810f021251fa1a8c2a121cd043e2b18479002a0f4c0879116867b04e408c8563028e1c0400a843f02f20b2a198d717087d0ca60b785d48643097437b8916863b1c043fc41598cc2126208cc02102320dbc1b4831d0f5a056421a87ad26ba106cc2c431d82320bae1b98369004203240224237846e0e743c4878324fd08de0b581790bad03d607a80228433186c20a4119afa608dc21f84390042248c10c91e102f205ac29d853d0bad0446351869d02224d342978566800f3b847b88ed71e0a355c7b58119000d0ba607280d306f10b8e4cb8bee85a301741f042cfa12612a484742cb91e24c640fa42b5934a5fa2090c2b5024212942579100856b43f47a884a921f50aa6357829685073e846ab84a51f6a000414181b31fd90a5e852851b00650a1e25784a921c10a0e7fd84a51ff909ce37e8563043507d60fa8273096212b47b842739ec212cc88b42718e461f1428282730ed1043e08785450a962ee2087cbe10a8e2ed2010c271021e00841d0917b247909c60a18020824b0834092424d8ec211d437542418286633a10bc52d12a907d688c912d095e3dca0f7ce071b7e15246f9418d8c8a191c23c410f8042089c0a1810e82a3596c23e4133928e456c47741219ea612847aa40218272008208ec61b0126112c3e840f381e64f5a084d8c50871030e77688e301850326491808281875454777407580460a544d88f4521d212847a1403d887e10e40e983a5061d00ee09985a08043008401e803b01864d741cd91a307423fbc3c487830f0e0e2c0bb812127e261c4064817b00ea085c08e81090665047614684290f8610fc0a886f705525f44719892480eb00f406183a1007605dc03a40c3807600f413087dd0042030c00a40ed8126135401640c3a2f6482c0648e330c120acc076873d0186158c23c912d22321284a42912481870acc07680c922f6482c719860900fe098412e804f0172047423f802f0d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x213a1efc0030b5e0f7c1c489230ad601948eb91a304ae2224c298889071233845fd8ad319de333c6618347042a15bcb6f887f08650f7e0018389124615ac8eb806503d75a5405b91fa83a7074c0f58c2884a725f412983cfacce0f1c17a41eb83a607aa1e6cf0f210e12bc74643c781c20b7cc8543c59b560bbc61443bd88d25024a5e43b99b560fcc6ac43738136455a0c4d44703122372193c32706950286050822b22250cf61b98846866b0cf419a43b18ab6462cc8785108427084c1cb817e874b5fb41d243abb1a221ba198c9070faa0cc21d4c083168a2d045948b310d4e1df21d2c5190b450e466a882c718d50dfe35695c486f3210c2f541458242127424d80e501a600c40a24373acde619430b958086e31bdc11d436da6e64684b7e433984c6098432087890f060e341cc83392d760d161a281e086d33c3483f84a520f90d9e4c8901486374e9c025c3070162012c18d4361afa20ada1adc2cb028a0cdc15b4353873209841a5c38d03c205c4b5d83458162033c906433d87ea0fe468840738c82050cbc2822900e50ce632097eb2716196c40b84512b850cd660b83f318510cc6341971d1d650c9635386c9287e1af2190c54b18910c7672f89851a710c6e068886e86231e244ce430f9b5a0fcc6ad42f9920e1024a5288df0b1d0bae40b827b8d6a022613d808885d3012cbf242cf8d6a1ffa166c6b10ee90b2e196837a8593204c3b540c7818e0acc0ca42c1b1ae6354c6c42bfb0fa197215ec77907f207ae1fd8ac2832b07ac0ca9117094e442a0cac4ad0946448a06fc1950f220aa406f89070cfa237c3bb856f0d7a3752154c46708c632ca0cac2a90a9e06546af8b052b1e3712154ccaf08ca330a147c4df08b509e67268e610a92384a138c78f288e5c74adf8e56804b1c844db87870f1217fc3e2864909be009212dd8f9062108be2f0915f1c6508ae115822f1ca909469cf8ec2849321ac45683db0b2e34c211bc9212bba08da120c78f12425bec8cf88d72c8a230210dc7890f060e3410d423b85821b8415e420d87420e6c0a387890f061e1c10642379cbe38bcb808e82846b08aca21947d1d65001e131825d01da1c7c11887870efe1ad41ce83f1000e0b22118c27926a908be23184671c5108ae23284671c2508866a097d718b1086e10d809309be00b210dc9dd080d085e2de83aa83df44cc0f7420d81da1c7c199403b873a1e1c3c187890b3e00ec3e1811d0665080ea188159127107b631a960083cf12dc493854303af199449e41d387fa0fe4580419b81c2033c0a2418f81c2053437b886e8313150c3a541718712084413d810c82c31e3c9354159805e18dc26f8406829b0384067837a828b0decc6e4139a09a04dea218eb28253592c33e411989be194a088c66d0906640c26f87130422578a086c78701120842084ceb52df63aba064c4692b7d02fe4ed8a4914f2178c52d40a78f061e241068160811313549aa40838f1e1e447294039807238ba026ce5329563a2201cce5f1d661634756400f861e0c5c39088708007000c007935d0ff647c2010d0c9052a43e2007c003001e04a4001836112ea32e2007c00300720224001803922f6013c0648021009a0e743c48783042201fc21c8083091e003a041c43f02e205f42ed404d80061fec01cc003074201340bb855101920e6c00183a1004205ec0b6825b3099000e01c91f5000500e60018021045e000c0108039010653240eb40838042474401c80030042089c09c8143048264040bf944b0e02170c2b1827280d3053412f826500d100e601c923d000500e601c80210192075c0014039800650f404180150192029c17483990fae0e2c133805524260e341c480bf02b200848e887010071040e2a586b282031d0472940f39c8a118c70f40bf8006086c9a7822b137610ea053c39907120e34001802106b60db4131822702fe058c4b580e7060e063c32397b681075e1400140719ca2118c712405988ca119c704403d998233844c68ce4802f33bc67c898d1991000e0018235002e000c01085fd30b1005e001920b004200f41b480c9002d00f6001920b0042000c0aa803d00e20984380826522aa0d9c1849439026e00542fe82ca807b000c1d0839b00e2455402c843f03a60c5c390803c80b3000c038915501060e848d1802102aa0d9c16680a7108210d402c84290e0211e4147820280e3032403840a7a9a2000a041cfef00e3000c18d802080b317dc31e8110800700848e8802100064d740f3805927da097c04194c901e601c437e408380064d7402c825f02121c9c9f680210f5a0e1c0f381392662001c038940e800f023400394b080e30e1cb8c819a80b3159400140078126032c06c83250a25000e0018059087e04240038271010650b40538071008a0082053c55f0202144a041c733000501c64918993010501661758003800e04e408480210006040c05f942d042e01641d0839d0f06086428980550422123c19c9385014e122202cc0710dfe046402c91af021a005208cc0710dfe040c010839b071608640a382c9002a123c4aa810d914e07d2038c32100e102fe08480030206001c0108493017e0e848f0839d0f120e3410c8211039e0154380801512da124c24a851303ea170c2de817f044260f411882512469040e048808d1246020c07f8188817f008400384950006) (q (ReplayFast.packedGroup 6 0x32e48d1813d029622240c240ad89be02b20c2c697031247ea09ec05102320d8c130839b071632e400193ed00be1c847cd87af0e860d5433486f7047605ec2b399088233014400193ed00be1c84130831704a203f206cc6732f65014e1df805304dd007e390825b0e36007c27040ad8ce61f3c420863280a3000c02880ad0e56225a056c119015a3db402840ad827a02b42a9800300a204640c2813d015a076406c881f0f5e0b0423697f083b347d41e540d9823247d408c8387030a04f4056819904ee0364001844723e204c40ec42ad854e4d72056c11909ee014409e872302321ebc15685e11c6618fc27e8229046615d405683b0855b014409e8269000604648fa8447030a00548fc87b323fe1dcc3cb8e7b1cd638dcb818e72827b046427b811923ea061408c813d00a2000c2238739059e005433f87a7070e000c8f88131055a4214a77857f0cda16fc176c455065104f608c91f5027a095c0c28003088e0ed412b844702661dc43cb879502c239ca167c6630bfa5e1a156c7af03b25fc416085f500b222620ecc78d121247ec41388b30ee61e540ec428f856a005212ac47d30e609d416741c589060a3a0c3c46308ce2c6a044c819011200ca0c2c72d00a104f69ae811980a2000c06ec72d00bd01fe08c813c80a3014427b807f0006095206cc0870d7253ba03fc0510f4e07142f091f50aea061415e8051038a17843d3818523ea0e1c157818700062ecc06e807f005200ac04680cb01b21ae41bd878b0b120664451839730b20ab4005800905d901fe028857500fe079e018802c80ff061c02891f50006111c0e285e10f4e06142ba8387055e1ebc019844f26e60f4412b840924020edc1d981e7041201fc31f83b58482180203fc4710cce039c37b801500fe0ad20c2c387027606141cf42af8f4e108c93c40dd80a247d40c381c50bc21ebc06e84ef1c65061e0288387038a061c49191a323c2097413187a7083a59e4abc83b5023e004415793730811079e3d78e32830f07142f08051070e000c8fa857526ba09748f8813b03ce06640b280650016061c2df91a1072e198cbc341e7800601440e285750f5e079c9ae825d23e204ec12b91f5088e1e9c1c383f5005610042c4878b0d4a058451d8ee314a10fd63d3836d0bc21e341fa838f0f8610241d987cd08e202dc73781d10f7910262f0800b054e269400a418582be0e4c0058184880328fc2f38a5287eb206401984c10e360b763a282dc83cf15d48fa807303ce38ca0e2c05109ee07121e8d35d00a1071602891f503890ef67f4871486731dc40b041c580a215d40e282c9a3c204ec15ed1a312460e1c28541c58006071412ac73d112d071612a81c5057a000c22380510f1a47fc3d98771026a000c3f0892111ee235c9ae82570d7a367cb678c6484ab000c12a42bd8006111c0288003070e1e343f0890d23fe1ecc3b8877312421f0446b88af10520764098839f04ae1af46cf8e951d4e2cf4446801483b3164c5928e3f1afe34cc7d78e4680e701cc06e41c5838a000c22380510f1a251448691ff0f661dc449087c111ae214c9ae82570d7a35346cf8ea718ca0f4475241c5800601440f384470f1a09548ff87b30ee21e5c4908e731c6e235c35e81d90389095622391f883d720c46c040dd91fa10f432f863508464f0c06e41e78aea0e1c0329085005901ce3d38387087a197c7f488330c6a037424393b304ba0952028c073071250f403991d703ce01cc1c491a304ba000c02f80511246098c0df91e112fa0b0c098825705921ebc3c6856b00ca1cf445f81eb120e249c25b81d7057a1a9c6c383bc83d7237c42894430902227c4738bfa83cf01cc8eb800300e60b240f3838911e501ce028800300be1cf40f5892b00e50c6e320865f1fd2067c40b8031003e2122039d43d2f0a0ce40a19785045201cc461831a83d701444ac80510006017c1fa800303d50fd62f683f487fb033438c43f58006017c028873d088e0fd470b831887eb000c02f873d088e0fd444891fa87eb000c02f873d088e47ecb5983e18bd600520f5d359114a0194a1d88c3005903be3c0938730bd0146001805f01de01441f082eb03d61cf43ef89830f1a248446b885b235a5e12175c647149e0baa1f0c00300be1cf4001805f01de01443e38353888e1e348fd879517fa33d40e88c9281b719b43d280db11260eb2028c00300be03bc02883e10c8a053c9e784610ec20e7430d835287c3000c02f80ef088e00ec00a8003227647ec3c68797113a5a54b46888d159d00ee0a585f90742097401d40518006017c077943100a2132c26b873d0d2e056420b941d088e17848fd41598af218dc0a7862e80a318dca18800300be01440a788173096118430d8031005e137cb6882e910925e6ca2a867102fe1d1414440518af250c4001805f0f5e03bc0ac8203029631ec37b931730e611f402881cf0475080e2bc87a30d5e188c1c5838d0405026631b809887bf50d49c3987d2dd90b26001805f125603ba066c65f1066033449b963083d7182c3498969091a0b220dfc65f0c6a07b442440ef8e5a0e24a1e80030b5e0e2449183df07fe0fac8f0811f0b7e000c1c4806523c204c48d1825707fe0fa416183eb0316475c0f58c9719ce335456b8cc9037e03bc41241eb871201940f583e11112614a1f0c38917f6333c66188e701de) (ReplayFast.packedGroup 6 0x14407a8387055e1034145807081eb005409880f50cbe18d434d8559012e4e1c201817b0eb61d7c1d540f5845633c4665964b0b2a22c446f8cbb120233da014c19b003a62f40128029081a17243d383870296051c0289369047900a60288025000600740a582410435009600e813b0296051c01489b70e420e2c7cd80330e5a03d40e1918508f2009207ac0f503370c0400e40f5803a00a44db86270b920e2c13093ed02960144078c4790dee08f49cf823a805300740dd94f7230a1e6c0b781f5000600740a581bb038652148c2961d0ac6005423c817b02f20f34078816f0f3662f409d8147005203d41cc85b1133e26bc4cd89a313661b444d541459a12352410a8ae481eb0a340cd822f02c650d415b80f5085a51ac0a240298052079a127c25b2bd62c8a078c1bb230a53dc00e816f0f3603c40fac387055a0eda078c01d0b9206ec00a91852c3a070c2b19485029611e40bd8179079a05bc06181e90bc21e6cc5e813100a2000c14682510e8a0dec0fa8257290254e407a83c3086209bc43380df1e863f54078925883eb0d6c15b80312326093a0ddc01d028e07d415d81bb0e5a0c060a5821285771cb415d42cf9aaa35046968d511a961b4469c42cb9cf23954a208e9a857707d400e814b00a2000c05082418cbe18d438c83df0c5a1e0415d423d802a08ac0c2422fa2820d8204dce93169a38c46388d5b013606447cf41f580a200740a585c9317a005423c822b0e5a061637b8fdf059e41840d9908b02f205dc0c281f4803b47c400e41879d5a3aa411e96a282030f8c00a829d1c664cc41158237030d01f62238e291d5a35445a18e8b047a0644261876c80e310f439c835d01ce158476d401d803a000c65c807d016608bca7b961d03864614a42801508f2158c2f088030742095c15882b300e2111c1204071888e096c1418071020203cc2a590d321d226541a3846318810a0e14182c1a94a15bc66742839ca639144b98b231d82563a138c5eb04e1096e57c8d7d1b2e21d46b8422f803a01f405983e300a232e40018447002a11e4115822f1c6618241d082572f9a435418e82f9047b0e44756422f80fa189c1ce422399965b1466b41879d5a35446358e791d520b1c24290d0816715e431b833d18f501f6028801d00fa5874678801500a232e40018447027901f600e80031972111c028828d0582086ca7b81c3230a1e6ca4296a508f200542b1823d04a2178403080b30596088c49a807d04ae0acc141864f045e2bcc13981871eb501f665c8003073e0e2c188835b00fa084210dc44707c6246c465819f833e32ea109c051014106ee3968072803b47c400e411594922a3c4ea89e9145a0864543401d843653dc12d801d043658748c2879b290a53dc2b182c108f2005418081150bc2000c65c8447042605fc1e683a128aa095c12e82632c3606ec158828309061e2c08986a506162bcc57b8af115f2149457f430b88f209bc13981611681045665c805100060a341cb817d02e60e8c1d080c30242098c0dd85b107860454975885e8603086c8c285e1002a0b0423c961d003a53dc2b194850f361c0c65c805100060a34030825101660e8412b825d05620acc16e823d05060f34117827321d2434c137864f108a26b2139c54b0a8e2c6211ec6ad03b1088e111878f047a12f42f595bf1cb108f63c785eb03a23aec61f96851891088e11187911646393c75c8e3484471f8447b82231d32389caf98b4084471d3c0e8854b18b9086e00e82c100a21cb405041bb84c61e1c10d41b79b46369c6ba8d911b3a1b446c240a188f2005471986090ac6028200ec2c11972014400181c30e5a00741fe86350c4e197c1cf823d08f2005437b961b0f0208ac16794850c5640147ef81bb09ba422c94b817d04e5007616081c30e5a32e40288015045611e437b801d200a3f7c16781bb036e422c830822303510b3e5a38b33165619bc5a142c1800648240288cb9088e00541d0825719e2467c0b084650d4e38b215dc6350cbe08f2145ca95129627544c58a2d139a29b2137c431085a43a49bb812084b70acc1d04251819e034c0d0423d80d60c2a117cb3516522c7cb7c8b40843311a44a442178f4a19b42bf80db075a1f3c2ef8205042d081e09e801480033ed4c4b8000833f32146788c0319be528c67d409d8cbe067c3c48783013907668c78882830b627415a4163866e0a2a007c87b001d01ae3488882803b586c03587dd016602d415d80d1003a0a2a09ec78f120e237c65d94e112021aa4759411b823636b207cc0f9123a318a08dc3c51b4503f607e81a68233228c9ac80e3252503f610384ba81bb36546c282fd1b3902e61fd83f315d902760ce985e810b5a5c1a540618352081410387ce80a3000c02893ed00be1cf4028800327da017c3908f9b04c20b9c3d781190fa6454c06e91a3073632e43c48783071664040a3814b005a03b408689a908821d0c8a082d501ce03f418080850dee08ec0bb816d02f602e40308513043208bc8549095219241bc7f39033225a08f402080f10366027408d92ae81fb03743d786f701f90376028800327da037208cc05104c25e1408c40fd800601449f6805f04c20ae48a080fc8233014408c836502320144130839b071632e400193ed00be1c847cd87af027a1d0c1aa867702c661340bd8370827b014400193ed04c2))) (q (ReplayFast.packedGroup 6 0x3d4165410194b6292405f8bd2815f02641c387a70006111c02880fb0b92052c1f189071242237c457810104ae02ba080d35d013103ee8f88098815f03ec05794431cfe396cacb8014815f2d0c7548e8b1cf2064400a86f7053a02ba07ec3e3088e02f207dcd552886354207ac0150dee1824719849b0bd6449472d84851c7903c65958b3328822cea073ce3d1c86277c72640e39a723504a208d4a8133014404c8003088e037e67b801519e205242338cca81870f8c05ec90711be33dca218cf0813301440018447001e052c2bd984904ae097413180990e3e1f4454a810913160bbc543409980a2003c32183a508ba0262058d64b0b2902be2429064815b24ac08c40278c7e222a007c00f23c6009a042c3e30252241c72d94451ca9009e0079901001e47d404291d1010a003c013961d0e521f140c691c92d4a5da43cd94f700065214128943d2f0a050c46180b107160e3418882b32d3e46840ec4085801e47d40018051004e021412b80ad002a0f8c6788335020102b6042800f04ae1bac22e805100060cd404cd19f19e10216bc2800e80971ca4bb440278e5a003cc8080268053236ca6694f51a65009e0078143005247440078029073a0e2c1c683a104c602143a284ab23e2009c0288003022a1d0c14481db0dee012a042c63b13c619b442440298e5a003cc80800f23ea003ca1e87870f061e2446181432f0a00a40138051000611e4050948529ee0acc04287c30c760ccc12880930a6e02c43a282892d3d02161c587870286293c04281c5062900a6007864106365da43908143073a0e841318084804f003c9e7814f0dd61d84322825d04c2098c1ce811d30e6095419381fb0ce21d14b38800f279e098c1308645029e1d84c2886f700961c32007c00f2346098c491825d004e120c8f083890052578c3d2866d01320bb435c40998f4a098c12e8389124616c40d1811080530264013800f23c204c41c489b72346586c131825d04ae248c0288003051a00a4b8594f72c3a46143cd80bb290a0ac41598479002a17840fe870f0ac615ac09d817902de1ad415e83cd0226030c16f81e901ce005c01e83c30a3a152c43280df21c6434c4108f5a80530264013800f071226dc8d1825d04ae014400181d3015a59d48da83c7034602bc01483e3004a38cc11b8cf0805347841c486350cbe1a6c014841f03bd02be394826b014102b6396800f004e468c131825d124606fc04c821280531cec4004027801e468c12e892323c2098c013834d071226dc4be915d2bc5009e00791e1234609741318389136e0f3c013802912fa070c324871080530e244918141017a20643cd878a804f009c04c800f234609741c489b723c20f3cb0d80510006195409d872d0c9211e411e81a702b6063cc3e817b3211009e028800f234602640128479071226dc00181d304ba47841e7961b004e50bc01481850276071c07e4099a3ae003a03ec62f09c65b2407194350c5901c6242832480831e3c19840258456225200ec7a1070e0edc0b791ee801f0144001801d004a4fb44db838b001e02643138071015e627cc93804080e319b43c487a50e861f3c1d680ad0932029a007c025136e0e2c0078071313e649a038c01d23a2003c012801d003e000c9f6811900a2010600a84790dee158c014822b061e44cc88b401f84c26122007c025136e1e1c13093ed003a1c8400f8f9b22820b54396984900821bdc007404182aa31f2007c025136e0e2c3c48cb904c24fb400e87a5001e08ec1b1816d02f6015cc264025803a1e9400180250e721cb4020866d0afe1f3c42099032bda524c22c85df2f6a254a020c025003a0144396961d051601041c380f10262000c038807d088e005407a92010aea09dc23786a501f504068cd823480e30094b0e8051003a1cb4145873b027a62f40388100827b47c400e80250203000c06a40f59b4e03d46ba40fb8f1e2424483882711be53847108b211a5a3ebc70e40f59b2a36ac6ce84c3285103c68f88041804a0144396961d0081009600e91d1004902be3d2866d042e00ee4a99584804b00ec0128003088e014401480148077014401d801d013200940018447015e0e1ca7886a500fa00543c7919b0fc2538447b8e312b6a3882057c01d0132014401d80418006111c103807c807700940018447003a014400a803b23a200a623c85630dee08ac88b913304f22d341b78e30804b00740018663004a0464451853b0b9d009600e8025070e01943a186630932173a012c01d26b2000c15f9292803b000c00e813102960094014961d03864614a428563002a11e42f0817b02f20f3402093ed04c226dc1c58163056e0cec328803d002e02bca134041803a00a48c2816f02f6521400a814b08f2070cb0e8563018605e41e681e90006178401294f70f3601441468447015e03c42188041070e0edc1e182ab10ce43a449980fb24b103c6223825b1236241c2f588cb11be20c44604041888e02bc2188040815f1e3c3c8824e8083111c23c8563008209c425e942700b101062238cc305520a0a014c025003a052c0a3805100524fb413089b7071602bc05080af0c4e17240784029803a052c01281470006111cc5e802900a20a347198609002a11e41158fdd01ea0e1c3d38bb30786040486a8861008208fc178936281eb04f4678402980520074c5e80250296) (q (ReplayFast.packedGroup 6 0x1942398d74803b007c9f680070f560e1c13e962d0766000c4ac83930e7a2ecc3a382af0aea47d40d68051066a007403280cb1296262c4ea8a9514da2a649bb8191058e0d1c82840658c7e08249ad81f904661a8c020c16f073900761f1828b016a0e0c2c4844d004a005404d81d1003a31aa00fc01f000e4554028800300820cd41f1873d1242235c6788ccb12621a32020c01f000e455439e80030e6601441919849131627544f48a8715322a5412b96b880530dec623401f8052640401489b7000632e409880510c4e007c020804b81722c041fb8d108083332c1f1890911660094058401f803e00a600180070e661cf4007804b0051003e3a387a3001d00a60288003000e1cf419a828b06460f8c48488b31976088c00a401d8f1e3aecb8e85471c5d003e32f8635012e21541d74007800e4744020400d809a10c41e64007800e00348fa8064801b010400391e10262468c131825d04ae0e244db8923001e000cb85961d230a1e6c05d80150bc200748da93d1023e16fc1c784c1001a478c4be86390b0a07f431586a50c96475c03580291b0636844c68da8805300a425b8d971afa152cbbf406ba3c204c400b91a3071246d40c591e10262095c03586bd11c2235490291e1026200f2035c4b700d6152cbbf87fd164501ae7228bd31cd100a635e88e111aa4814038400d83f20ef40068512803b010400391e101764ce48c285e1234653dc1588015290a1e6cb0e813104ae0e244db8923001e000c27c892b03025354b97856b02f21ad43c587cd0ada0074014878f00e201ac20c859280d7075c6bc8d831aee152c2454029896e19f46be401d803a164c45888ab115a237c3f188b7119e00a4024c4670d8100a601496cf1d122d0473b81571d3100a662d8c5518ca041c62e401d83ae007466497f911ee5b3c190874e803b2c8c7228e351ca6312c10a83472025001e00391f5000e050c00180412c3a003c003864725de012432598fb230a09342f094f7002a52143cd969707420e7440b825705660e3400e80850fda134c0b4831102fe117410780290d82236447088b7119622cc46a806b03d602642b785b72c82366204ccd891c56363a035c06b12c2467a035d5970d0e39ac4a48d3a80531a4c0148da11afa365c3c895bc80530b047228e5318960d1c43b401d80d606740ee40078082001c014922f055a00740204029a3e2001e0038041001e000ca7b961d0f3600a40428087078202641d081470059026612e826309061ae4108878a810b13b4024402983860102003c0850132003c01493ed0082588c00340858296021204cc92b001d02168f8802880e336246cc879900e101368748287126500a6007871f0082000cb0e9185290a00542f0808504c226dc7cd87d9103a32e48aa838107160e34098814702f6058c076810d00660adc18882c306761174026878f018e23e40148d8f1b2625bc6d240298ea2026447b80c50052231c57d40c7802a031c06e80990e9e031447b94cd0052231c59240dda292339c6648597115622d4936888107b610cc10a8aea818f0ffcac2864b018e026443b874f018a23dc4568122818f339c1d497f5119e22b445e8597121502662a5875111ee236c45694f5024501360268da11afa365c6c58d9f0a9612d2026c8dd230a178404c83ff049221f447b8433028a0f6c43688af009a165c3a9854b1c8902668c285e12b0a192c670887719dd0216020961d001e24aca6a8007800e0832032d35d04c64fb4164404180820e244db800f0082019439187c50c724d041c48923010a47841e780310ad50216396806580ca478c02040658082601404287a500820e24491800f0ad60e7403296e50cd61c2c129408580820e24a1e8041071226dc04280410712014400181d30132031c08d839d073604c412b91b503160f8c48489211166235c16580f11232510c74f40c7810a01041c48923001e18fc2b5839d00620f3c32f85908133475c0204079aad201e417a4085810a13e40074085808260140078181001e01041c4839b04ae0e7409880510006074c49580991c66021204cd4d5001d01060209901008247d40288041018e000c19a809907c633c4bc282571242235c09c40c78082003cc8082ea81531c7c32387890f061e1c1c68171066602a426b81e08133003c4a6804080e704a4073404180e601044db992707161cb4c4f4041801e01cc391805100820e1c15780dd0262031c41c91d30e5a02641f1819907964d7415182a70ed203ec2ab40c7801e01cc39191d300e601043d380dd001e02641c382af0006111c028813b028e4d7412e836d04d238cc0849331002a1824063853f01be155c2f58a4882131e9c21240dda3e2010603980030e5a03740288cf11996111c00a8467008103d6028964b19e238ccb93801481bf35445a18e8b1cf2279474d40dd80e60266b2d800e81131e3c48388df29ea33da039c00f00a2000c03993ed19721c9c0988f9b22a6007c461802d07c6021c06f80b901ba3442039c00f00a2000c22380730aa602641c384e9033215d413b91f1026204ec1f180f5120e23a407d846f01121a940c3839b04ae058207dc94b1492275453682fd14f103d631f85fd0e0a51b420840dd81ba2c02057c3a104ae02f2013c5fd004d01ce04c85750006111c0078051015e021c03980fb0262052c1f18921115e) (ReplayFast.packedGroup 6 0x14635486ab17c90026045807f0012017c02880c31996335c6428ce915b2326404b80c5103a0262062c05f1996335c2b78097009632ecb218cf08187017c8aa89791996030c6788c8515b232ec66f819105e65c1a028c07f00be012c045800716fa0f8c3f088f700a2404467e408b8006002406d8f690c6e0314045807f0096030c678878f23aa1aa41c08cd72bd2337a06dc0c50012030400380dd1efa321456c8cfd01b6326206ec00716f9036e1a489a081b3001cc2e40c580fe02ce001805e815f332c67b80c91975029e5b68b7316d656845bb407f80121c8405793e500fe029c06280b2819b57d472a40b38166029c045807f07c633c46658cd719ee2b642b786a707ee25940b0916102620a4a059c0090e4202bc9f2807f014e207416740af80fe02bc05380b2818b332c04bc09719ad02ce1f1801315b20fdc66b8cdf111e33a2009c3e315da351c6a08d511a9634e432685e3036a04a4a7f81b1002502be00180a7125601fc0578ccb19e233dc64c8219197502be053804b00fe0f8c4958d551aa234e40648d2c814f000c34b807f000e19448fd8f8b0bce3e22049c0071ef901fe00191d50f120e341c58009012618dca18807f080e04742684093a3aa0e0400487212872024c0458ce9190a33c43c78cd719be33dc56c857313be1a9c482409380121c84a1c913b0ca20c62004c0030011022e66b879919ed002600380090165018e02f8007019a01aa004c00901160e2c3c3872d04f608c404981f107c6018c0538c9919fa0744601406392560026004805f088e081c678400980c6022c39680070df20ddc223838b05ba03146788c030f1e002405740c5888e1a5c89b91fa80c7001c062805f19e232645be8c0301860d0412c865700c50316045838d0c4e06ac223838b0f12001c39682dd06ee1be40628c991806002406c83e319fa33c41a380bd190a416c12c8f7b03222f6a004c399317a0022062c0db000e031206dc08b0f12052c06cc63d000e168cba583a08117000c04540c797762fa45e3974117dd02c67418ea10bc6397a045c007018e475404580b10735033667e80b599ee300c05a8cfa8187017c67d408b80060e7400380c30cbe18d406d80cd0e5a017c1ee869b02de05ec2ad80150dfa627423c822b0cb240b4045910a819b0e7406180db000e036406640db880603bc2d540cd8df20ddc32f816f02f205ec00a82412dda0334043989d00be00dc7c586591c2a40941508f7681b3030c32f839d02b2544c28a93872dda090428095208187001c06180c78e5a02ce02f8cf116fa02cc64c40c387360e7412b814b088e031c061892b00bd03161f184471efa3e2c18c8907117e179c46f944316da096406240c78b92111cc5e8479047a17b43ef40c587762fd2031cd5515da34b40318d1081733a6c5a182151b4502d61a1875111ee23b41ba8c848167300c67b8c85067e33ea058c25701fa029e003913706a5026e5e38bbb17c62fac5f486d117a102662c18cde812f178c67440738c262f8c5e885e3178d01ae02f8b7c80a3017c64c40318ac607bc1a490f4803b2cdc5a594bf1665001e00387a3003a0e2449198050ad650f446191e100621ac439e81fd079d00a69b984c10599007600391cd000e00a40e6801c8053001c00e87a9005215fc842866d00a2051c09d83290e2e0f52028c051003a00a465c869507c6000c19a80db0bc20e84678801504ae332c016c46705f100a600e8051000600a4a1e91dd32022294035833500e500a60288003005a00a4035814b009601ce67883e31996248446b8084805b00a40a3801d000e014400188a5004e1cf44db9657051600b2014c00300a2012c014807307c6248446b806b19e2332c042c01529da0de2039c0510006007402585770bf233c42d083a10f1e117412b919c805332e400e800700061ccc9ac9293287608240a6820500520e3405384930daa1ba40e782b88053001c1cf825d04c600a2038d3592eea08149494049a6b20494bb44029825e0a5a00ec007239a01241c3801d00a200a4038800704fa1e8c1c9857500064fb419a91f102624d7412e81010b4901c60038579286216a2024c071003a00a431d8a4f102e001c399804900a2050c017858501b205a431d80a10c12134c0c1977d0c62072433887490e1901c60288049000600740258cf1199638cc1f040498052001c31b85792862052c65c941d18f601244a693cf01b20ba498b9873070a05a4315817f0ce21d2414440498052052c63d941d2862012423a80b2809300a410180068053014400e800300524fb48fa833500920f8c0388921123604c445788bb01e2038c719807280e347c4014404989ee00a60288003005201c4c809785066a0f8c12b892119e2235c6658049002901c60288029003a000c665804b01e900a60a58cb900522534a1e84610c8a230c1c6834523bd00a60a58cb90006001c00e873300a201c4047808d0196035ca1d894b13d20e5c0144071803a052c035801500a232e40018335000e1ccc8ea8381129e33f464c8cf122661e3ca12842b068e10c41108c630bd203e2035c73d000d007e674928b19ad0076003801f003a47d4032cfe907da1cf4206401d800e0194399801c80cb001c00f827d070e58b43d583b30006256439e8747055e47d49f6805118522c046d189e91a2236546d588f90322)))) (q (q (ReplayFast.packedGroup 6 0x43e467e8349003d01861bb8bef00e62d8c5c68f7701c50076038800f001218eca17806100d21cf471980070df20ddc00e97852ae20082034c06100e2182200ec09b003a01a2038c0090286003c114809d2dda4e9ca10839a80df0024bc0800e803b0264a69801c80d32e145c48b87091a2e0a007c003001d0156a1e8143044e0e841c6843f087626ec02a8306803b2d7c5ab8b5900de2d6a007c009001e4d0400e86c700d202ac3998c9907c601c403b8cf080e334b469c8d471aa204ac6ac401d801e1ccc00480690156003c9a0807107c60072038c0090092003a034c72d001d007619a8cfb1976321460182c719ee5f7466f400f8012050c00e86472d2e003c0dc802f805e01a2007c00f000e01c4042ccf116fa0cd467d80db18050076004801d0f4600c40078007010a022439e80931b5a36546ba8da31b3a36146d58549098611a427a932f2e0d024e67e834901260fcc1dc8d2d1a9634e46a885492e265c1a049c0071efa33ec0de978481130f8c5f88b8d173e2eec5e38be317d20fcc23488eb0e7a0b8a042c085001e002400e87a30062050c00391dd0ec2191439e84d108ba022467e8c99012a024c3c78e9b1d1638a473c86211d5902561f983b91a5a352c6a386211a81024e1a48f7d2e3a509471785491d4102265f88bbb17c62f6c5e8862117dd0216007833500c20f8c48388e9033e01c639e801c80c301c400440318286001c3208229274e07740ce838d073e4ab400d401d801e002401886470286001c67e943d071a01840dc801c8063003c64c8007001e002401883e31efa321403bc3f3015d00c6018800702861d8432284d108ba3df467b8949190900c600386f902860ddc03883e31efa5e1406c93850062013ca3f4071800e2502007c0090286017c007839d00c3050c3239697071a06e4054400f80be1cf40078009000e01840388f7d1912260464740719efa0eec0534061800e477434b8f7d226e597403b400f80be00240a186412ed208a4495800f03ba1c842934049800e1b1c4a04045ae5a4e12018cbeb171a2eec5e383f30191003e9ac804925250026004800f00621ce4c748045019e1cda018c00f0e6600c402f800900c2154c665800f01aa33a40258cf1002a17bc2f5406b868217ea030c007001e002406a803100be33a40308ccb1ef6012c65d88751959018600485f90296503422e803100be33c402f804b011100c6396800f8006003a013c47b266e0e7a009caa507ee2e1a007c00f002633f2007c00f0012004c025873d006201846d1878f004e248446b8553010a3612030c0310026001c004804b0aa60f8c3f088f720222df2018c00f0e7a004c02580311b56368c6ba96592e3900c60038009001e004c018800700c21e3c7be4061809603741a487e111ee07bc3aa40318096385c038873d07c633c43f0891b11ee232c346975f2022265a00fc3431851004e06f800f802633f40098c990026003c00f80070e4e012c0188f7d0f1e33ec1eb89068063002400f80ad0026012c00384cb19d233c43c787c1017a321441482571ef6337c4df8fae803f004c00f8d751b4e012c6d185d11add007e0098009003e0d240258cf7197633c43c79425019215246658e1719d1007e06e8013800e2314004803100c2004c2a986510129004e030801f006219443c6892111ae32446448c8f1926510c2a4801280c30eec00fc031000e007c5cd8b7f15420fdc0038b970d0217d45c7401f80621e340048007003e01ac2a98921121e0182035c00716d6007c5bb8b750ba20052018c00f0f1a00240038e1722aa00c41dd86511922322464580c9192500c63c6803117262e6c5bf8aa117222e641fb80c880631e3400f8b7716da2dd40648b6a803f0fcc1fd8a9e803b2df402f80b4801f007467e801d19320074004800f1806154c665879103a1003e00e8007001e2df4223801f1b3a30a46ba83430a9250943c78da2803f001c007801d16fa0ddc37c8030803b001c4628447003a001c3c6892111ae0eec7be8bf520ae324a00ec007088e003c3c68921121e007400f806196ee24a48ff401f8aa6002200ec447000e003c5a78b670f1a1f8447b914316e615245b5400f801e33f40048e1719961e4460181d11931003e0048007001e14fc462878d088e3aea007d3590cba4a4a004c0090e6602cc073800e80270a6ca12400f8166003c00980090e7a33ec6658cd7012e33c42b7867d0d5204c4a0d8160802702cc073806b0182002405980130e7a024c67d971d08ba052c63d40138166039c00180b3001e0074009800707c6246c45d8f7b19be064400f401d816601ac00e80c100950076059800900d61cf4007806101da1e3c48d88bb0fb232ec67d80ef166e2cec599864d003903be66f819108a6453a076c00704963df2030c0b31909003e035800922aa1cf40308003001d0186059806101cf000c0254061816601ac8aa80090f46018439e874709ca001c07380ed0f1e0024035873d22aa335c3468ad919be143c65d40ed9ab2351c10f8d2c81cf3ab46a88b431d1638a40c884c30e0241aa035c00300d502663cb8b6e80d7002406f8099000e01ac2238c0319f6036c67840e3858e433206fc73d00bd036e35480c584b20582059c0990165030e5ee84431795026639e80088117001c38040098006002203fcbbb17b62fa45f7812b178d) (q (ReplayFast.packedGroup 6 0x1c2f0816f0066005425c84e714d256bc34786590082009406383510b39012e00491f10276099412f97d30f4e0e1c00383b32c5a1cf421197c102de05b4025872700520f642c38054809700243d3838723e204ec0a5826504be5b1c25c828e801f009c00487a7001e052c0a380212326009c003866080831e34020404789060c7a022c0bf020219f48fd87971461010602291fa805f002400384c900121e9c1c38007005e1be401392110486002c1428f8501ae03940af838f2dfa010414740459d7604d2017c0092fa61e9c1c3800707660e4c1db8423001e052c0a3816f02da1be4013804504be0db4147844f266e0e3c393802e808b00243d38387076e05ac0b6816f028e052c1d984232fa6001c1bb866129020084a3f9193099a01cc49290f90862425200fc08d017e007a01fc3bb016d00e64848161104e250c4e58a6114e23ebc4f040338312012a017c091005302340658836804f4d740044021800e4c4a00fd0f9201e437c837803f1fcd00760679698801f47c4004c009071250f400e87a500120e24491800f003e15fc33691e106524dcc2ae401f80120e24013800f004200743d280090712248c003986d05b20b5c169801f008e21e40a5813b00aa017c1a684f30cd64dcc22783291fa2015c17a83eb2346095c18182ff060a1f1432485130abe4b4c37c947f0069003e00e87a50012001c007857f003e0cbc8d14021803a1e94004838912464d643318421004221e42fe85ab005e029401483ee805f452cae385d88053198c9ac87a505b20b5c014853b26e6228c36f835e805323ec2ea4021803a000c01480d5004100a6096801c804300241c48021004f25f48f04021803a002449183891c2e000c8ae85fd082218fcb72935907ce001cc3682c306ee198c01087470e7a07042e2805f236a1a84017810b0e023d3a010c01d0012248c208863f1c2e198c9ac8389000e1bfc9af85d7002a009c0ca82b502164bca00ec0030012478c00e8053103a00248f08131004200a4022825700a2248c0298265003a097c2418389006604ec279403380be06dc6788039209a5bec47083fb116603c2014c0091246014c0228265003a097c241800712be095c010805f071225e432f93e50c6a20740f6862b060a0c2401984f309b20fa437c81c1313217841ee802923c205eca3f40538042017c00381d3008a095c7be96fb19f500c6b7d80b080532fbc5dd8be9178e5ccc5e84021803a00241c4802128021c840d1818100620994014403180a6504a010c01d03021cf40038009008a00c438e80630cc20e2402880270041018e02883e3000e1cf403181d3015e3df2031c00900620074003871d0e7a1be4028804512be0ddc12b91e100c651fc0bb817b0805018e7bd8f7d1f162db43db85e730a501468eb80088063002400e8007008a006c398802980120e24491800705b620641f4871b0f9218a2010c6f90051007600491e300621ccc003801f0262002400e8031071225f4028805f001e61b48d182ff000e09a4b2d80630dfa38cc304802080c72f1c5558b9f17a201cc5ea40558276051c0194031800e00241c4801f12fa61b449180310f46003c1ca80450276045c1c7937309821c041664031800e00241c4801f12fa61b4161801d0df2003c39382d922a6017c8d1825705fe00d4a3f814b02f600c40104051800e63cc0044031816200c4066403597de01445558b9f17d20fec0b04029802a126c304802922da0652014c0151c661824170401d803a1ccc0048389003a1e8c007801f072a00d4b63800712fa61b44918045011600a408b40358712248c01a81410c0500c6136904c803b00241c48007003a21e400f897d029661b416c805f00aa3da432484790dfa0054a428025221625ec018806322221ce49db4055803e052c00e8009071225f416c805f10f20b4c003986d0df201fc0318054807302c401c405582960e244be807907ce015411e4063a73e63dc40d8f4e80ab052c23c40319c32121474796831d65007600f8009071225f400e96eb079d007639680090712001c00f897d02960b0c00e802f1932011412b8030808b468c004403183a63e4c6019159199500be0e98b63178e2aac5dd8f770f220dca00ec007071225f40a58131003a0eec7c585af19263b8c645401d8d2e0b0c003801d2346095c017890d0f6615542f98b6c805f2134456802f07f2239c58b82fa805f2d6c4c38b58803f4784004401d95422e545cd8b930f6e3b8a007c009000e468c8f08389054a25f2004c0030012003c2948009003a4d04007800702861fb4001801f03aa00bca2581690c4a019c30486be803f0154004800f008a1e8c00e9341000e018cbe680310b66017c1bb801e80c7015402f8007001200749a08377001e050c4f180450f460e6c3c4809d129e072c00fce330c121c0400f8060808b0074007881d003a0024003814300c6089c02283a080c7002402a801d2682018a034c24726f5015600e8181001d0076004800f00aa14a40048055001e18ec00e8f6900d201bc02f80a1001201540a1800f0c7608a404e93a7255a0e6a017c14313c600ba037c00900aa01bc00e40698012003c31d8055003a3da40a189e3309656942bc84d10bc261cc98b819304ea5df4325978100be33c43c78c8519320fcc67e8ce9098a32ea00ec007003a017c042401f80be) (ReplayFast.packedGroup 6 0x1d2023c019001a00c6004918502f6006c2ff91cf28a6001c1d09333009e4e1400e872d103a00c201ad0b7215640740cb904a801b00a400494f70eba1ce400c91cf230a0054001800730ba00341c491e1006a05ec0bc804580f2008a01ac0672909003601280090f36000c00a91cf003253dc3ae800730ba561403183ad00ba46142ff9485001a01d40bd93330741003600491cf290a53dc3ae87570e5a1ce400c80150006001c01a8045001a0f4c97d86c501010066004879b0006011cac2805b00520eb402e8209003212fc2dd847880b70e248d1861b089e01aa00cc0070012473c014985d008e56148c280150f36000c30285ff08f24d0400c817b322a47840314019805200648f083a302fd006623c80290bc2001c986805b07e21134225918d00324eec0878b7316de2dc43268072808f00a400d8009230a18142ff847925c64d04037804702e605bc9c440478012461400d86050bfe11e49a0806f000e473c014985d0f36000c0238007001200548e791850bc2192c01486050bfe01ce5b68b7316de35cc5bb406f88f2001c0bd991500f6478400e808708fd011e23c8007021e0b44acf881d231a0074039817e808b00a400494f7230a1e6c00195850eba438c218908903fe60441d64035806a011a018c00700123da439d87250e661e6c06780d30cf21864105861d0c7653dc00a836b00061f343ad9569106a03fc022939f00ea00345ca8b9b172200c45cb403f96ce085454e402f80ba08e2016c02d0262052c5e2801500362f842f78003173a00bc55483fb098e2f9a016c07f17e2006c5f08003173a00bc55483fb002a0e841ce82570f06481c5e285ef005a2f9a017c07f17e259c400a801b17c2000c5ce8bc50bde478cbc28b8b04ae0fcc0178bb908c600fc5f3402f80fe2fc400a8bc50c8e01bc2ff92ef005d021632381dd2a564becbc798ed0bfe515203fc07f00062e72039c20100e501fe0148b7a805f00bc5f3407d8f9e049c3c54079809a003403bc02925c901ce348823880e31f341f5406fa30a0022035c1512b3d01a60148cc080cb06cc03240678b8216e4051403180622e62032c44509e20e9c3fa809e8097012c6d08b9906863082031c0d1019e109a030c6d52909017e27f976e80bb07fc100958480af038402b4059a8d60cac02bc0cf06f90156184837680a7039495d4035806a2e62028d457058a0eb2025c04b0682479a025cb5f068e2f9a000c0011f42128429a90410a6a52a47f8404797362e4c25a8b94808b1f6c365403980720a4414f8f08805300a4004402f979e00bc5f6404184b21aea014c7a1000e1eec8f8935d0f4205bc01483870f420edc36b94f680530e1c0148f84807f1e3c17c40359726119c5c7402d8f1e00b2019c033006900e683882991e0d00d617b8a591e3500ce14d8291053e3cb2018c4650db62402017c56f0bca5932015c54b0d0a23fc3a74029a4220eda013c245313d00661c48018804b4824004401f8176002200dc1c30011006604789a880230164079400fa51e03aa004c00923ea00243d38007001e248c20e96792346478432a96772af2068c1218147008e5282007c00f0e66002400880070991004600787330012003c39d83870f4e001c00c91f1029604ec0a3839b050a097c1db836d02de05b43968011103a006a008c0090f4e0e1c003873b050a0edc0b6816f00221664227806880375b1c0084019804e00243d38387000e00bcbe9800f00321cec14283b7003616cc12b8447003e01cc01f8024803f0f8c0158029003d00be396800e805700d4223890711be00acb7d813680573a6c05c8d5118d601ac6d1402982660eec1ac401f888e010200dc7a70cbe1cb42d5840d02e616ea00cc00f00121e9c1c38007004e006c330801909ee002200cc5890e5a01a2008c6fd051d003e00497d3070e001c017800f09ee06640b296570502004400c91f10ae204c41cd8091210a00a41cb825700160f8c393985901f617840c491fb0ee200e200cc02f001e00240cc8165002209fcbe98387000e007c0058267028e01740d7817f0d5a571400a87010031007e0048387005e003c0cc80072fa60594008827f2cae50140f2805501960e5cb348009070e595c0cc827f280a0154065813b03ca46840b28011000e05ec98680150e0215a400cc4e70b72059a008c6630bfa1772007c02f00125f4c0038027001e019400891f104be0994098814b0276011c39e80910056035c01480bf0f861c9c03e80330ada0112008c027005e0024003801104fe198496e8019085d004604580090f4e00bc013800f0022001cbe9837700ca095c1c383b32c5a1cf48d9801f02de05b4a3f804a803f001c013866100120e1c08487a707260694017808b0e7a0ecc8d9800f00225f4c1bb806504ae00c400f804b28fe1fcc402404b888e01cc030804182660ce40614031805e00243d38027001e00440328608804b00c40664011800e16ca007c027005e0024be987a7070e003c8f8825f04ca052c09d808b00960a04005873d05ca12e4008828f001247c40a580250c110046003844f266e00443938028804b00241c387a7005e009c007825f04ca47c40a5813b0116012c25c800b22aa0094b63828e804b009c007800923e21e9c1c3814b22aa5b1c017825f08ae022c025873d00160a0409d813104ca04240d482572fa6))) (q (q (ReplayFast.packedGroup 6 0x248c285ff0f3647d4a1e8143000a01f2007c0090f36481c003800f23ea478c0a18005002a004c042808308f200b2009c00d000e0024a7b91850df6003c8fa80030286478c2ff879b043a08941d6853d231e278c2d3400f802a00440049185000653dc2ff85e10f36481c0068007005201cc0098017001e468c1d08179005a192c030853d079a15a42b18f59020a0574017400f802e004c0049185000600a4039801129ee17fc2f0879b240e003400386fb004e1b0c011816f028e05e409d839900620f2400f892309e600e4ac280610b4e0f341b385631eb2041402f84eb06d2003c17a9451103a00ac0fb803b1d923c24785829500d900ee94e803b20e9003e1e491b502a60b9c02582a1001e4a747d6404b9dea3c4478b88851e2500ee252929d20ed00e68e08070806300248c2800300e60044a7b85ff0bc21e6c903800d000e00b43258061079a158c7ac8051103a00be1b4802b809600ac034807f006100b60049185000617fca7b800d0f360eb403094570799008e0068007001253dc37d802900061e6c8f0802302fe020c01d40238012000c014807329ee003400383a30daa247c1bf804d004604842158076802f004c0049185000600a403980110bfe53dc3cd9207000e05f497d817b02ea01ac8f083a124ae4bd406880cf01a6018c0128061004e295c12f82e5103a20240008273006a4224840829507a5004e0148009230a000c2ff879b240e001c009817b322a4784067806f0759004e00b8009230a000c01480730bfe1e6c903800d000e004c1bb805300ae00b401c847928f620741c48024805b00248c28013067600442f0810308ba00ba009c45d001246140148073002217fc2f0879b240e001c016854b00d211e402091a30066004cac18bc8808300243cd9207000e0b44a3d80270e4e461c1c4883b0a1a0c4a017c0090f36481c0348791230a000c2ff8007172e2f2455291b707f6507a016c009001a1e6c9039185002200a40398017322e178401686990ac500b600180071d7e3c5403d908120f200b417396cd10e656f2016c007001e3ee4016907305a211e4186850d0f8900b61a792e0802f00248c2800300521e6c02e8179005e47841d68009230a17fc3cd9207000e007423c881d05a20e82008c029002200248c2800d002a001c01680030bfe17843cd9207002e009c02a8041189e394c72e914701b5015673b8e8118ae1aa41fc80c48083001c016856f00aa02040208eaa810315bcb268cee80ab31a4b268c6c804f00340038009045a53da00bcd831b1e309c0208da0802300248c2800d002a000ca7b85ff0bc21e6c90380070022360c6c7856f0df6368439e964d1b5100460049185000601cc0068015000e00b42ff94f70f36481c37d8011002e05f402e8179123e0dfc35691e1004a207436a847900e9005e0049185001a001ca7b86fb0e7a00542f0879b240e009c00b91e0804f0044004800d000e53dc37d873d00aa000c39e80070e4e020497d806b0626009c0ae4081801246142ff879b01020e7403ec17f01061e243c3807c810300248c28003001a001c393885d0f3617fc40e805101020eb429e8024810304ec004800300e6003400a8007005a53dc3cd805700661b5412f8399071e01d202ac00d000e0024a7b91850df600542f0879b240e158c23c80550102020c00bc131002d020e1ce817f071a4e22040c00d00124614001914929ee4e7c035817b07420e7412b9257071a016c0318c4716825bec5a44055801246140018073001a0054003802d29ee561403180590daa01d492b8356802300248c285ff0f3650f40a198fb0f121e1c1c68005002205fc9c4807c8023001400491850f36481c23c800d23c65e14003800300e6005401685ff0bc2083c10e83ad0c9614f433c91c900aa020400880468103020c8f6868707e6233c6a794cd1a6d0016004943d071a050c8f191850006001c0be92fb000901fe233804680e701cc004407b9e2a0a6483c407986ee013403a8023005a01dc1a38b4e80e7001c23b94f6800b00243cd800480d70034003832d2ab5019e1a4834118c100160f181db000a18ec07b4031ad9a2d72012c79b03410036004879b0006001c8c291cf001a00940248067266618140bd80cf00fe478401883ac80cf00248c283570019016ec3c83e52b0901261c39910804b00248c2800730ba002c0bd9404801b00a400491850bfe00940249341001253dc23c91cf002a5214033875d00d60032012c009239e1e6c003807900b66174012405b9e0601ea012c00929ee1d74012872d00121e6c03c805b08ba01cc0018007288e01fc0198bc12e3a2f0a03cc073001253dc03c875d001b003429f8009002a001c8e7802930ba01d48c2860516d901e600491cf00f24612039c009230a473c03980798bfe5212039c58b001253dc8e7879b000e01cc03d875d00fe6174019807880ff00243cd94f700b61d743968479000e0b44a3d8f691076270203dc38707e251eca0240798012473c8c280150bfe00a403540738012473c8c28015005217fc03580678012001c8e7800d0a7e0054014985d00ce53da035c00716ea2ddc3378b6e801b0024a7b875b0019011e0238f43053242ba023c295027d00660f98f2c801b011c00d8009230a17fc3028007239e005400c800d28a600a4c2e864b0bc253dc03980678eba) (ReplayFast.packedGroup 4 0x295a005c04900165012006c0290026192c0049185000601cc00885ff0bc21e6c903800d000e005401380190262051c00f80230a7a0074012853f0ac63d6440e8033004215b40158877005d00960988025067621dc01e402580ea00cc1cc8404803b00248c28013001a14f4011801f002a17fc00e8679230200248c2800300e617fca7b800d000e015c03080748047007c00c800d000e00248c28013000601cc00285ff0f36481c1f88479006e0e241cc853d010e00cc02b8024803f001c0018005005a003a00cc013001e083c0414013801246140018073000a003c00894f70bfe1e6c903800d000e018400981470276008c1c4801f12461bec00a8027266213cc36685a70ada03a401691a3071204ec0a381310bc2001c00c81fd04be01e429f802f2b6a23dc456859303ae5fe46614019ae1e069c4be95091036011c00c829505423ccc7658f3900623be200cc04700320a647a38ecd1dfa3d34018c04300c900be034859311621f8c3a9834300ce307a011c009001e001400180730026001c006958500b2008c0018007073200cc016c03f16e5008e0049185001a000c3cd83ad28ae001cac280590bfe53dc0308073001e083c1cd8017008a005200bc0090f36481c020847880270024ac2800f041e000c3cd91e112a605fa002c00f041e)) (q (ReplayFast.packedGroup 2 0x1e6c003918529ee17fc0018011001e083c002800d25f605ec0ba91e1001601cc009806b05ce0e841ce8015004e495c97a804f002e097c1c6805b313e032c06780d300c608441d68679010e01840008273006a00642188295154100668109001275a3f5a009c009230a00340bd83a100124614003800d02f6) (ReplayFast.packedGroup 0 0x1b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42390 : (runProg 6 (evenMask 217) (s42390,get4 s42390 0) p42390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h46 h52 h54 h61 h64 h76 h90 h94 h100 h114 h119 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42390 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,Z7123,(R u1 Z4 1)⟩,⟨(R u71 Z740 71),(R Z4484 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1574 u27 27),(R Z5219 u27 27),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2280,(R Z5700 u100 100),Z2280,Z2280⟩⟩,⟨⟨(R Z190 u100 100),Z3619,Z7439,(R Z190 u100 100)⟩,⟨Z961,(R Z4682 u114 114),Z961,Z961⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5427 u27 27),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2463,Z5811,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z362 71),Z3833,Z7777,(R u71 Z362 71)⟩,⟨Z1105,Z4989,Z1105,Z1105⟩,⟨Z1953,Z5510,Z1953,Z1953⟩,⟨(R (R Z2718 u100 100) u114 114),Z6774,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u76 Z594 76),Z4228,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1235,(R Z5103 u100 100),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5613,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3449,Z7243,(R u65 Z25 65)⟩,⟨(R u76 Z790 76),Z4516,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u127 Z1595 127),(R Z5241 u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2330,Z5736,Z2330,Z2330⟩⟩,⟨⟨Z270,Z3675,Z7508,Z270⟩,⟨(R u28 Z987 28),Z4908,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1819,(R (R Z5446 u27 27) u100 100),Z1819,Z1819⟩,⟨(R Z2505 u128 128),Z5848,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3876,Z7823,(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z5010,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R Z5528 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2807 126),Z6799,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z635,(R Z4334 u27 27),Z635,Z635⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R Z5127 u100 100),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),(R Z5640 u114 114),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3048 121),Z6925,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,Z7302,(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z4576,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,(R Z5262 u114 114),Z1659,Z1659⟩,⟨(R u126 Z2390 126),Z5765,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z312 7),Z3738,Z7614,(R u7 Z312 7)⟩,⟨(R Z1022 u92 92),Z4934,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1877,(R Z5466 u27 27),Z1877,Z1877⟩,⟨(R (R Z2586 u52 52) u54 54),Z6609,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u90 Z476 90),Z4094,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1193,(R Z5044 u114 114),Z1193,Z1193⟩,⟨Z2035,Z5557,Z2035,Z2035⟩,⟨(R u119 Z2864 119),(R Z6827 u52 52),(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R Z676 u46 46),Z4372,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 (R (R (R Z1417 u12 12) u26 26) u27 27) 28),(R Z5151 u114 114),(R u28 (R (R (R Z1417 u12 12) u26 26) u27 27) 28),(R u28 (R (R (R Z1417 u12 12) u26 26) u27 27) 28)⟩,⟨Z2223,(R Z5663 u100 100),Z2223,Z2223⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6954,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3582,(R Z7375 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 Z901 90),(R Z4628 u114 114),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1720,Z5295,Z1720,Z1720⟩,⟨Z2431,Z5786,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z330 71),Z3782,Z7705,(R u71 Z330 71)⟩,⟨Z1073,Z4969,Z1073,Z1073⟩,⟨Z1919,(R (R Z5488 u27 27) u114 114),Z1919,Z1919⟩,⟨(R u119 Z2652 119),(R Z6746 u52 52),(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u76 Z525 76),Z4162,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1219,Z5070,Z1219,Z1219⟩,⟨Z2076,(R Z5589 u100 100),Z2076,Z2076⟩,⟨Z2916,(R Z6861 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R Z703 u94 94),(R Z4448 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1472 u61 61),Z5175,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2242,(R (R Z5681 u100 100) u114 114),Z2242,Z2242⟩,⟨Z3331,Z7017,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R Z7156 u52 52),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R (R Z4490 u100 100) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1579 u27 27) u63 63),Z5224,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2289 u100 100),Z5710,(R Z2289 u100 100),(R Z2289 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3644,Z7463,(R u7 (R u1 Z206 1) 7)⟩,⟨Z968,Z4694,Z968,Z968⟩,⟨Z1788,(R Z5432 u27 27),Z1788,Z1788⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5825 u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z3840,Z7799,(R u71 Z366 71)⟩,⟨Z1115,(R Z4994 u100 100),Z1115,Z1115⟩,⟨Z1965,(R Z5515 u114 114),Z1965,Z1965⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6780,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4246,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5109 u114 114),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2131,Z5618,Z2131,Z2131⟩,⟨(R u121 Z2963 121),Z6894,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,Z7267,(R u65 Z29 65)⟩,⟨(R u76 Z797 76),Z4542,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1606,Z5245,Z1606,Z1606⟩,⟨Z2339,(R Z5741 u114 114),Z2339,Z2339⟩⟩,⟨⟨Z291,Z3691,(R Z7562 u52 52),Z291⟩,⟨Z1002,Z4918,Z1002,Z1002⟩,⟨Z1825,(R (R Z5450 u27 27) u100 100),Z1825,Z1825⟩,⟨(R u57 Z2512 57),(R Z5855 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3881,Z7834,(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5018,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z5536 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2821 u114 114),(R Z6804 u52 52),(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z649,(R Z4342 u27 27),Z649,Z649⟩,⟨Z1384,(R Z5131 u100 100),Z1384,Z1384⟩,⟨Z2194,Z5647,Z2194,Z2194⟩,⟨(R u121 Z3058 121),(R Z6930 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,Z7307,(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z4584,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2396,Z5770,Z2396,Z2396⟩⟩,⟨⟨(R u7 Z317 7),Z3756,(R Z7628 u52 52),(R u7 Z317 7)⟩,⟨Z1038,(R (R Z4954 u27 27) u100 100),Z1038,Z1038⟩,⟨Z1893,(R Z5470 u27 27),Z1893,Z1893⟩,⟨(R (R Z2634 u52 52) u55 55),Z6716,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u76 Z481 76),Z4114,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1200,Z5051,Z1200,Z1200⟩,⟨Z2044,(R Z5566 u114 114),Z2044,Z2044⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6834,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z680,(R Z4398 u114 114),Z680,Z680⟩,⟨Z1447,Z5158,Z1447,Z1447⟩,⟨Z2228,(R Z5667 u100 100),Z2228,Z2228⟩,⟨(R u127 (R u119 Z3255 119) 127),(R Z6969 u52 52),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,Z7384,(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,Z4639,Z917,Z917⟩,⟨Z1729,(R Z5300 u114 114),Z1729,Z1729⟩,⟨(R u127 Z2437 127),(R Z5796 u114 114),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z334,Z3789,Z7713,Z334⟩,⟨Z1077,Z4975,Z1077,Z1077⟩,⟨Z1923,(R Z5492 u27 27),Z1923,Z1923⟩,⟨(R u119 Z2658 119),Z6751,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z545,Z4170,Z545,Z545⟩,⟨Z1223,(R (R Z5090 u27 27) u100 100),Z1223,Z1223⟩,⟨(R Z2081 u100 100),(R Z5593 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2930 u128 128),Z6869,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4464,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5181 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2247,(R Z5685 u100 100),Z2247,Z2247⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,Z7176,(R u1 Z16 1)⟩,⟨Z761,(R Z4498 u100 100),Z761,Z761⟩,⟨(R u127 Z1583 127),Z5230,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5714,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3651,Z7474,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z972 28),Z4710,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1803,(R (R Z5437 u27 27) u114 114),Z1803,Z1803⟩,⟨Z2487,Z5832,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z370 71),Z3861,(R Z7806 u52 52),(R u71 Z370 71)⟩,⟨(R Z1124 u94 94),(R Z4998 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1971,Z5519,Z1971,Z1971⟩,⟨(R u119 Z2749 119),Z6786,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨Z609,(R Z4318 u27 27),Z609,Z609⟩,⟨(R u121 Z1276 121),Z5116,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2157 u46 46),Z5623,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6898,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,(R Z7285 u52 52),(R u65 Z33 65)⟩,⟨(R u76 Z801 76),Z4556,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u28 Z1623 28),(R Z5250 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2346 u125 125),Z5750,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z296,Z3712,Z7581,Z296⟩,⟨Z1009,Z4924,Z1009,Z1009⟩,⟨Z1833,(R Z5455 u27 27),Z1833,Z1833⟩,⟨(R u121 Z2547 121),Z5863,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z440,(R Z4062 u27 27),Z440,Z440⟩,⟨(R u71 Z1169 71),Z5026,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5545 u114 114),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u119 Z2855 119),Z6811,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z653,(R Z4350 u27 27),Z653,Z653⟩,⟨(R Z1388 u92 92),(R Z5136 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2202,(R Z5654 u100 100),Z2202,Z2202⟩,⟨(R u28 Z3081 28),Z6935,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,Z7332,(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R Z4600 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2408,(R Z5775 u114 114),Z2408,Z2408⟩⟩,⟨⟨(R u71 Z321 71),Z3760,Z7660,(R u71 Z321 71)⟩,⟨Z1049,(R Z4959 u27 27),Z1049,Z1049⟩,⟨Z1899,(R Z5476 u27 27),Z1899,Z1899⟩,⟨Z2643,Z6724,Z2643,Z2643⟩⟩,⟨⟨(R u90 Z486 90),Z4134,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1206,Z5059,Z1206,Z1206⟩,⟨Z2053,(R Z5575 u114 114),Z2053,Z2053⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6848,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z687,Z4412,Z687,Z687⟩,⟨Z1455,Z5163,Z1455,Z1455⟩,⟨Z2234,(R Z5672 u100 100),Z2234,Z2234⟩,⟨Z3318,Z6978,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3596,Z7398,(R Z162 u12 12)⟩,⟨(R Z941 u27 27),(R Z4652 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1734,Z5310,Z1734,Z1734⟩,⟨(R u127 Z2441 127),Z5800,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z338 7),Z3806,Z7720,(R u7 Z338 7)⟩,⟨Z1082,Z4980,Z1082,Z1082⟩,⟨Z1931,(R (R Z5497 u27 27) u114 114),Z1931,Z1931⟩,⟨Z2699,Z6759,Z2699,Z2699⟩⟩,⟨⟨(R u76 Z577 76),Z4180,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1227,(R Z5094 u27 27),Z1227,Z1227⟩,⟨(R u57 Z2089 57),(R Z5602 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R Z6876 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4472 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z5190,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2254,(R Z5690 u100 100),Z2254,Z2254⟩,⟨Z3357,Z7063,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3443,Z7199,(R u65 Z20 65)⟩,⟨(R Z780 u12 12),(R Z4504 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u127 Z1588 127),(R Z5235 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2322,Z5723,Z2322,Z2322⟩⟩,⟨⟨Z264,Z3661,Z7493,Z264⟩,⟨(R u28 Z978 28),Z4724,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1814 u100 100),(R Z5441 u27 27),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2498,(R Z5840 u114 114),Z2498,Z2498⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R Z7813 u52 52),(R u1 Z392 1)⟩,⟨Z1129,Z5005,Z1129,Z1129⟩,⟨Z1975,(R Z5524 u100 100),Z1975,Z1975⟩,⟨Z2764,(R Z6791 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z621,(R Z4326 u27 27),Z621,Z621⟩,⟨(R u90 Z1322 90),(R Z5121 u114 114),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2171,Z5633,Z2171,Z2171⟩,⟨(R u57 Z3032 57),(R Z6915 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,Z7298,(R u1 Z37 1)⟩,⟨Z808,(R Z4566 u114 114),Z808,Z808⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5254 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2382 126),Z5757,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3722,Z7605,(R u7 Z305 7)⟩,⟨(R Z1018 u92 92),Z4928,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1871,(R Z5461 u27 27),Z1871,Z1871⟩,⟨(R Z2556 u114 114),Z6029,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4076 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5036 u114 114),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u71 Z2021 71),Z5549,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u119 Z2859 119) 127),Z6815,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨Z658,(R Z4358 u27 27),Z658,Z658⟩,⟨(R Z1392 u92 92),Z5145,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2217,(R Z5658 u100 100),Z2217,Z2217⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6941,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3547,Z7349,(R u65 Z69 65)⟩,⟨Z877,Z4614,Z877,Z877⟩,⟨(R u65 Z1704 65),Z5283,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2427 u63 63),Z5780,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),Z3775,Z7668,(R u71 Z326 71)⟩,⟨Z1058,(R Z4964 u27 27),Z1058,Z1058⟩,⟨Z1908,(R (R Z5482 u27 27) u114 114),Z1908,Z1908⟩,⟨Z2647,Z6732,Z2647,Z2647⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4150,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1212,Z5063,Z1212,Z1212⟩,⟨Z2064,Z5582,Z2064,Z2064⟩,⟨(R u119 Z2908 119),Z6857,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨Z696,Z4428,Z696,Z696⟩,⟨Z1464,Z5168,Z1464,Z1464⟩,⟨Z2238,(R Z5676 u100 100),Z2238,Z2238⟩,⟨Z3323,Z6988,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3611,Z7418,(R Z166 u12 12)⟩,⟨Z948,Z4668,Z948,Z948⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5421 u27 27),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2449,(R Z5805 u114 114),Z2449,Z2449⟩⟩,⟨⟨(R u7 Z342 7),Z3828,(R Z7728 u52 52),(R u7 Z342 7)⟩,⟨(R Z1100 u54 54),(R Z4985 u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5503 u27 27),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2714 u114 114),Z6766,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4206 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1231,(R Z5098 u27 27),Z1231,Z1231⟩,⟨(R u121 Z2115 121),Z5609,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z6885,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4476 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1515 62),(R Z5213 u27 27),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u76 Z2272 76),(R (R Z5695 u100 100) u114 114),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3375,Z7073,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,Z7147,(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R Z4486 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1575 u27 27) u63 63),(R Z5220 u27 27),(R (R Z1575 u27 27) u63 63),(R (R Z1575 u27 27) u63 63)⟩,⟨(R u76 Z2281 76),(R Z5702 u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩⟩,⟨⟨Z194,Z3620,Z7441,Z194⟩,⟨Z964,(R Z4684 u114 114),Z964,Z964⟩,⟨Z1765,(R Z5428 u27 27),Z1765,Z1765⟩,⟨Z2472,Z5812,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z363 71),Z3835,Z7783,(R u71 Z363 71)⟩,⟨Z1108,(R Z4991 u100 100),Z1108,Z1108⟩,⟨Z1954,Z5511,Z1954,Z1954⟩,⟨Z2719,Z6775,Z2719,Z2719⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4230 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u57 Z1253 57),Z5104,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),Z5614,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3452,Z7244,(R u65 Z26 65)⟩,⟨(R u76 Z791 76),Z4524,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u127 Z1597 127),Z5242,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2332,(R Z5738 u114 114),Z2332,Z2332⟩⟩,⟨⟨Z287,Z3677,(R Z7510 u52 52),Z287⟩,⟨Z997,Z4912,Z997,Z997⟩,⟨Z1820,(R (R Z5447 u27 27) u100 100),Z1820,Z1820⟩,⟨(R Z2506 u128 128),Z5850,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z3877,(R Z7825 u52 52),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),(R Z5015 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R Z5529 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2812 126),Z6800,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z644,(R Z4336 u27 27),Z644,Z644⟩,⟨Z1378,(R Z5128 u100 100),Z1378,Z1378⟩,⟨(R Z2187 u122 122),(R Z5641 u114 114),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6926,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z7303,(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z4578,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5265,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z5766,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3739,(R Z7616 u52 52),(R u7 Z314 7)⟩,⟨Z1023,Z4935,Z1023,Z1023⟩,⟨Z1879,(R (R Z5467 u27 27) u114 114),Z1879,Z1879⟩,⟨Z2613,Z6713,Z2613,Z2613⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4100 u114 114),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1195,(R Z5045 u114 114),Z1195,Z1195⟩,⟨Z2038,(R Z5560 u114 114),Z2038,Z2038⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6831,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4374 u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 (R (R (R Z1418 u12 12) u26 26) u27 27) 28),Z5153,(R u28 (R (R (R Z1418 u12 12) u26 26) u27 27) 28),(R u28 (R (R (R Z1418 u12 12) u26 26) u27 27) 28)⟩,⟨Z2224,(R Z5664 u100 100),Z2224,Z2224⟩,⟨(R u126 Z3207 126),Z6955,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3583,Z7378,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z904 90),Z4634,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1723,Z5296,Z1723,Z1723⟩,⟨(R u127 Z2433 127),Z5789,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3783,Z7707,(R u71 Z331 71)⟩,⟨Z1074,Z4970,Z1074,Z1074⟩,⟨Z1920,(R Z5489 u27 27),Z1920,Z1920⟩,⟨Z2655,Z6748,Z2655,Z2655⟩⟩,⟨⟨(R u76 Z526 76),Z4164,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1220,Z5071,Z1220,Z1220⟩,⟨(R Z2077 u100 100),(R Z5590 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2917,Z6864,Z2917,Z2917⟩⟩,⟨⟨(R Z704 u94 94),Z4456,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1484,Z5176,Z1484,Z1484⟩,⟨Z2243,(R Z5682 u100 100),Z2243,Z2243⟩,⟨Z3335,Z7022,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3415,Z7158,(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R (R Z4491 u100 100) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1580,Z5225,Z1580,Z1580⟩,⟨Z2295,(R Z5711 u114 114),Z2295,Z2295⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3645,(R Z7466 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z4698,Z969,Z969⟩,⟨Z1790,(R Z5433 u27 27),Z1790,Z1790⟩,⟨Z2481,(R Z5826 u114 114),Z2481,Z2481⟩⟩,⟨⟨(R u71 Z367 71),Z3854,(R Z7801 u52 52),(R u71 Z367 71)⟩,⟨Z1118,(R Z4995 u100 100),Z1118,Z1118⟩,⟨Z1966,Z5516,Z1966,Z1966⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6781,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z599,Z4248,Z599,Z599⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5112,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2136,(R Z5619 u114 114),Z2136,Z2136⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6895,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3469,Z7268,(R u65 Z30 65)⟩,⟨Z798,Z4544,Z798,Z798⟩,⟨(R u28 Z1611 28),(R Z5247 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2342 u125 125),Z5744,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z293,Z3707,Z7573,Z293⟩,⟨Z1003,Z4919,Z1003,Z1003⟩,⟨Z1827,(R (R Z5451 u27 27) u100 100),Z1827,Z1827⟩,⟨(R u57 Z2518 57),(R Z5857 u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3914 u27 27),(R Z7835 u52 52),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z5019,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z5539,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2852 119),Z6806,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z650,(R Z4344 u27 27),Z650,Z650⟩,⟨Z1385,(R (R Z5132 u100 100) u114 114),Z1385,Z1385⟩,⟨Z2196,Z5648,Z2196,Z2196⟩,⟨(R u121 Z3059 121),Z6932,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,Z7327,(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4590,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5271 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z5771,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z318 71),Z3757,(R Z7630 u52 52),(R u71 Z318 71)⟩,⟨Z1041,(R Z4955 u27 27),Z1041,Z1041⟩,⟨Z1894,(R Z5471 u27 27),Z1894,Z1894⟩,⟨(R (R Z2635 u52 52) u55 55),Z6718,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4116,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1203,Z5052,Z1203,Z1203⟩,⟨Z2047,Z5570,Z2047,Z2047⟩,⟨(R u119 Z2874 119),Z6835,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z682,(R Z4400 u114 114),Z682,Z682⟩,⟨Z1449,(R Z5159 u114 114),Z1449,Z1449⟩,⟨Z2230,(R Z5668 u100 100),Z2230,Z2230⟩,⟨(R u127 Z3256 127),Z6974,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R Z7386 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z4640,Z924,Z924⟩,⟨Z1730,(R Z5301 u114 114),Z1730,Z1730⟩,⟨Z2438,Z5797,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z335 7),Z3801,Z7714,(R u7 Z335 7)⟩,⟨Z1078,Z4976,Z1078,Z1078⟩,⟨Z1924,(R (R Z5494 u27 27) u114 114),Z1924,Z1924⟩,⟨Z2659,Z6752,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z573 76),Z4172,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1224,(R Z5091 u27 27),Z1224,Z1224⟩,⟨(R Z2082 u100 100),(R Z5594 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2933 57),(R Z6872 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4469 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5185,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2248,(R (R Z5687 u100 100) u114 114),Z2248,Z2248⟩,⟨Z3352,Z7059,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,Z7191,(R u1 Z17 1)⟩,⟨Z773,(R Z4500 u100 100),Z773,Z773⟩,⟨Z1584,Z5231,Z1584,Z1584⟩,⟨(R (R Z2318 u46 46) u61 61),Z5715,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3653,(R Z7481 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z973,Z4712,Z973,Z973⟩,⟨Z1805,(R Z5438 u27 27),Z1805,Z1805⟩,⟨Z2489,Z5835,Z2489,Z2489⟩⟩,⟨⟨Z386,Z3862,Z7808,Z386⟩,⟨(R Z1126 u94 94),(R Z4999 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1972,(R Z5521 u100 100),Z1972,Z1972⟩,⟨(R u119 Z2757 119),Z6787,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z615,(R Z4320 u27 27),Z615,Z615⟩,⟨(R u121 Z1277 121),Z5117,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2159 u46 46),Z5629,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3018,(R Z6899 u52 52),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3473,(R Z7288 u52 52),(R u65 Z34 65)⟩,⟨(R u76 Z802 76),Z4558,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1630 u64 64),(R Z5251 u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2347 u125 125),Z5754,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z297,Z3713,Z7584,Z297⟩,⟨Z1012,(R Z4925 u100 100),Z1012,Z1012⟩,⟨Z1836,(R (R Z5458 u27 27) u114 114),Z1836,Z1836⟩,⟨(R u121 Z2548 121),Z5864,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z447,(R Z4064 u27 27),Z447,Z447⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5027,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u71 Z2016 71),Z5546,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6812,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨Z654,(R Z4352 u27 27),Z654,Z654⟩,⟨(R Z1389 u92 92),Z5138,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2206,(R Z5655 u100 100),Z2206,Z2206⟩,⟨(R (R Z3092 u52 52) u64 64),Z6937,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,Z7337,(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z4604,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5278,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,(R Z5776 u114 114),Z2423,Z2423⟩⟩,⟨⟨(R u71 Z322 71),Z3761,Z7662,(R u71 Z322 71)⟩,⟨Z1051,(R (R Z4960 u27 27) u114 114),Z1051,Z1051⟩,⟨Z1902,(R Z5477 u27 27),Z1902,Z1902⟩,⟨(R u119 Z2644 119),Z6725,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨Z493,(R Z4142 u100 100),Z493,Z493⟩,⟨Z1207,Z5060,Z1207,Z1207⟩,⟨Z2055,Z5578,Z2055,Z2055⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),Z6849,(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z689,Z4414,Z689,Z689⟩,⟨Z1458,Z5165,Z1458,Z1458⟩,⟨Z2235,(R Z5673 u100 100),Z2235,Z2235⟩,⟨Z3319,(R Z6980 u52 52),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3606,Z7406,(R Z163 u12 12)⟩,⟨(R Z942 u27 27),Z4654,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1735,(R Z5418 u27 27),Z1735,Z1735⟩,⟨(R u127 Z2443 127),(R Z5802 u114 114),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z339 7),Z3808,Z7723,(R u7 Z339 7)⟩,⟨Z1087,Z4981,Z1087,Z1087⟩,⟨Z1937,(R Z5499 u27 27),Z1937,Z1937⟩,⟨Z2701,(R Z6762 u52 52),Z2701,Z2701⟩⟩,⟨⟨(R u76 Z579 76),Z4182,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1228,(R Z5095 u27 27),Z1228,Z1228⟩,⟨(R u57 Z2095 57),Z5605,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R Z6879 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4473 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1504 62),(R Z5208 u27 27),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2256,(R Z5691 u100 100),Z2256,Z2256⟩,⟨Z3359,Z7064,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,Z7216,(R u65 Z21 65)⟩,⟨(R Z783 u12 12),(R Z4506 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u127 Z1589 127),Z5236,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2323,Z5729,Z2323,Z2323⟩⟩,⟨⟨Z267,Z3663,Z7494,Z267⟩,⟨(R u28 Z981 28),Z4904,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1815 u100 100),(R (R Z5443 u27 27) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2501 u128 128),(R Z5841 u114 114),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,(R Z7815 u52 52),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R Z5006 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1976,(R Z5525 u100 100),Z1976,Z1976⟩,⟨(R Z2770 u125 125),Z6793,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z625,(R Z4328 u27 27),Z625,Z625⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z5122,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨Z2173,Z5635,Z2173,Z2173⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6920,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z7299,(R u1 Z38 1)⟩,⟨Z811,(R Z4568 u114 114),Z811,Z811⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5255 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2384 126),Z5758,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3733,Z7607,(R u7 Z306 7)⟩,⟨Z1019,(R Z4931 u114 114),Z1019,Z1019⟩,⟨Z1873,(R Z5462 u27 27),Z1873,Z1873⟩,⟨(R (R Z2581 u52 52) u54 54),Z6245,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4080,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1182,Z5040,Z1182,Z1182⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5552,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u127 (R u119 Z2860 119) 127),(R Z6816 u52 52),(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨Z663,(R Z4360 u27 27),Z663,Z663⟩,⟨(R u28 Z1412 28),Z5146,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2219,(R Z5659 u100 100),Z2219,Z2219⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6946,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3548,(R Z7351 u52 52),(R u65 Z70 65)⟩,⟨(R Z885 u26 26),Z4616,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1706,(R Z5286 u114 114),Z1706,Z1706⟩,⟨Z2428,Z5781,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z327 71),Z3776,Z7674,(R u71 Z327 71)⟩,⟨Z1067,Z4966,Z1067,Z1067⟩,⟨Z1909,(R Z5484 u27 27),Z1909,Z1909⟩,⟨Z2648,Z6733,Z2648,Z2648⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4152,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1213,Z5064,Z1213,Z1213⟩,⟨Z2070,Z5584,Z2070,Z2070⟩,⟨(R u119 Z2910 119),Z6858,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R Z699 u94 94),Z4440,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1469 u61 61),Z5170,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2239,(R Z5677 u100 100),Z2239,Z2239⟩,⟨Z3325,(R Z6990 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3613,(R Z7421 u52 52),(R u76 Z178 76)⟩,⟨Z950,(R Z4674 u114 114),Z950,Z950⟩,⟨(R Z1760 u100 100),(R Z5422 u27 27),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2454,Z5807,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z343 7),Z3829,Z7769,(R u7 Z343 7)⟩,⟨(R Z1101 u54 54),Z4986,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5504 u27 27),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6767,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u76 Z587 76),Z4218,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1232,(R Z5099 u27 27),Z1232,Z1232⟩,⟨(R u121 Z2117 121),Z5610,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z6886,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4478 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1516 62),(R (R Z5216 u27 27) u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2274,(R (R Z5696 u100 100) u114 114),Z2274,Z2274⟩,⟨Z3376,Z7074,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,(R Z7150 u52 52),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R Z4488 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1576 u27 27) u63 63),Z5222,(R (R Z1576 u27 27) u63 63),(R (R Z1576 u27 27) u63 63)⟩,⟨(R u76 Z2284 76),(R Z5703 u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3635,Z7457,(R u7 (R u1 Z195 1) 7)⟩,⟨Z966,(R Z4686 u114 114),Z966,Z966⟩,⟨Z1773,(R Z5429 u27 27),Z1773,Z1773⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5817 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z3837,(R Z7792 u52 52),(R u71 Z364 71)⟩,⟨Z1109,(R Z4992 u100 100),Z1109,Z1109⟩,⟨Z1961,Z5512,Z1961,Z1961⟩,⟨Z2738,(R Z6777 u52 52),Z2738,Z2738⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4242,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u57 Z1254 57),Z5105,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z5615,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3454,(R Z7246 u52 52),(R u65 Z27 65)⟩,⟨(R u76 Z795 76),Z4528,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u127 Z1598 127),Z5243,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2334,(R Z5739 u114 114),Z2334,Z2334⟩⟩,⟨⟨Z288,Z3689,Z7518,Z288⟩,⟨Z999,Z4914,Z999,Z999⟩,⟨Z1822,(R (R (R Z5448 u27 27) u100 100) u114 114),Z1822,Z1822⟩,⟨Z2507,(R Z5853 u114 114),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z424 65),Z3878,(R Z7828 u52 52),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),Z5016,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R Z5530 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),Z6801,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z646,(R Z4338 u27 27),Z646,Z646⟩,⟨Z1379,(R Z5129 u100 100),Z1379,Z1379⟩,⟨(R Z2188 u122 122),Z5644,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6927,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,Z7304,(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z4580,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z5266,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2393 126),(R Z5768 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3750,(R Z7621 u52 52),(R u7 Z315 7)⟩,⟨Z1028,(R Z4952 u27 27),Z1028,Z1028⟩,⟨Z1885,(R Z5468 u27 27),Z1885,Z1885⟩,⟨Z2629,Z6714,Z2629,Z2629⟩⟩,⟨⟨(R u76 Z479 76),Z4110,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1196,Z5048,Z1196,Z1196⟩,⟨Z2041,Z5563,Z2041,Z2041⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6832,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4376 u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5154,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2225,(R Z5665 u100 100),Z2225,Z2225⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6956,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3585,(R Z7381 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z907 90),Z4637,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1724,(R Z5298 u114 114),Z1724,Z1724⟩,⟨Z2434,Z5793,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z332 71),Z3784,Z7708,(R u71 Z332 71)⟩,⟨Z1075,(R Z4973 u114 114),Z1075,Z1075⟩,⟨Z1921,(R Z5490 u27 27),Z1921,Z1921⟩,⟨(R u119 Z2656 119),Z6749,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4166 u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1221,(R Z5088 u27 27),Z1221,Z1221⟩,⟨(R Z2078 u100 100),(R Z5591 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2920,Z6865,Z2920,Z2920⟩⟩,⟨⟨Z705,Z4458,Z705,Z705⟩,⟨Z1485,(R Z5178 u114 114),Z1485,Z1485⟩,⟨Z2244,(R Z5683 u100 100),Z2244,Z2244⟩,⟨Z3337,(R Z7029 u52 52),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,(R Z7165 u52 52),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R (R Z4492 u100 100) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1581,Z5228,Z1581,Z1581⟩,⟨Z2310,Z5712,Z2310,Z2310⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3647,Z7469,(R u71 (R u65 Z221 65) 71)⟩,⟨Z970,Z4700,Z970,Z970⟩,⟨Z1791,(R Z5434 u27 27),Z1791,Z1791⟩,⟨Z2484,Z5829,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z368 71),Z3859,Z7803,(R u71 Z368 71)⟩,⟨Z1121,(R (R Z4996 u100 100) u114 114),Z1121,Z1121⟩,⟨Z1968,Z5517,Z1968,Z1968⟩,⟨(R (R Z2744 u54 54) u61 61),Z6782,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z602,(R Z4314 u27 27),Z602,Z602⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5113,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2138,Z5620,Z2138,Z2138⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6896,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3470,(R Z7270 u52 52),(R u65 Z31 65)⟩,⟨Z799,Z4548,Z799,Z799⟩,⟨(R u28 Z1612 28),(R Z5248 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2344 u125 125),Z5745,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z294,Z3708,(R Z7576 u52 52),Z294⟩,⟨Z1006,(R Z4922 u27 27),Z1006,Z1006⟩,⟨Z1829,(R (R Z5452 u27 27) u100 100),Z1829,Z1829⟩,⟨(R u57 Z2524 57),(R Z5858 u114 114),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3927 u100 100),(R Z7844 u52 52),(R u65 Z431 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5023 u114 114),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u71 Z2010 71),Z5540,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6807,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z651,(R (R Z4346 u27 27) u114 114),Z651,Z651⟩,⟨Z1386,(R Z5133 u100 100),Z1386,Z1386⟩,⟨Z2198,Z5650,Z2198,Z2198⟩,⟨(R u121 Z3060 121),Z6933,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z7328,(R u65 Z63 65)⟩,⟨(R u65 Z851 65),Z4594,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5273,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2402,Z5772,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z319 71),Z3758,Z7639,(R u71 Z319 71)⟩,⟨Z1044,(R Z4956 u27 27),Z1044,Z1044⟩,⟨Z1897,(R Z5474 u27 27),Z1897,Z1897⟩,⟨(R u119 Z2640 119),Z6720,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4130 u27 27),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1204,Z5054,Z1204,Z1204⟩,⟨Z2049,(R Z5572 u114 114),Z2049,Z2049⟩,⟨Z2878,Z6836,Z2878,Z2878⟩⟩,⟨⟨Z683,Z4408,Z683,Z683⟩,⟨Z1450,Z5161,Z1450,Z1450⟩,⟨Z2232,(R Z5669 u100 100),Z2232,Z2232⟩,⟨(R u127 (R u119 Z3257 119) 127),Z6976,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R Z7390 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u27 27),Z4644,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1731,Z5307,Z1731,Z1731⟩,⟨(R u127 Z2439 127),Z5798,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z336 7),Z3803,(R Z7716 u52 52),(R u7 Z336 7)⟩,⟨Z1079,Z4977,Z1079,Z1079⟩,⟨Z1925,(R (R Z5495 u27 27) u114 114),Z1925,Z1925⟩,⟨Z2663,Z6756,Z2663,Z2663⟩⟩,⟨⟨(R u76 Z574 76),Z4174,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1225,(R Z5092 u27 27),Z1225,Z1225⟩,⟨Z2083,(R Z5595 u100 100),Z2083,Z2083⟩,⟨(R u57 Z2935 57),Z6874,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4470 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5187,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2250,(R Z5688 u100 100),Z2250,Z2250⟩,⟨Z3353,Z7060,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,Z7194,(R u1 Z18 1)⟩,⟨Z774,(R Z4501 u100 100),Z774,Z774⟩,⟨Z1585,Z5232,Z1585,Z1585⟩,⟨(R (R Z2319 u46 46) u61 61),Z5717,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z247,Z3656,(R Z7484 u52 52),Z247⟩,⟨(R u28 Z975 28),Z4716,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1808,(R Z5439 u27 27),Z1808,Z1808⟩,⟨Z2491,(R Z5838 u114 114),Z2491,Z2491⟩⟩,⟨⟨Z387,Z3863,Z7809,Z387⟩,⟨(R Z1127 u94 94),(R Z5000 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1973,(R Z5522 u100 100),Z1973,Z1973⟩,⟨(R u119 Z2758 119),Z6788,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z618,(R (R Z4322 u27 27) u100 100),Z618,Z618⟩,⟨(R u121 Z1279 121),Z5118,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),Z5630,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3020 57),Z6901,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z7295,Z35⟩,⟨(R u76 Z803 76),Z4562,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1640,(R (R Z5252 u100 100) u114 114),Z1640,Z1640⟩,⟨(R u126 Z2377 126),(R Z5755 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z298,Z3715,(R Z7586 u52 52),Z298⟩,⟨Z1015,Z4926,Z1015,Z1015⟩,⟨(R Z1839 u52 52),(R Z5459 u27 27),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2550 121),Z5869,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z458,Z4072,Z458,Z458⟩,⟨(R u71 Z1172 71),Z5033,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z5547,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2857 119),Z6813,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z655,(R Z4354 u27 27),Z655,Z655⟩,⟨(R Z1390 u92 92),Z5141,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2207,(R Z5656 u100 100),Z2207,Z2207⟩,⟨Z3105,Z6938,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,Z7339,(R u65 Z67 65)⟩,⟨Z859,Z4610,Z859,Z859⟩,⟨(R u65 Z1701 65),(R Z5279 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2425 u63 63),(R Z5777 u114 114),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),Z3762,Z7663,(R u71 Z324 71)⟩,⟨Z1053,(R Z4962 u27 27),Z1053,Z1053⟩,⟨Z1903,(R Z5478 u27 27),Z1903,Z1903⟩,⟨(R u119 Z2645 119),Z6726,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4146,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1209,(R Z5061 u100 100),Z1209,Z1209⟩,⟨Z2058,Z5579,Z2058,Z2058⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6851,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z691,Z4416,Z691,Z691⟩,⟨Z1459,(R Z5166 u114 114),Z1459,Z1459⟩,⟨Z2236,(R (R Z5674 u100 100) u114 114),Z2236,Z2236⟩,⟨Z3321,Z6984,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z164,Z3609,Z7415,Z164⟩,⟨(R Z943 u27 27),Z4660,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1743,(R (R Z5419 u27 27) u100 100),Z1743,Z1743⟩,⟨(R u127 Z2444 127),(R Z5803 u114 114),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z340 7),Z3823,(R Z7725 u52 52),(R u7 Z340 7)⟩,⟨Z1088,Z4982,Z1088,Z1088⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5500 u27 27),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2710,Z6764,Z2710,Z2710⟩⟩,⟨⟨(R u76 Z581 76),(R Z4196 u27 27),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1229,(R (R Z5096 u27 27) u114 114),Z1229,Z1229⟩,⟨(R u57 Z2102 57),Z5606,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2941 57),(R Z6881 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4474 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1509 62),(R Z5209 u27 27),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2259,(R (R Z5693 u100 100) u114 114),Z2259,Z2259⟩,⟨Z3372,Z7070,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,Z7222,(R u65 Z22 65)⟩,⟨(R u76 Z785 76),(R Z4508 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u127 Z1592 127),Z5237,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2325,Z5730,Z2325,Z2325⟩⟩,⟨⟨Z268,Z3665,Z7496,Z268⟩,⟨Z982,(R Z4906 u27 27),Z982,Z982⟩,⟨(R Z1816 u100 100),(R (R Z5444 u27 27) u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2503 u128 128),Z5843,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z3874,Z7818,(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),Z5008,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R (R Z5526 u100 100) u114 114),Z1977,Z1977⟩,⟨(R u126 Z2800 126),Z6795,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z629,(R Z4330 u27 27),Z629,Z629⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z5124,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨Z2177,Z5636,Z2177,Z2177⟩,⟨(R u121 Z3046 121),Z6923,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,Z7300,(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z4570,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5256 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2386 126),Z5759,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3735,Z7608,(R u7 Z308 7)⟩,⟨(R Z1020 u92 92),Z4932,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1874,(R Z5464 u27 27),Z1874,Z1874⟩,⟨(R (R Z2582 u52 52) u54 54),Z6281,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u76 Z470 76),Z4082,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1184,(R Z5042 u114 114),Z1184,Z1184⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5553 u114 114),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6822,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z664,(R Z4362 u27 27),Z664,Z664⟩,⟨(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28),Z5148,(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28),(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28)⟩,⟨Z2220,(R Z5660 u100 100),Z2220,Z2220⟩,⟨(R (R Z3121 u92 92) u122 122),Z6951,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,Z7372,(R u65 Z71 65)⟩,⟨(R u90 Z892 90),Z4622,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1712,(R Z5292 u114 114),Z1712,Z1712⟩,⟨Z2429,Z5783,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z328 71),Z3778,(R Z7680 u52 52),(R u71 Z328 71)⟩,⟨Z1070,(R Z4967 u100 100),Z1070,Z1070⟩,⟨Z1911,(R Z5485 u27 27),Z1911,Z1911⟩,⟨Z2649,Z6741,Z2649,Z2649⟩⟩,⟨⟨(R Z519 u27 27),Z4154,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1215,Z5066,Z1215,Z1215⟩,⟨Z2071,(R Z5587 u100 100),Z2071,Z2071⟩,⟨(R u119 Z2911 119),Z6859,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R Z701 u94 94),Z4441,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1470 u61 61),(R Z5172 u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2240,(R Z5678 u100 100),Z2240,Z2240⟩,⟨Z3326,Z7012,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3615,Z7436,(R u76 Z181 76)⟩,⟨Z952,(R Z4678 u114 114),Z952,Z952⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5424 u27 27),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2459,Z5808,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z344 7),Z3830,Z7771,(R u7 Z344 7)⟩,⟨(R Z1102 u54 54),Z4987,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1951,(R Z5506 u27 27),Z1951,Z1951⟩,⟨(R (R Z2716 u100 100) u114 114),Z6768,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u76 Z590 76),Z4220,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1233,(R Z5100 u27 27),Z1233,Z1233⟩,⟨(R u121 Z2119 121),(R Z5611 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6887,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4480 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1520 62),(R Z5217 u27 27),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2275 76),(R Z5698 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3382,Z7075,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,Z7153,(R u1 Z7 1)⟩,⟨(R u71 Z746 71),(R (R Z4489 u100 100) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5223 u100 100),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u76 Z2287 76),(R Z5705 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3642,Z7461,(R u7 (R u1 Z205 1) 7)⟩,⟨Z967,(R Z4688 u114 114),Z967,Z967⟩,⟨Z1787,(R (R Z5431 u27 27) u100 100),Z1787,Z1787⟩,⟨(R (R Z2477 u46 46) u64 64),Z5818,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z3839,Z7798,(R u71 Z365 71)⟩,⟨Z1114,(R Z4993 u100 100),Z1114,Z1114⟩,⟨Z1962,Z5514,Z1962,Z1962⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6779,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4244,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5108,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2128 121),Z5617,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z7265,(R u65 Z28 65)⟩,⟨(R u76 Z796 76),(R Z4530 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1600,Z5244,Z1600,Z1600⟩,⟨Z2336,(R Z5740 u114 114),Z2336,Z2336⟩⟩,⟨⟨Z289,Z3690,(R Z7520 u52 52),Z289⟩,⟨Z1000,Z4917,Z1000,Z1000⟩,⟨Z1823,(R (R Z5449 u27 27) u100 100),Z1823,Z1823⟩,⟨(R u57 Z2509 57),(R Z5854 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R Z7830 u52 52),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z5017,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z5534,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),Z6803,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z647,(R Z4340 u27 27),Z647,Z647⟩,⟨Z1381,(R Z5130 u100 100),Z1381,Z1381⟩,⟨Z2189,Z5645,Z2189,Z2189⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6928,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,(R Z7305 u52 52),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z4582,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z5268,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),Z5769,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3754,(R Z7625 u52 52),(R u7 Z316 7)⟩,⟨Z1032,(R Z4953 u27 27),Z1032,Z1032⟩,⟨Z1888,(R Z5469 u27 27),Z1888,Z1888⟩,⟨Z2633,Z6715,Z2633,Z2633⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4112,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1197,Z5049,Z1197,Z1197⟩,⟨Z2042,Z5564,Z2042,Z2042⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6833,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z679,Z4382,Z679,Z679⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),Z5155,(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,⟨Z2226,(R (R Z5666 u100 100) u114 114),Z2226,Z2226⟩,⟨(R u127 (R u119 Z3254 119) 127),(R Z6957 u52 52),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3586,Z7383,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z913 u114 114),Z4638,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1726,(R Z5299 u114 114),Z1726,Z1726⟩,⟨(R u127 Z2435 127),Z5794,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3787,(R Z7710 u52 52),(R u71 Z333 71)⟩,⟨Z1076,Z4974,Z1076,Z1076⟩,⟨Z1922,(R Z5491 u27 27),Z1922,Z1922⟩,⟨(R u119 Z2657 119),Z6750,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨Z535,(R Z4168 u114 114),Z535,Z535⟩,⟨Z1222,(R Z5089 u27 27),Z1222,Z1222⟩,⟨(R Z2079 u100 100),(R (R Z5592 u100 100) u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2923,(R Z6867 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z707 7),Z4460,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,(R Z5180 u114 114),Z1487,Z1487⟩,⟨Z2245,(R Z5684 u100 100),Z2245,Z2245⟩,⟨Z3341,(R Z7032 u52 52),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R Z7168 u52 52),(R u1 Z15 1)⟩,⟨Z758,(R Z4494 u100 100),Z758,Z758⟩,⟨Z1582,(R Z5229 u114 114),Z1582,Z1582⟩,⟨Z2313,Z5713,Z2313,Z2313⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3649,(R Z7472 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,Z4704,Z971,Z971⟩,⟨Z1802,(R Z5436 u27 27),Z1802,Z1802⟩,⟨Z2485,Z5830,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z369 71),Z3860,Z7804,(R u71 Z369 71)⟩,⟨(R Z1123 u94 94),(R Z4997 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1969,Z5518,Z1969,Z1969⟩,⟨(R u119 Z2748 119),Z6785,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨Z605,(R Z4316 u27 27),Z605,Z605⟩,⟨(R u121 Z1274 121),(R Z5115 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,Z5622,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6897,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,Z7273,(R u65 Z32 65)⟩,⟨Z800,Z4554,Z800,Z800⟩,⟨Z1614,(R Z5249 u100 100),Z1614,Z1614⟩,⟨(R Z2345 u125 125),Z5748,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z295,Z3710,Z7580,Z295⟩,⟨Z1008,Z4923,Z1008,Z1008⟩,⟨Z1831,(R Z5454 u27 27),Z1831,Z1831⟩,⟨(R u121 Z2544 121),(R Z5860 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z436,Z4050,(R Z7846 u52 52),Z436⟩,⟨(R u71 Z1167 71),Z5025,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z5544,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u119 Z2854 119),Z6810,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z652,(R (R Z4348 u27 27) u114 114),Z652,Z652⟩,⟨Z1387,(R Z5134 u100 100),Z1387,Z1387⟩,⟨Z2200,(R Z5653 u100 100),Z2200,Z2200⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,(R Z7330 u52 52),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z4596,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5274,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2403,(R Z5774 u114 114),Z2403,Z2403⟩⟩,⟨⟨(R u71 Z320 71),Z3759,(R Z7641 u52 52),(R u71 Z320 71)⟩,⟨Z1046,(R Z4957 u27 27),Z1046,Z1046⟩,⟨Z1898,(R (R Z5475 u27 27) u114 114),Z1898,Z1898⟩,⟨Z2642,Z6723,Z2642,Z2642⟩⟩,⟨⟨(R u90 Z485 90),(R Z4132 u27 27),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1205,(R Z5058 u27 27),Z1205,Z1205⟩,⟨Z2052,(R Z5574 u114 114),Z2052,Z2052⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z6837 u52 52),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z685,Z4410,Z685,Z685⟩,⟨Z1453,Z5162,Z1453,Z1453⟩,⟨Z2233,(R Z5670 u100 100),Z2233,Z2233⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6977,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3594,(R Z7393 u52 52),Z141⟩,⟨Z940,(R Z4650 u114 114),Z940,Z940⟩,⟨Z1732,Z5308,Z1732,Z1732⟩,⟨Z2440,Z5799,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z337 7),Z3805,Z7719,(R u7 Z337 7)⟩,⟨Z1081,(R Z4979 u100 100),Z1081,Z1081⟩,⟨Z1928,(R (R Z5496 u27 27) u114 114),Z1928,Z1928⟩,⟨Z2697,Z6757,Z2697,Z2697⟩⟩,⟨⟨(R u76 Z576 76),Z4178,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1226,(R Z5093 u27 27),Z1226,Z1226⟩,⟨(R u57 Z2086 57),(R Z5596 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2936 57),Z6875,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4471 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5188,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2253,(R Z5689 u100 100),Z2253,Z2253⟩,⟨Z3355,Z7061,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3430,Z7195,(R u65 Z19 65)⟩,⟨(R Z779 u12 12),(R Z4503 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1586 127),Z5233,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5722,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z261,Z3658,Z7490,Z261⟩,⟨Z976,Z4722,Z976,Z976⟩,⟨(R Z1813 u100 100),(R Z5440 u27 27),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2493,(R Z5839 u114 114),Z2493,Z2493⟩⟩,⟨⟨(R u1 Z389 1),Z3866,(R Z7810 u52 52),(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),Z5004,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1974,(R Z5523 u100 100),Z1974,Z1974⟩,⟨(R u119 Z2761 119),Z6790,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z620,(R (R Z4324 u27 27) u100 100),Z620,Z620⟩,⟨(R u121 Z1280 121),Z5120,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u46 46),(R Z5632 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3021 57),Z6903,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,Z7296,(R u1 Z36 1)⟩,⟨Z804,Z4564,Z804,Z804⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5253 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u126 Z2380 126),Z5756,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3716,Z7600,(R u7 Z304 7)⟩,⟨(R Z1017 u92 92),Z4927,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1844 u52 52),(R Z5460 u27 27),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2551 121),Z6009,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4074 u100 100),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5034,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5548,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u119 Z2858 119),Z6814,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z657,(R Z4356 u27 27),Z657,Z657⟩,⟨(R Z1391 u92 92),(R Z5142 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2210,(R (R Z5657 u100 100) u114 114),Z2210,Z2210⟩,⟨(R (R Z3118 u122 122) u128 128),Z6939,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,(R Z7341 u52 52),(R u65 Z68 65)⟩,⟨Z864,Z4612,Z864,Z864⟩,⟨(R u65 Z1703 65),Z5282,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2426 u63 63),Z5779,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z325 71),Z3763,(R Z7665 u52 52),(R u71 Z325 71)⟩,⟨Z1054,(R Z4963 u27 27),Z1054,Z1054⟩,⟨Z1905,(R Z5479 u27 27),Z1905,Z1905⟩,⟨(R u119 Z2646 119),(R Z6729 u52 52),(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R Z515 u12 12),Z4148,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1210,Z5062,Z1210,Z1210⟩,⟨Z2059,Z5581,Z2059,Z2059⟩,⟨(R u119 Z2905 119),Z6856,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨Z693,(R Z4424 u100 100),Z693,Z693⟩,⟨Z1461,Z5167,Z1461,Z1461⟩,⟨Z2237,(R Z5675 u100 100),Z2237,Z2237⟩,⟨Z3322,Z6987,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3610,Z7416,(R Z165 u12 12)⟩,⟨Z945,Z4666,Z945,Z945⟩,⟨Z1756,(R Z5420 u27 27),Z1756,Z1756⟩,⟨(R u127 Z2446 127),(R Z5804 u114 114),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z341 7),Z3827,Z7727,(R u7 Z341 7)⟩,⟨(R Z1098 u54 54),Z4984,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5501 u27 27),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6765,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u76 Z583 76),Z4204,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1230,(R Z5097 u27 27),Z1230,Z1230⟩,⟨(R u121 Z2112 121),Z5608,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4475 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1510 62),(R (R Z5210 u27 27) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2269,(R (R Z5694 u100 100) u114 114),Z2269,Z2269⟩,⟨Z3373,Z7071,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3447,(R Z7225 u52 52),(R u65 Z23 65)⟩,⟨Z788,Z4514,Z788,Z788⟩,⟨(R u127 Z1594 127),Z5240,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2326,(R Z5732 u114 114),Z2326,Z2326⟩⟩,⟨⟨Z269,Z3670,(R Z7499 u52 52),Z269⟩,⟨(R u28 Z984 28),Z4907,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1817,(R (R Z5445 u27 27) u100 100),Z1817,Z1817⟩,⟨(R Z2504 u128 128),Z5845,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,Z7820,(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),Z5009,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R Z5527 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2806 126),Z6798,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z632,(R Z4332 u27 27),Z632,Z632⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5125,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2185 u122 122),(R Z5638 u114 114),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3047 121),Z6924,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,Z7301,(R u1 Z40 1)⟩,⟨(R u1 Z817 1),Z4572,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5258,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z5763,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z309 7),Z3737,Z7613,(R u7 Z309 7)⟩,⟨(R Z1021 u92 92),Z4933,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1876,(R Z5465 u27 27),Z1876,Z1876⟩,⟨(R Z2585 u54 54),Z6329,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u90 Z472 90),Z4086,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1191,(R Z5043 u114 114),Z1191,Z1191⟩,⟨Z2030,Z5556,Z2030,Z2030⟩,⟨(R u119 Z2863 119),Z6824,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4364 u27 27),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 (R (R Z1416 u26 26) u27 27) 28),Z5150,(R u28 (R (R Z1416 u26 26) u27 27) 28),(R u28 (R (R Z1416 u26 26) u27 27) 28)⟩,⟨Z2222,(R Z5661 u100 100),Z2222,Z2222⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6952,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3581,Z7373,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z895 90),(R Z4626 u114 114),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1718,Z5294,Z1718,Z1718⟩,⟨(R u127 Z2430 127),Z5784,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z329 71),Z3780,(R Z7683 u52 52),(R u71 Z329 71)⟩,⟨Z1072,Z4968,Z1072,Z1072⟩,⟨Z1914,(R Z5486 u27 27),Z1914,Z1914⟩,⟨(R u119 Z2651 119),Z6743,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u76 Z522 76),Z4158,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1217,(R Z5067 u114 114),Z1217,Z1217⟩,⟨Z2072,(R Z5588 u100 100),Z2072,Z2072⟩,⟨(R u119 Z2914 119),Z6860,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R Z702 u94 94),Z4442,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1471 u61 61),Z5174,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2241,(R Z5680 u100 100),Z2241,Z2241⟩,⟨Z3327,(R Z7014 u52 52),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3616,Z7437,(R u76 Z184 76)⟩,⟨Z958,(R Z4680 u114 114),Z958,Z958⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5425 u27 27) u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2461,Z5809,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z361 71),Z3831,(R Z7774 u52 52),(R u71 Z361 71)⟩,⟨Z1103,Z4988,Z1103,Z1103⟩,⟨Z1952,(R Z5509 u100 100),Z1952,Z1952⟩,⟨(R Z2717 u100 100),Z6772,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4226,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1234,Z5102,Z1234,Z1234⟩,⟨(R u121 Z2121 121),Z5612,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4482 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,(R Z5218 u27 27),Z1553,Z1553⟩,⟨(R u76 Z2278 76),(R Z5699 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3384,Z7077,Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42390 ok42390)
