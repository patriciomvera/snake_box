import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s41048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 1843345) (lf 8855355975473992138780) (lf 1843345) (lf 1843345)) (node (lf 14564237449) (lf 116555346821204) (lf 14564237449) (lf 14564237449)) (node (lf 61029942616135) (lf 738667311682322444) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 117661435084876) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 1117019159479009382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110620845065368920025317422) (lf 891817186803892286) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 7895909108658213191704) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 8265060173910305767468) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 1130525562327777302) (lf 122610110881943) (lf 122610110881943)) (lf 974935)) (node (node (lf 14563877013) (lf 9150548914451132366872) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 9150593965840568942644) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 1130514570432561222) (lf 14832803997) (lf 14832803997)) (lf 3178765))) (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 1116978477548650524) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 9150666041026793046100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805189808295) (lf 7674755343157132083220) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 139271) (lf 10200743947) (lf 139271) (lf 139271)) (node (lf 1062946280693907596) (lf 14362034262) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353741) (lf 1130496974085505032) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 1071967769371410506) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117110136283283) (lf 10201415704) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577454247) (lf 1008900880974168108) (lf 16577454247) (lf 16577454247)) (node (lf 48934106603545) (lf 1130494776941264932) (lf 48934106603545) (lf 48934106603545)) (lf 2056379)) (node (node (lf 85232590957989897410068490) (lf 94568469331996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 9150548933142830039098) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269340830) (lf 1071975466422616152) (lf 123160269340830) (lf 123160269340830)) (lf 3195163))) (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 102266124582956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 1080981565830152278) (lf 114912724082885) (lf 114912724082885)) (node (lf 59930564976683) (lf 972859989864153110) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433735) (lf 15301927012) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 131956428636256) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 1130494775330652172) (lf 14430134467) (lf 14430134467)) (lf 811059)) (node (node (lf 1237015) (lf 7896017195049270280216) (lf 1237015) (lf 1237015)) (node (lf 34638576115739) (lf 7896044232040197341236) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 1130525563401519142) (lf 16711885015) (lf 16711885015)) (lf 7986864191)) (node (node (lf 10537312397) (lf 7822194192156302082076) (lf 10537312397) (lf 10537312397)) (node (lf 15369609413) (lf 954875278302806092) (lf 15369609413) (lf 15369609413)) (node (lf 9445746397716005191888) (lf 7674521149379438624776) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309867))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 123157382692916) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 136347495776346) (lf 5302214727) (lf 5302214727)) (node (lf 7315693645) (lf 8781623046772594769956) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 102263641817146) (lf 14026940557) (lf 14026940557)) (node (lf 1369155862660481040) (lf 810742496966901804) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834406084) (lf 1130512368053829652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1859763)) (node (node (lf 1677910037) (lf 918817893981454360) (lf 1677910037) (lf 1677910037)) (node (lf 4094009373) (lf 8265096207105371308084) (lf 4094009373) (lf 4094009373)) (node (lf 12765561280206010400794) (lf 1130522265537675312) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227907)) (node (node (lf 12819095707) (lf 8486313007608072929308) (lf 12819095707) (lf 12819095707)) (node (lf 13893165251) (lf 9150611993433217990732) (lf 13893165251) (lf 13893165251)) (node (lf 57731139018789) (lf 6272559594774731063308) (lf 57731139018789) (lf 57731139018789)) (lf 3277113)))) (node (node (node (node (lf 286727) (lf 3244363) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 8265096193911231774748) (lf 2885984291) (lf 2885984291)) (node (lf 114362498449544) (lf 1008922871877861460) (lf 114362498449544) (lf 114362498449544)) (node (lf 56631493189671) (lf 792710507210866700) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 126457528238156) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 137999716098084) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 131957436235950) (lf 999906876395864132) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12013756563) (lf 8855139800492854706200) (lf 12013756563) (lf 12013756563)) (node (lf 4094074917) (lf 9150503889449974857772) (lf 4094074917) (lf 4094074917)) (node (lf 118211661586583) (lf 1130494776270176282) (lf 118211661586583) (lf 118211661586583)) (lf 16577781975)) (node (node (lf 32437673631771) (lf 1116976278525394968) (lf 32437673631771) (lf 32437673631771)) (node (lf 5570617411) (lf 918836584605384762) (lf 5570617411) (lf 5570617411)) (node (lf 53332690034775) (lf 1130534361642156102) (lf 53332690034775) (lf 53332690034775)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 8855446047466539712540) (lf 1351717) (lf 1351717)) (node (lf 113263389532354) (lf 1080981565830021206) (lf 113263389532354) (lf 113263389532354)) (node (lf 1108012517094375590) (lf 8781623037976501747732) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253963) (lf 1116976279532273688) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 14362165334) (lf 3288719403) (lf 3288719403)) (node (lf 15101206673) (lf 1130514566271811592) (lf 15101206673) (lf 15101206673)) (node (lf 132507191877809) (lf 8781650096957661364312) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235077) (lf 6862963498122637312024) (lf 117108257235077) (lf 117108257235077)) (node (lf 135252682358950) (lf 8412724198492798189612) (lf 135252682358950) (lf 135252682358950)) (node (lf 66526963769429) (lf 1130512369127571492) (lf 66526963769429) (lf 66526963769429)) (lf 1711431637323710524)) (node (node (lf 86871888846994) (lf 116558702215196) (lf 86871888846994) (lf 86871888846994)) (node (lf 55531042021381) (lf 1080966172667232314) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 1130534363252768862) (lf 1843297) (lf 1843297)) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 11543461932) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 1035951066443415642) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355938164705535475786) (lf 891797395594592282) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695919) (lf 1106026) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 131956697071716) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1130512367516958732) (lf 48933972254741) (lf 48933972254741)) (lf 2056437)) (node (node (lf 10256777031044749778950) (lf 8855247886883911794712) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11584825526706189451290) (lf 8486340042399976734772) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930389) (lf 1130511270018580522) (lf 136904298930389) (lf 136904298930389)) (lf 210014640652350)) (node (node (lf 1302559) (lf 8412490002516081475612) (lf 1302559) (lf 1302559)) (node (lf 15369543813) (lf 8855401037858544992332) (lf 15369543813) (lf 15369543813)) (node (lf 6778806307) (lf 8191120055436793167880) (lf 6778806307) (lf 6778806307)) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 131953475846196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 9150612004428334268512) (lf 7449731143) (lf 7449731143)) (node (lf 16175177933) (lf 8191327237512327004198) (lf 16175177933) (lf 16175177933))) (node (node (lf 1450129) (lf 117656804606038) (lf 1450129) (lf 1450129)) (node (lf 16174686381) (lf 810742498040643628) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834291348) (lf 137998642249748) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 958565)) (node (node (lf 5972893719) (lf 954846689926742040) (lf 5972893719) (lf 5972893719)) (node (lf 4228341791) (lf 963869282344288308) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 1130511271360757822) (lf 6241869901) (lf 6241869901)) (lf 3318163)) (node (node (lf 14966841503) (lf 7527109337371195686940) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 1080976068272013388) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304034852) (lf 7305577262904345001996) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211583)))) (node (node (node (node (lf 548875) (lf 3211601) (lf 548875) (lf 548875)) (node (lf 3422904355) (lf 8855392004271011168284) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 1026937270387376212) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 7674521155976508391444) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 117661971955796) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448525) (lf 138002668888144) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 936857581124190278) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 102264782405656) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 8412670155297269645356) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1130511268944838682) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147497)) (node (node (lf 50031738724379) (lf 8855446045267516456984) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 7896161328929044070458) (lf 13624713411) (lf 13624713411)) (node (lf 6376087639) (lf 138002266128458) (lf 6376087639) (lf 6376087639)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1008923971389489238) (lf 1679437) (lf 1679437)) (node (lf 66527500755045) (lf 792716004769005590) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 11543085063) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 15301640282) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 137997836943368) (lf 1728595) (lf 1728595)) (lf 1153054011731837104)) (node (node (lf 117110136348821) (lf 774702704831594520) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989973884518550) (lf 1026915280154820652) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691900403601495457816) (lf 1130496976098770982) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 2105589)) (node (node (lf 1286173) (lf 125354795368476) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 1035930175990972474) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1585320401457348696) (lf 7453115184498247565320) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 1324114368627269638) (lf 11543593004) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8707854109071898132620) (lf 1035953265466703962) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 999883786651680794) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 16643981319) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400518164) (lf 1130534357749841932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2056439)) (node (node (lf 10671562903) (lf 837753099614896152) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998013082) (lf 7822338320538517733428) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272217) (lf 1130522265135022122) (lf 15101272217) (lf 15101272217)) (lf 2105593)) (node (node (lf 4228112407) (lf 9150359765465805717532) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 1117004865827717196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 7674755336560062316552) (lf 15369789603) (lf 15369789603)) (lf 3326257))) (node (node (node (lf 1188963496839159814) (lf 3252619) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 102815948431523) (lf 12482986042) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 1080987063388291168) (lf 14966989007) (lf 14966989007)) (node (lf 15906480301) (lf 891806191687614506) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 126452897726554) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 7822257251347178405932) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1130494776001740822) (lf 48934106488855) (lf 48934106488855)) (lf 2007269)) (node (node (lf 5972893705) (lf 8855392002071987912728) (lf 5972893705) (lf 5972893705)) (node (lf 1564831) (lf 8855401024664405458996) (lf 1564831) (lf 1564831)) (node (lf 6510321693) (lf 1130522266477199422) (lf 6510321693) (lf 6510321693)) (lf 3514795)) (node (node (lf 1286297) (lf 837755299711893532) (lf 1286297) (lf 1286297)) (node (lf 14027382981) (lf 8265105231896812109908) (lf 14027382981) (lf 14027382981)) (node (lf 130307497435301) (lf 8191020978444014092300) (lf 130307497435301) (lf 130307497435301)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 9150548916650155622428) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 8855473099850629562452) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 693635713455046676) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 918820095555379332) (lf 3473791) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577765) (lf 126458065109076) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353743) (lf 1130485978969063432) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856716849) (lf 1071965570348154950) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 10201284632) (lf 99516071190675) (lf 99516071190675)) (node (lf 134152566636692) (lf 963864884297777196) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798001593970114710) (lf 1130522264061280282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315284696)) (node (node (lf 85231410240267290920763402) (lf 1035911484293300248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 8855392020763685584954) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162959) (lf 138002668781648) (lf 123710025162959) (lf 123710025162959)) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 1080949679992946716) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 8855464093750886432854) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621361843598311524) (lf 7674755344256643710998) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1302673) (lf 13691314252) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 16643981402) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 1130484879725854732) (lf 6107586579) (lf 6107586579)) (lf 1153054011597390000)) (node (node (lf 7822230220957885309074) (lf 8855211858086892765208) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 20938948632) (lf 1116987273641803820) (lf 20938948632) (lf 20938948632)) (node (lf 136903762043093) (lf 1130512369261789222) (lf 136903762043093) (lf 136903762043093)) (lf 2007261)) (node (node (lf 10478164998020038557708) (lf 136349911810076) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 117111747289283) (lf 9150666026733141884986) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321433) (lf 6051198663690790535176) (lf 15101321433) (lf 15101321433)) (lf 3326247))) (node (node (node (lf 188423) (lf 3441003) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 112162266251316) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 126450951569498) (lf 5436465227) (lf 5436465227)) (node (lf 7315742765) (lf 792723701350400036) (lf 7315742765) (lf 7315742765))) (node (node (lf 5436219409) (lf 963869285364187188) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660497452) (lf 6862999537914772619308) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 117112149942421) (lf 1130494775867523092) (lf 117112149942421) (lf 117112149942421)) (lf 2056419)) (node (node (lf 14429708439) (lf 7822338305145354944536) (lf 14429708439) (lf 14429708439)) (node (lf 4094124077) (lf 8855355988668131672116) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 1130507971886301232) (lf 52232909840411) (lf 52232909840411)) (lf 3162371)) (node (node (lf 1302679) (lf 7896017197248293535772) (lf 1302679) (lf 1302679)) (node (lf 12027736546106338197510) (lf 8855446073854818779212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 5534689831825006821388) (lf 1876069) (lf 1876069)) (lf 3522869))) (node (node (node (lf 106507) (lf 3449251) (lf 106507) (lf 106507)) (node (lf 102266259734699) (lf 12483117114) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040714443) (lf 1080989262411546724) (lf 16040714443) (lf 16040714443)) (node (lf 7584211047) (lf 891809490222497840) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570256915) (lf 6641530511643681980440) (lf 5570256915) (lf 5570256915)) (node (lf 12148170915) (lf 837764095804915756) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 1130512368188047382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 991351)) (node (node (lf 10268893321) (lf 8412679151501408124952) (lf 10268893321) (lf 10268893321)) (node (lf 2105535) (lf 1080962874132348980) (lf 2105535) (lf 2105535)) (node (lf 15101305045) (lf 1130514570298343492) (lf 15101305045) (lf 15101305045)) (lf 3227913)) (node (node (lf 1843357) (lf 918820091930968092) (lf 1843357) (lf 1843357)) (node (lf 14027382921) (lf 8855401042256591503444) (lf 14027382921) (lf 14027382921)) (node (lf 9003074083391570215076) (lf 7453160222693544607756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 1008893188419813520) (lf 9150503880653881835548) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 14564335753) (lf 1117009263874228308) (lf 14564335753) (lf 14564335753)) (node (lf 61029942616103) (lf 7969759128750899150860) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350187) (lf 13690945612) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 9150666050922397696102) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 909831585313407038) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403111059) (lf 702645110793535512) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 8412634126500250615852) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 137998776467478) (lf 119311441649815) (lf 119311441649815)) (lf 16712130791)) (node (node (lf 14563877001) (lf 1008889885857890328) (lf 14563877001) (lf 14563877001)) (node (lf 5033730115) (lf 9150611980239078457396) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 1130517868967493702) (lf 14832738461) (lf 14832738461)) (lf 3195149))) (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 8412724189696705167388) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 1026938369496268886) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720846534) (lf 936830093333495828) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 253969) (lf 810731504870522904) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 123159664394326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556881) (lf 1130500272620437512) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312604388730732592) (lf 8191327260602071187536) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 99516339658901) (lf 131951596797976) (lf 99516339658901) (lf 99516339658901)) (node (lf 16577454231) (lf 1026915279752085548) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769431) (lf 1130496975964553252) (lf 66526963769431) (lf 66526963769431)) (lf 893021)) (node (node (lf 102815008792731) (lf 98966515908636) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 1008908577555562554) (lf 1613893) (lf 1613893)) (node (lf 123160269275294) (lf 1130534362850115672) (lf 123160269275294) (lf 123160269275294)) (lf 3277083))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682161262724) (lf 112161729380396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082829) (lf 1117010363385987158) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076801067) (lf 999881587628425238) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695879) (lf 15436144742) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1130496974353940492) (lf 14430134419) (lf 14430134419)) (lf 679987)) (node (node (lf 10256524826167014998022) (lf 8264952076524132401176) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576050203) (lf 837768492777685044) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384921) (lf 1130534359494672422) (lf 14564384921) (lf 14564384921)) (lf 7986733119)) (node (node (lf 14832345237) (lf 7895981168451274506268) (lf 14832345237) (lf 14832345237)) (node (lf 13758931077) (lf 8855392030659290234956) (lf 13758931077) (lf 13758931077)) (node (lf 1859683) (lf 7969669054559328321544) (lf 1859683) (lf 1859683)) (lf 3391789))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (node (lf 32438747488291) (lf 125356405981236) (lf 32438747488291) (lf 32438747488291)) (node (lf 6375989323) (lf 1117024657037197402) (lf 6375989323) (lf 6375989323)) (node (lf 7315693613) (lf 7453376409769309945894) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187977) (lf 963886877550231636) (lf 1187977) (lf 1187977)) (node (lf 11879702701) (lf 8264952087519248678956) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 1130514567077117972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1728691)) (node (node (lf 48929945346069) (lf 8855355973274968883224) (lf 48929945346069) (lf 48929945346069)) (node (lf 11658617006051033448476) (lf 8412670159695316156468) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1810525) (lf 1130525564072607792) (lf 1810525) (lf 1810525)) (lf 3252619)) (node (node (lf 14966579355) (lf 810733701947621404) (lf 14966579355) (lf 14966579355)) (node (lf 14430036163) (lf 1035940071595622476) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076773038304280644) (lf 6493920523659648335884) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359035)))) (node (node (node (node (lf 548871) (lf 3260747) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 8412670146501176623132) (lf 2886000675) (lf 2886000675)) (node (lf 118760544960648) (lf 8855446078252865290324) (lf 118760544960648) (lf 118760544960648)) (node (lf 65428391780423) (lf 8191327223218675843084) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017453136398098442) (lf 3473789) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 13691076684) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 138000521404464) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131957436039342) (lf 1071964470836527172) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14161240211) (lf 9150287705672744402968) (lf 14161240211) (lf 14161240211)) (node (lf 4094074901) (lf 7896161321232462676012) (lf 4094074901) (lf 4094074901)) (node (lf 135804653068487) (lf 1130496975293464602) (lf 135804653068487) (lf 135804653068487)) (lf 2023655)) (node (node (lf 50029859676187) (lf 8412724187497681911832) (lf 50029859676187) (lf 50029859676187)) (node (lf 5570650179) (lf 8486421110491804434490) (lf 5570650179) (lf 5570650179)) (node (lf 6510338139) (lf 1130517869235929162) (lf 6510338139) (lf 6510338139)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 9150593952646429409308) (lf 55528894275619) (lf 55528894275619)) (node (lf 13826097355) (lf 1117010363385856086) (lf 13826097355) (lf 13826097355)) (node (lf 1108016365720617126) (lf 693636812966674454) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385035) (lf 10470088732) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 131955757547606) (lf 3288719399) (lf 3288719399)) (node (lf 16174948497) (lf 1130517864806744072) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 1071975465952804952) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136316053) (lf 7527046284777389129752) (lf 117110136316053) (lf 117110136316053)) (node (lf 135252682358934) (lf 1008900881645305900) (lf 135252682358934) (lf 135252682358934)) (node (lf 53332287332377) (lf 1130514568150859812) (lf 53332287332377) (lf 53332287332377)) (lf 2105595)) (node (node (lf 102265185861787) (lf 117658213859356) (lf 102265185861787) (lf 102265185861787)) (node (lf 11953940565911115702338) (lf 1116994970223067194) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 53332690051153) (lf 138004682096744) (lf 53332690051153) (lf 53332690051153)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (node (lf 1324083581831888902) (lf 123156845821996) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8707854109071898132676) (lf 123152416637018) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13355938164705535475754) (lf 8191327230915257237530) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 927837191354318982) (lf 868363) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 1130514566540247052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007267)) (node (node (lf 10256777031044682629126) (lf 9150395792063801491480) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 837768493851426868) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 1130512369530224682) (lf 16711885013) (lf 16711885013)) (lf 210014640521278)) (node (node (lf 2080595991) (lf 8486276978811053899804) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 9150548943038434689100) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 7453367386077380771848) (lf 7181492323) (lf 7181492323)) (lf 3211569))) (node (node (node (lf 9739988966106397196292) (lf 3359091) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267570048622602) (lf 136351522422836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1035951066711900256) (lf 7449862223) (lf 7449862223)) (node (lf 16175177901) (lf 972868785957175334) (lf 16175177901) (lf 16175177901))) (node (node (lf 1712273) (lf 1008923973335646294) (lf 1712273) (lf 1712273)) (node (lf 132503030833297) (lf 8855247897879028072492) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1130534358286712852) (lf 1761367) (lf 1761367)) (lf 958549)) (node (node (lf 1677893641) (lf 8265096191712208519192) (lf 1677893641) (lf 1677893641)) (node (lf 1432179320012783646) (lf 8265105214304626065460) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6241869853) (lf 1130512370872401982) (lf 6241869853) (lf 6241869853)) (lf 3350935)) (node (node (lf 1302685) (lf 7822257242551085383708) (lf 1302685) (lf 1302685)) (node (lf 15503909063) (lf 1117004865827848268) (lf 15503909063) (lf 15503909063)) (node (lf 130307497681093) (lf 7453151215494289850380) (lf 130307497681093) (lf 130307497681093)) (lf 3277119)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 9150539909450900865052) (lf 6644129827) (lf 6644129827)) (node (lf 50032947060803) (lf 8855464092651374805076) (lf 50032947060803) (lf 50032947060803)) (node (lf 108203214782563847118798886) (lf 7969669061156398088212) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 14227816532) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595533) (lf 138003608412254) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946281) (lf 8191327255104513048646) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 112160387203096) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152566751396) (lf 954857686116761644) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061571222) (lf 1130512368456482842) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121147481)) (node (node (lf 50029859659795) (lf 9150593950447406153752) (lf 50029859659795) (lf 50029859659795)) (node (lf 14161584323) (lf 8265096210403906191418) (lf 14161584323) (lf 14161584323)) (node (lf 6376087631) (lf 1130534361910591562) (lf 6376087631) (lf 6376087631)) (lf 3162391))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 1035913683316555804) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921925) (lf 8855446079352376918102) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642343) (lf 7453367393773962166294) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647215) (lf 11543085067) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 15435874394) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1130534357481406472) (lf 5839167571) (lf 5839167571)) (lf 1085498367919390896)) (node (node (lf 117110136283269) (lf 8264916047727113371672) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120606745) (lf 9150611975841031946284) (lf 8120606745) (lf 8120606745)) (node (lf 12691900407449987498008) (lf 1130500274633703462) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 2105581)) (node (node (lf 15944730714125) (lf 126454307012636) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 8855473085556978401338) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401457348688) (lf 7674476113383164837896) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 131952938975276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854107422429315212) (lf 125351439925338) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194667) (lf 7969759141945038684196) (lf 7584194667) (lf 7584194667))) (node (node (lf 5435957261) (lf 16644104312) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 16107044970) (lf 1450033) (lf 1450033)) (node (lf 121510599237843) (lf 1130485979774369812) (lf 121510599237843) (lf 121510599237843)) (lf 2023651)) (node (node (lf 14429659287) (lf 8264979098121896673304) (lf 14429659287) (lf 14429659287)) (node (lf 1126002723126591642) (lf 918833286070501428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711884953) (lf 1130525563669954602) (lf 16711884953) (lf 16711884953)) (lf 17248952545)) (node (node (lf 6375596055) (lf 6862999529118679597084) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 8191327221019652587528) (lf 15504007363) (lf 15504007363)) (lf 3375413))) (node (node (node (lf 10268778629) (lf 3375481) (lf 10268778629) (lf 10268778629)) (node (lf 102816082649251) (lf 123157785346106) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 1117015860944126048) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 909820590197129258) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 1117015861950873696) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 8264979109117012951084) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 1130496975025029142) (lf 52232641470535) (lf 52232641470535)) (lf 2007253)) (node (node (lf 10268893333) (lf 9150539907251877609496) (lf 10268893333) (lf 10268893333)) (node (lf 12819325087) (lf 9150548929844295155764) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1130525565012131902) (lf 6241820749) (lf 6241820749)) (lf 3383707)) (node (node (lf 15100780697) (lf 8855274910680699322396) (lf 15100780697) (lf 15100780697)) (node (lf 14564253893) (lf 8412679184486756958292) (lf 14564253893) (lf 14564253893)) (node (lf 1099008066820260036) (lf 666609717644263436) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 1008892084881145884) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 9150621005030519259220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 7969732111551181389844) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 918828891648401540) (lf 3506559) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739076749) (lf 14227947604) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206733) (lf 1130488177992351752) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695761) (lf 936859780147445834) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108257235091) (lf 123155503644696) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819259559) (lf 8265105209906579554348) (lf 12819259559) (lf 12819259559)) (node (lf 1777753) (lf 1130525562596212762) (lf 1777753) (lf 1777753)) (lf 140754200477940)) (node (node (lf 85232590831888008332066826) (lf 9150620972045170425880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 9150539925943575281722) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162911) (lf 1130534362313244752) (lf 123710025162911) (lf 123710025162911)) (lf 3293463))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 1116978477548781596) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 9150611998930776129622) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068098150) (lf 909809595080851478) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1433745) (lf 14228185172) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 125359358771296) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 1130485979237498892) (lf 14430150867) (lf 14430150867)) (lf 974947)) (node (node (lf 7822230218758660702340) (lf 9150359763266782461976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1531963) (lf 9150666019036560490540) (lf 1531963) (lf 1531963)) (node (lf 119311441764505) (lf 1130514568285077542) (lf 119311441764505) (lf 119311441764505)) (lf 1941725)) (node (node (lf 10537361557) (lf 6641602571436743295004) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311491) (lf 954875277229064268) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321425) (lf 7674512142180183867400) (lf 15101321425) (lf 15101321425)) (lf 3162411))) (node (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 116560312827956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 1080990361923141722) (lf 5436465223) (lf 5436465223)) (node (lf 7584194661) (lf 7969849213937586257956) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731940489) (lf 98965106933812) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 7527082324569524437036) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510599237829) (lf 1130496974890811412) (lf 121510599237829) (lf 121510599237829)) (lf 2056403)) (node (node (lf 7895918115861830975622) (lf 918817892907712536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124061) (lf 9150503893848021368884) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 1130512369932877872) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 1564831) (lf 810733700873879580) (lf 1564831) (lf 1564831)) (node (lf 12027736550504384708614) (lf 9150593979034708475980) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 59930430972003) (lf 5682263784414951669772) (lf 59930430972003) (lf 59930430972003)) (lf 3178809))) (node (node (node (lf 221195) (lf 3473785) (lf 221195) (lf 221195)) (node (lf 102266125508770) (lf 131953878499386) (lf 102266125508770) (lf 102266125508770)) (node (lf 14966972615) (lf 1117018059967381604) (lf 14966972615) (lf 14966972615)) (node (lf 7449960551) (lf 909823888732012592) (lf 7449960551) (lf 7449960551))) (node (node (lf 10134659219) (lf 6862891440528599253016) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8855274919476792344620) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1130514567211335702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147495)) (node (node (lf 14563877015) (lf 8486466127796380549144) (lf 14563877015) (lf 14563877015)) (node (lf 2105521) (lf 1116991671688183860) (lf 2105521) (lf 2105521)) (node (lf 15101305037) (lf 1130517868833275972) (lf 15101305037) (lf 15101305037)) (lf 3260681)) (node (node (lf 1253521) (lf 8265060165114212745244) (lf 1253521) (lf 1253521)) (node (lf 14564253833) (lf 9150548947436481200212) (lf 14564253833) (lf 14564253833)) (node (lf 1099008066820014244) (lf 7674521151578461880332) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 7896161312436369653788) (lf 1335331) (lf 1335331)) (node (lf 118761216065732) (lf 8412724220483030745172) (lf 118761216065732) (lf 118761216065732)) (node (lf 65427989127239) (lf 765688909446594572) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 123158993305676) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 1117024657037197418) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 972881980096708670) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 8264843990133075312664) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 918828889097732140) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 1130534358420930582) (lf 135804250415255) (lf 135804250415255)) (lf 16712130775)) (node (node (lf 972861642219094152) (lf 83569997987864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5570601027) (lf 9150620987438333214772) (lf 5570601027) (lf 5570601027)) (node (lf 1008927826794610844) (lf 1130525565549002822) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3244301))) (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 8486511165991677591580) (lf 15235113123) (lf 15235113123)) (node (lf 113263389532354) (lf 1035945568885227606) (lf 113263389532354) (lf 113263389532354)) (node (lf 1108016365720846502) (lf 8191327227616722354196) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385041) (lf 963853892201398296) (lf 385041) (lf 385041)) (node (lf 1062946280693858444) (lf 125358687682646) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579089) (lf 1130507969201946632) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 972891875701358672) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525703317) (lf 136349643374616) (lf 117108525703317) (lf 117108525703317)) (node (lf 16577257623) (lf 94565114265644) (lf 16577257623) (lf 16577257623)) (node (lf 53332287348761) (lf 1130500274499485732) (lf 53332287348761) (lf 53332287348761)) (lf 892989)) (node (node (lf 102814874558611) (lf 102265050841116) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042021443) (lf 1035930175722438714) (lf 55531042021443) (lf 55531042021443)) (node (lf 1008928926440472734) (lf 138003608305758) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326235))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 116559775957036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 9150666042126304673878) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 1071939182069088278) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 15435874315) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (node (lf 963886882651390098) (lf 1130500272888872972) (lf 963886882651390098) (lf 963886882651390098)) (lf 13651122103079349665842)) (node (node (lf 84023517438318590189256710) (lf 8412526029114077249560) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 32439015923739) (lf 8264979113515059462196) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043033) (lf 1130500274902138922) (lf 136903762043033) (lf 136903762043033)) (lf 7449862207)) (node (node (lf 14832345229) (lf 774704903854850076) (lf 14832345229) (lf 14832345229)) (node (lf 15369674949) (lf 9150539935839179931724) (lf 15369674949) (lf 15369674949)) (node (lf 6913040483) (lf 8191029983444245594120) (lf 6913040483) (lf 6913040483)) (lf 3457325))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 126455917625396) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 8486529217773582450784) (lf 7449731147) (lf 7449731147)) (node (lf 7315497005) (lf 909818391173873702) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456905) (lf 1008922873824018516) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 8412526040109193527340) (lf 16174686383) (lf 16174686383)) (node (lf 9002984002601856041108) (lf 1130517865612050452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9224480056518695862450)) (node (node (lf 1677910025) (lf 9150503878454858579992) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 8855392017465150701620) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 138000521297968) (lf 6510321755) (lf 6510321755)) (lf 3285391)) (node (node (lf 12819095703) (lf 8855247889082935050268) (lf 12819095703) (lf 12819095703)) (node (lf 15503777987) (lf 8855473095452583051340) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280612) (lf 7010429357724455305228) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875)))) (node (node (node (node (lf 155659) (lf 3342667) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 8486457122796149047324) (lf 3422871587) (lf 3422871587)) (node (lf 118761216065672) (lf 9150593983432754987092) (lf 118761216065672) (lf 118761216065672)) (node (lf 61029808136231) (lf 972854492306014220) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 3506557) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307651620) (lf 131955086458956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716473473078771728) (lf 138001460928574) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1080995317645164718) (lf 909835983359918150) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 954857685043019820) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 1130500273828397082) (lf 122609976533143) (lf 122609976533143)) (lf 2023639)) (node (node (lf 32437539397651) (lf 8486511163792654336024) (lf 32437539397651) (lf 32437539397651)) (node (lf 6644392003) (lf 918836585679126586) (lf 6644392003) (lf 6644392003)) (node (lf 6510338135) (lf 1130522267282505802) (lf 6510338135) (lf 6510338135)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3473755) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1026906484061798428) (lf 55528894341157) (lf 55528894341157)) (node (lf 13691871426) (lf 8412724221582542372950) (lf 13691871426) (lf 13691871426)) (node (lf 9076870067985174806694) (lf 738672809240461334) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253959) (lf 810733703893778460) (lf 253959) (lf 253959)) (node (lf 4228259887) (lf 136353804124246) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 1130522262853320712) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419117745) (lf 1071978764487688286) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99516339626117) (lf 7822194189957278826520) (lf 99516339626117) (lf 99516339626117)) (node (lf 135251876954262) (lf 8855446056262632734764) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526426865689) (lf 1130525563267301412) (lf 66526426865689) (lf 66526426865689)) (lf 2056429)) (node (node (lf 102265051635858) (lf 10469720092) (lf 102265051635858) (lf 102265051635858)) (node (lf 11953868503918561476612) (lf 9150593969139103825978) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018385) (lf 5460866824533992112136) (lf 53332690018385) (lf 53332690018385)) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 125355869110316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8117504253868195217548) (lf 1080987063388209242) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13355938164705535279146) (lf 972862188887408666) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1187857) (lf 16107233392) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 15435907174) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 1130517865075179532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007251)) (node (node (lf 10268893331) (lf 7822257240352062128152) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078634) (lf 8855274923874838855732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368537) (lf 1130514568553513002) (lf 14564368537) (lf 14564368537)) (lf 210014103650366)) (node (node (lf 4228112411) (lf 774704904928591900) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1008918473160212556) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 7674728314962298044424) (lf 15504023779) (lf 15504023779)) (lf 3244337))) (node (node (node (lf 1188959098322862084) (lf 3391859) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 112162668904506) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 8855473106447699329120) (lf 14027448523) (lf 14027448523)) (node (lf 15906676941) (lf 7969786166841337839658) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1035945568885194763) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 9150395803058917769260) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721031) (lf 1130488178931875862) (lf 52232775721031) (lf 52232775721031)) (lf 958517)) (node (node (lf 48929945329673) (lf 8412670144302153367576) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564859) (lf 8412679166894570913844) (lf 1564859) (lf 1564859)) (node (lf 6510321749) (lf 1130514569895690302) (lf 6510321749) (lf 6510321749)) (lf 3449251)) (node (node (lf 1302681) (lf 8264979100320919928860) (lf 1302681) (lf 1302681)) (node (lf 127008023044291) (lf 9150666036628746534988) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307497681061) (lf 7674512144379207122956) (lf 130307497681061) (lf 130307497681061)) (lf 3309887)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 8265105201110486532124) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 9150611997831264501844) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526599) (lf 8191029990041315360788) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 1130480481410842632) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913489) (lf 972886378143219782) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (node (lf 134152566751380) (lf 8855392013067104190508) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076770979996205891734) (lf 1130514567479771162) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8121032793)) (node (node (lf 50031738740763) (lf 8855464059666025971736) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 8412670162993851039802) (lf 15235326147) (lf 15235326147)) (node (lf 6376087583) (lf 1130522267685158992) (lf 6376087583) (lf 6376087583)) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 8855473069064303984668) (lf 99517413499013) (lf 99517413499013)) (node (lf 51132727140427) (lf 9150593984532266614870) (lf 51132727140427) (lf 51132727140427)) (node (lf 66528037642341) (lf 7674728322658879438870) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044590002182) (lf 12080701492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 868442) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 666609718516678668) (lf 6107603027) (lf 6107603027)) (lf 9445818464107209818288)) (node (node (lf 6641530511650192507012) (lf 8412490000317058220056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 20938391576) (lf 9150620983040286703660) (lf 20938391576) (lf 20938391576)) (node (lf 123709622509781) (lf 1130507971215212582) (lf 123709622509781) (lf 123709622509781)) (lf 2105565)) (node (node (lf 33537051025421) (lf 10469851164) (lf 33537051025421) (lf 33537051025421)) (node (lf 14295802051) (lf 1080966172667363386) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401323098192) (lf 8190984947447971807240) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3359083) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745419427) (lf 136350985551916) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898083468) (lf 1080989262411497562) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742821) (lf 765702103586127908) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288473609) (lf 16643981323) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 16643981418) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530437) (lf 1130488178797658132) (lf 119311307530437) (lf 119311307530437)) (lf 2023635)) (node (node (lf 10671546515) (lf 837753100688637976) (lf 10671546515) (lf 10671546515)) (node (lf 9224227823600260169882) (lf 8265060178308352278580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9150593986187843240088) (lf 138000118644778) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 2105585)) (node (node (lf 6375858207) (lf 7527082315773431414812) (lf 6375858207) (lf 6375858207)) (node (lf 56630687883331) (lf 8486511192379956658252) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007331) (lf 8781623031379431981064) (lf 15504007331) (lf 15504007331)) (lf 3424565))) (node (node (node (lf 10268844169) (lf 3408249) (lf 10268844169) (lf 10268844169)) (node (lf 837765199746654370) (lf 125356808634426) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13893198023) (lf 9150666047623862812768) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929895) (lf 8191327239711350259754) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812127763) (lf 85772107743256) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 8412553061706957799468) (lf 1482931) (lf 1482931)) (node (lf 47834326425623) (lf 1130500273559961622) (lf 47834326425623) (lf 47834326425623)) (lf 2007221)) (node (node (lf 84122774184073) (lf 963853889181499416) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564849) (lf 1008905279020679220) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 1130534361105285182) (lf 6241820701) (lf 6241820701)) (lf 3178761)) (node (node (lf 1286289) (lf 9150422815860589019164) (lf 1286289) (lf 1286289)) (node (lf 13356277897) (lf 8486466160781729382484) (lf 13356277897) (lf 13356277897)) (node (lf 1099008066820260004) (lf 8781316788803793485836) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 1026906483659063324) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1080980466318524500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941351) (lf 8191246162823429537812) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 918828892453732493) (lf 10200743943) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 792728653582860428) (lf 131955623329876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948557) (lf 1130493675550572552) (lf 16174948557) (lf 16174948557)) (node (lf 62129454063665) (lf 8191327257303536304202) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626131) (lf 125354526933016) (lf 99516339626131) (lf 99516339626131)) (node (lf 12013854871) (lf 8412679162496524402732) (lf 12013854871) (lf 12013854871)) (node (lf 53332287348821) (lf 137999044902938) (lf 53332287348821) (lf 53332287348821)) (lf 1153058410315284696)) (node (node (lf 85232590957989897477251082) (lf 1116976278525526040) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 963872580879171642) (lf 14161633475) (lf 14161633475)) (node (lf 123160269340878) (lf 1130525566756962392) (lf 123160269340878) (lf 123160269340878)) (lf 3326231))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 810742502000967812) (lf 9150666010240467468316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928820162629) (lf 1035945569153761366) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621361844068098148) (lf 936831192845123606) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1695889) (lf 14362402902) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 126458870415456) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1130488178260787212) (lf 14295916739) (lf 14295916739)) (lf 974931)) (node (node (lf 7822230220957683957892) (lf 6862999526919656341528) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638710399003) (lf 7527109350565335220276) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272279) (lf 1130517866820010022) (lf 15101272279) (lf 15101272279)) (lf 1153058959936815324)) (node (node (lf 10537361549) (lf 6862963500321660567580) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182403) (lf 8265096220299510841420) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305049) (lf 7969660047360073564168) (lf 15101305049) (lf 15101305049)) (lf 3195179))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1117019159478976602) (lf 6376005711) (lf 6376005711)) (node (lf 7584194637) (lf 8191327236412815376420) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187981) (lf 1116991672695062580) (lf 1187981) (lf 1187981)) (node (lf 11216124826914795126800) (lf 7822230229749414133804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510599237781) (lf 1130500273425743892) (lf 121510599237781) (lf 121510599237781)) (lf 2056371)) (node (node (lf 1253401) (lf 8265060162915189489688) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 7896161325630509187124) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955625001034) (lf 1130514568956166192) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3195139)) (node (node (lf 1826975) (lf 8264952078723155656732) (lf 1826975) (lf 1826975)) (node (lf 12027736550504854511622) (lf 1026932872340865100) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731139264581) (lf 6051198665889813790732) (lf 57731139264581) (lf 57731139264581)) (lf 3211577))) (node (node (node (lf 352267) (lf 3506553) (lf 352267) (lf 352267)) (node (lf 102266259726498) (lf 136351925076026) (lf 102266259726498) (lf 102266259726498)) (node (lf 16040714439) (lf 9150666049822886068324) (lf 16040714439) (lf 16040714439)) (node (lf 7449960527) (lf 8191327243009885143088) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403094675) (lf 7526974227183351070744) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 9150422824656682041388) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 1130517865746268182) (lf 119311441748119) (lf 119311441748119)) (lf 8121147479)) (node (node (lf 119307280507017) (lf 963853890255241240) (lf 119307280507017) (lf 119307280507017)) (node (lf 17181425840) (lf 8486511179185817124916) (lf 17181425840) (lf 17181425840)) (node (lf 15101304989) (lf 1130525565414785092) (lf 15101304989) (lf 15101304989)) (lf 3293449)) (node (node (lf 15100747921) (lf 8412634117704157593628) (lf 15100747921) (lf 15100747921)) (node (lf 14564335813) (lf 1008922871206723668) (lf 14564335813) (lf 14564335813)) (node (lf 1892455) (lf 675616916899020812) (lf 1892455) (lf 1892455)) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 954848888949997596) (lf 2617548835) (lf 2617548835)) (node (lf 972891882010476680) (lf 8486511196778003169364) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 57731273252903) (lf 7969786150348663422988) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416811) (lf 125358016593996) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396644407632502292496) (lf 137998105485324) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131957436235982) (lf 8191327254005001420868) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14161207443) (lf 8412417942723020161048) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8855355984270085161004) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1130493676758532122) (lf 122609976631495) (lf 122609976631495)) (lf 2040055)) (node (node (lf 1269787) (lf 1080947480969560088) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 9150666023434607001652) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 138001997692998) (lf 1826911) (lf 1826911)) (lf 3162383))) (node (node (node (lf 1597575) (lf 3342681) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1008892085552283676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532354) (lf 117654858448982) (lf 113263389532354) (lf 113263389532354)) (node (lf 1071983720075411622) (lf 972858890352525332) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647185) (lf 83571944144920) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 1130512367248523272) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107185) (lf 999917871512141912) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516071190661) (lf 6641602569237720039448) (lf 99516071190661) (lf 99516071190661)) (node (lf 104465551376534) (lf 1116987273641672748) (lf 104465551376534) (lf 104465551376534)) (node (lf 66526426882073) (lf 1130507971080994852) (lf 66526426882073) (lf 66526426882073)) (lf 761917)) (node (node (lf 837756402579759250) (lf 112160655638556) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55531042086981) (lf 102261695660090) (lf 55531042086981) (lf 55531042086981)) (node (lf 122609909481630) (lf 1071978764957499486) (lf 122609909481630) (lf 122609909481630)) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631049348) (lf 117659287601196) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912724033677) (lf 1026943867054456922) (lf 114912724033677) (lf 114912724033677)) (node (lf 58830516477995) (lf 738675008263716890) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695903) (lf 868359) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 15301689444) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 1130507969470382092) (lf 1744981) (lf 1744981)) (lf 2023669)) (node (node (lf 10256777027746147745798) (lf 810731502924365848) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11584834534455804051498) (lf 8412553066105004310580) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101272277) (lf 1130507971483648042) (lf 15101272277) (lf 15101272277)) (lf 210014640652382)) (node (node (lf 990878240020267148) (lf 8264916049926136627228) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295801989) (lf 963882477557563468) (lf 14295801989) (lf 14295801989)) (node (lf 7181475939) (lf 8191093033839028895752) (lf 7181475939) (lf 7181475939)) (lf 3522861))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 12080463924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 8855464099248444571744) (lf 6375989319) (lf 6375989319)) (node (lf 16175177957) (lf 8781559997477323096102) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940553) (lf 1117009264881107028) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 8486313016404165951532) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 1130525562193559572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 991349)) (node (node (lf 48929945346057) (lf 7896161310237346398232) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341807) (lf 9150539922645040398388) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 1130534360165761072) (lf 6241869909) (lf 6241869909)) (lf 3293443)) (node (node (lf 14966579351) (lf 9150395794262824747036) (lf 14966579351) (lf 14966579351)) (node (lf 14430101703) (lf 9150621000632472748108) (lf 14430101703) (lf 14430101703)) (node (lf 107598678076771388835266596) (lf 7231790286609372577804) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309885)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 954848890023739420) (lf 6644097059) (lf 6644097059)) (node (lf 118761216049288) (lf 8486529211176512684116) (lf 118761216049288) (lf 118761216049288)) (node (lf 65427854647335) (lf 8781623033578455236620) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 136353133035596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716473473078755344) (lf 138001997799494) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 131407076245678) (lf 8781560015069509140550) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 8265096202707324796972) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 1130507970409906202) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2039929)) (node (node (lf 50029725442067) (lf 1008889886529028120) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277955) (lf 9150503897146556252218) (lf 13356277955) (lf 13356277955)) (node (lf 6510338079) (lf 1130525565817438282) (lf 6510338079) (lf 6510338079)) (lf 3293455))) (node (node (node (lf 873787397950718084) (lf 3490139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 8855464061865049227292) (lf 99517413499043) (lf 99517413499043)) (node (lf 13826089154) (lf 8486511197877514797142) (lf 13826089154) (lf 13826089154)) (node (lf 62129454243941) (lf 765694407004733462) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385055) (lf 963856091224653852) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 15033172058) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906966672) (lf 1130525561388253192) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1153054011731837136)) (node (node (lf 117108525670533) (lf 7895981166252251250712) (lf 117108525670533) (lf 117108525670533)) (node (lf 135252682260630) (lf 9150593961442522431532) (lf 135252682260630) (lf 135252682260630)) (node (lf 66526963769369) (lf 1130534359360454692) (lf 66526963769369) (lf 66526963769369)) (lf 2056413)) (node (node (lf 102265185853586) (lf 123155772080156) (lf 102265185853586) (lf 102265185853586)) (node (lf 11953940561512599404548) (lf 9150611983537613340730) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944728738600517712) (lf 7231754255613330292744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 1324114368157466630) (lf 126455380754476) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707800064226900869260) (lf 1117015860944044122) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355929156955920744490) (lf 8781623041275036631066) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1140957193) (lf 16107044875) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726246480931749908) (lf 1130525561656688652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2007219)) (node (node (lf 118207768879251) (lf 7896044216647034552344) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004372998078618) (lf 9150422829054728552500) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711950553) (lf 1130517867088445482) (lf 16711950553) (lf 16711950553)) (lf 17249018081)) (node (node (lf 6375596059) (lf 8855211860285916020764) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1035940071327088716) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635)) (lf 3309873))) (node (node (node (lf 1188963496369373188) (lf 3506547) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 96218878664867) (lf 116560715481146) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448519) (lf 9150621011627589025888) (lf 14027448519) (lf 14027448519)) (node (lf 15906676909) (lf 792726999885283370) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 1117010364392734806) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 7527109346167288709164) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775720983) (lf 1130493676490096662) (lf 52232775720983) (lf 52232775720983)) (lf 2040053)) (node (node (lf 5972893717) (lf 8486457120597125791768) (lf 5972893717) (lf 5972893717)) (node (lf 1564847) (lf 8486466143189543338036) (lf 1564847) (lf 1564847)) (node (lf 6510321741) (lf 1130517868430622782) (lf 6510321741) (lf 6510321741)) (lf 3482023)) (node (node (lf 1843359) (lf 8486340029205837201436) (lf 1843359) (lf 1843359)) (node (lf 8486466157489704943750) (lf 963886874530332756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 7969660049559096819724) (lf 125909316706469) (lf 125909316706469)) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 963856089278496796) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1035944469642133588) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526567) (lf 675621314945531924) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 774704907479523460) (lf 3441023) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390243469) (lf 125358553464916) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948559) (lf 1130484879457419272) (lf 16174948559) (lf 16174948559)) (node (lf 62129856913457) (lf 999907975907491910) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 9150539918246993887276) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061472918) (lf 1130517866014703642) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13872496543863466164312)) (node (node (lf 50031738707987) (lf 9150611964845915668504) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624729795) (lf 954865382698156090) (lf 13624729795) (lf 13624729795)) (node (lf 105784551419033653416149022) (lf 1130525566220091472) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227927))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 9150620974244193681436) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162635) (lf 8486529212276024311894) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621357445551800420) (lf 891795196571336726) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1187975) (lf 12483354682) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 16107044954) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1103463281961631756) (lf 6107619411) (lf 6107619411)) (lf 1153054011731607728)) (node (node (lf 7822122132367603810436) (lf 774702705905336344) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 171531867422744) (lf 1080958476085968940) (lf 171531867422744) (lf 171531867422744)) (node (lf 14564384981) (lf 1130511269750145062) (lf 14564384981) (lf 14564384981)) (lf 2007277)) (node (node (lf 10478164998020038606868) (lf 131951865233436) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15369543875) (lf 1116994970223198266) (lf 15369543875) (lf 15369543875)) (node (lf 123710025179345) (lf 5534689829625983565832) (lf 123710025179345) (lf 123710025179345)) (lf 3309863))) (node (node (node (lf 73735) (lf 3391851) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 102266661453876) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 1117018059967332442) (lf 1695823) (lf 1695823)) (node (lf 7315742797) (lf 7969786163542802956324) (lf 7315742797) (lf 7315742797))) (node (node (lf 5435957257) (lf 837768495797583924) (lf 5435957257) (lf 5435957257)) (node (lf 1369121227842879504) (lf 136355548954736) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510330785989) (lf 1130493676355878932) (lf 121510330785989) (lf 121510330785989)) (lf 2023603)) (node (node (lf 14429642899) (lf 9150422813661565763608) (lf 14429642899) (lf 14429642899)) (node (lf 4094124085) (lf 918833287144243252) (lf 4094124085) (lf 4094124085)) (node (lf 51133398212635) (lf 1130534359763107882) (lf 51133398212635) (lf 51133398212635)) (lf 2105569)) (node (node (lf 1302683) (lf 7822230220953321111580) (lf 1302683) (lf 1302683)) (node (lf 12027664488512300269574) (lf 1008918473831350348) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1035953273856082082) (lf 1071931485487693832) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473717))) (node (node (node (lf 684626317392527492) (lf 3424633) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95669055742114) (lf 126456320278586) (lf 95669055742114) (lf 95669055742114)) (node (lf 14966972619) (lf 9150621013826612281444) (lf 14966972619) (lf 14966972619)) (node (lf 7584211051) (lf 972870984980430890) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422773267) (lf 6346382606463792283672) (lf 3422773267) (lf 3422773267)) (node (lf 12550840499) (lf 8486340038001930223660) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1130507970141470742) (lf 52232641372183) (lf 52232641372183)) (lf 2023543)) (node (node (lf 119307280507029) (lf 8265105198911463276568) (lf 119307280507029) (lf 119307280507029)) (node (lf 17248542897) (lf 1026919677798596660) (lf 17248542897) (lf 17248542897)) (node (lf 6241755165) (lf 1130512371275055172) (lf 6241755165) (lf 6241755165)) (lf 3211529)) (node (node (lf 15100780689) (lf 7822338307344378200092) (lf 15100780689) (lf 15100780689)) (node (lf 14564335815) (lf 963886875604074580) (lf 14564335815) (lf 14564335815)) (node (lf 1099004218327990436) (lf 7231799293808627335180) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 85769021243420) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1117009263874359380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143297191) (lf 891794097059708948) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828892453707908) (lf 10201653272) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693907620) (lf 136353669906516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027432081) (lf 1130494775062216712) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488510992464) (lf 972888577166475338) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108525670547) (lf 126454038577176) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819161239) (lf 9150548925446248644652) (lf 12819161239) (lf 12819161239)) (node (lf 66526426882133) (lf 1130534358689366042) (lf 66526426882133) (lf 66526426882133)) (lf 140754200461528)) (node (node (lf 85232590957988797898440714) (lf 9150666008041444212760) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15235375299) (lf 8265105217603160948794) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926440472734) (lf 138003205652568) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162395))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049378) (lf 98967589650476) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388872717) (lf 9150621006130030886998) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030211084331) (lf 8191327228716233981974) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302663) (lf 15033491552) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 15033253984) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1130493675819008012) (lf 14295916691) (lf 14295916691)) (lf 811091)) (node (node (lf 7822230220957885309060) (lf 7527082313574408159256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33539064422427) (lf 7822257255745224917044) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709622509721) (lf 1130522264866586662) (lf 123709622509721) (lf 123709622509721)) (lf 7986864223)) (node (node (lf 86322065875085) (lf 7527046286976412385308) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295867589) (lf 8412670172889455689804) (lf 14295867589) (lf 14295867589)) (node (lf 15101272273) (lf 8191020976244990836744) (lf 15101272273) (lf 15101272273)) (lf 3244331))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (node (lf 58827026571307) (lf 12080332852) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449747535) (lf 131948912394330) (lf 7449747535) (lf 7449747535)) (node (lf 7584194605) (lf 972867686445547556) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 963872583899070522) (lf 11879456909) (lf 11879456909)) (node (lf 1369155862660497424) (lf 7896017206044386557996) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311307415701) (lf 1130507970007253012) (lf 119311307415701) (lf 119311307415701)) (lf 1859795)) (node (node (lf 13745439023113) (lf 8412634115505134338072) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 954862083089530932) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955625000986) (lf 1130517867491098672) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3219847)) (node (node (lf 10671579287) (lf 8412526031313100505116) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 8855464088253328293964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930430971973) (lf 6124985642184786214924) (lf 59930430971973) (lf 59930430971973)) (lf 3227961))) (node (node (node (lf 614411) (lf 3187075) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 116561923440716) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1080990361923174502) (lf 16040845519) (lf 16040845519)) (node (lf 7449927759) (lf 972874283515314224) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 7822122132363240767512) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 7822338316140471222316) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 1130522263792844822) (lf 122610110881991) (lf 122610110881991)) (lf 974951)) (node (node (lf 10268876937) (lf 8855401009271242670104) (lf 10268876937) (lf 10268876937)) (node (lf 1597507) (lf 8855446060660679245876) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 1130534361507938372) (lf 14832804045) (lf 14832804045)) (lf 3326217)) (node (node (lf 1843353) (lf 918820093004709916) (lf 1843353) (lf 1843353)) (node (lf 14027366537) (lf 1026937269984641108) (lf 14027366537) (lf 14027366537)) (node (lf 57731273482311) (lf 7969732107153134878732) (lf 57731273482311) (lf 57731273482311)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p41048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x261e396872105420a944c2c2c7014102b6005872d0e4202ec17380dd05420a94050c21704f9002e25c8d57015a0dd46b3828519a2037425c8d5706ea359c056828519a20a04697804b1f2e025c0e08ceb037a347c05081b100150286025815d02d601dc659400b815a12e46ab83751ace0a1466882811a5e012c04b81c119d6026c15481db00fa03cc050800b1a0a01640e581430f2a1e5c3af87630f421e2c0cd80b510163d846c9897d9b52254622c8f828017028405684b91aae0dd46b3828519a20a04697804b012e026c21882a903b63e5c03e800b1016364c2ac8da91dae366c4a884eb12fa14346c4497d88b20e1c02e83d70ff21d6c40784890d3a36aa4a8c1f90b39202e2188f0d088a110c6c48d7f1b36017422d8381033e36a423b85a30b4e16a42758edc8ecb21fc3fc419f88b601740e780b50f0e1e2c3ad8763101e1ff4243858907ad002e6b3828519a2070467580f305520a04697804b00fa002c6c98f0d088a110c6c48d9b00ba116c0cf8da9039e066c16ac0b50f4222043c4419f9e1a11dc2d181f30b723d42005cd67050a33440e08ceb01e610c4154807d05aa366c22c800b1ee236a44a8880b0eca1e8c0cf826103e226124a8c07d0e42107c20d8261070e25446c481f31dfd002e0cd87a10f461d7c3b28789101602d4005841a85ab10c476b84471b5235fc7b081cf1f3902861ba8d67015a25f46c980d91b363b5c6d480a10ab23414396872b1ace0b5406a8cb302f21ac44c3497d83b63e5c1b783750196359c2368f848143161c05180a103b602b425c8d5700fa1b6c36881411ea6050c3ca875f0f4206640cd82610ab2364c7868d890a3213dc50b897d03e6162c6184f9d8706066c20d87a310ba202a7bfcf7f0f1d3e6e24e809a9f331c840d54f978dba1b44030806306593e560f08f4a9f27050c1258f918f3221743da4f8f81aa3e360a180691f171e4c7c4c87f0ee93e1e221842a9f0b03646cd4f5381de03d47a94f839dae366a7c0c79b04163dfe1258f658ed21eda056c6db0da229247b280ad03d207846d48d1f0b2215645238d931e1a14627bec2cb06593d1e44a8857910e215a056cf4714a21c8452084b91aae09940564f7b861a28fa7a3c721148229244d081ab1e8d3d960f28f6f1eca347a7bcc7b7016a1da43c74f6f8e423dba7b2ca510e42290425c8d5704ca29240c880ad134112e63908247858e09e2056c8b111662924056837503f2359c5258f650b16366c76b8da8815b1c8405680af1ef6347c0e58d051ef21f2418f875b1a861ebc1258f77040a12e46ab423f847e007c1234f7b839202a40518721035606ec0d881bd19d6334401d80850f061d7c3e58f79815e028c1ba82d71acd3dde05780ad1eeb082c1254f738e4207e40d54f718e42074c0e78d051a3e3dbe08181ae9edb0b5c7b5c0b51ed31f247b3c87f0f0d3d9606c82d70f921d6c3c380b508b2116c7af4f638092025a7b0c46708c63d7e6c48f0d1b2514fe36d86d1149224342c8858b148e292c29f85129ebb018c165821504b5219e350876f8ede219a7adc72d0db21b2402280470bf13d6637c87491eaf3ae438b4f55804200b411e4f539e96347a7a6c72f0db61b247a64f518936101c7a7c0e300ed3d361e284e09e971c840d74f4988f6169a7a3c1911a3d3ca62b38f289e8b1c340a982ff06553d0e37983bf0afe13827a0c6f30a721c7279fc21f04421b923b8c77110f93cf62b885b09e77054c1964f39832206da79bc6f90e953cd60918eef8dea0bd418a45b38e5216cc77788849e671c1c7934f319e5616c2797ceed005d3cb62d886eb096620ec40d84cc9e572064777c88710711f563948eef0fa93ca625a84cc8a831c142a08f278ea21c623d4c7a9103721e440d4f2588e23c8e07580ca9e43205c78fc89310511c6637787189e3b13e440b881f9126207a78dc8790fa93c6617682e501953b3611282c904ed1db636c86cb1d9912e61638274870b1ca444188890ee61db4414884b108a15742f185e50d7a0e1401f8613040e12e23f9c2c504ed12e625a84b9075a00643f9887f0eb13c5e43b887910753c5637885f30e761382789c2c704ed3c46286850702193c3e02f80e500ed0c4618880ff0269109e1cb84269e1b11d41cb842e9e171bd41894f0982e63c1e07d81349e0b04d401482429e070b6c780c7af10fe1f221a9c72106a53bfe23d81e70a1a167a77ec0bd018e080a77dc7ff1df321743cc4ef783ba168a77ac0c3005d3bce37485e91de31ca44228eef90f22222776c21904361b92775c477085d3ba635786b905863b9e23f80ca9c3b04042624e159c4a38542788e1c9dcb07742cf4ee381c607640bc82029dc305cc76fc0fb026d1c7e2bd84548a9f153c38f4edd87ae121c76dc7f91db321fc4074517823208bc017442788ea109a288c5170daa1442769cca90ab232ba2d0c3911da516762d080c70b393b5e0ee85bb1dab11c42d14ed388823b4623684269d9f08ec119802e9d9b160c39e4ecb9126220a764c2c904f13b1e10e82748c9b195c20a864c9d8b21d4421c88710853b0e1468ec18e521f14434888a9d7f1b6c3668ebd8ce215ec39e45618ad210542b04ebb8aca157a254c4950952032a75cc8731d6f224c4484eb5821606a2759c4bd097e00ba758c65915a53abe2b28589096e157238bc6e70e2d) (ReplayFast.packedGroup 6 0x98416d87c90eb61e1c3d780b51fc23f9e0ca8d089fcb34f46c18fe108d21edc3b4880107b20f741c384eb1b1611dc2d34fe3840a09f27f0c20b04993f7e1c383d89fbb05940a14fdb870e13dc1ef4fd98c1a0f627ebc02904f93f5602d872104963dd41028d451fa70b1c13e4fd18a1a169a7e7c46508d23f2e6ae8f0d1ab519f632283870ab2108219acf0d1b09002619a89870972018c00586dd0d9200246a28cc3055e01e406881db063e33cc7e38fcb0cfa3ecc7a58f9903761e5400e8029062a0a2c11e8d228cfb01647de80b519421e2c07187630cfa3f363cb81429f97117c2358d4f1f933b5c6a94fc781de03d47ca8d0a8cfb05740b080770086336a069cd131e1a3452004c0d300160ad403e8335130e12e416580630e5a1cac39081db063e002465d867d050232fc10a8fc70d6a333434c8ad304c229ea7e3c72d0db21b2476b8ccf08d6074c7de8c95008a0ffc2f982409f7b016406a816519af02d43c3878b0eb61d8c3ba8797127301a400181428cfb016415a807d0cfa24e466680eb14a2032c322846d199524e606c845f1f6d0b7616e80b48cfb1cb439581cb03a632f46678f9903763b5c0f88cb90d6a33340b086991271002615a807d00c61cb4395828501a200245288a490cfa19dc2ca8a531a023c9435a467d94a222c433e8f6c80130a1415a807d01a2018c3ca872d0e56294433b867d14a6002435a8f251f591e5636e86c91e963e640dd801d005206c40f88315047a1e5466b816112191e56068803d0ebf021416b853f8f06108e44087ca81a7002c15a807d066a261c16580630dba1b2466281db063e33d40698d630a7e11ac144875f1a4a343410a8f4b1f3206ec00e842281a733d402c82b500fa1cb43958ed70d6a357c069845f0f2a34347da80f5016a1e2c3b187970296050c27581690b3a16e46b047959f3206ec0f88cdd02c23ef229fccf5056a01f46b1846b0ebe34347cc81bb19ba058429f475f83a6016407a87950f2e1d7c3b181b30f16337405a80cd019e328c0bf8fc5808601da3cac1d300b2052c0a184f709de05946ad8d6107f6328a3afc7950f2e1d7c3b187a10f16066c05a8559019a034c6ae8d5f1f8711b4065433583b60cd27e0cf5101693efe43887969f7b248433b89229f771cb439586b09f731e5c7a9c8710f153d463c684479df2050a19ac2cb01ba0cd47a880630016032c18f8fa5088e09fc7a94fb7816a1a6416ec78f05ba3ec63b487ce9ea71cb439587211ea63ecc7da8fad1dae11dc35a8fb1039633f467d86990c8a2ed40ca8c5e9f63345c68a86990c8a2b4a7d6cfab1a36074c6764fab8396073c6804f539ea634346a28fab1e1a11ec6ae8fad1ac53ebe00383d89ea7251c22b821500c61b64368800901b23ebc6a7846f1ea53ebe06c8fab1e1a11bc23d8d8b1a2e365c7d6c6450ab22ad27d5c21500c61b643688f538c46096a677c6451569002615782d71eda1f24004805900ba1d6c6798cf90f763c34134864519f5251e03d807d1a15124e06c80d51955111e10a804b0dba1b247b18423862a08f219ac2cb1ea2018c005872d0dba1b2414f8f5303b60c7c18980dd01963e947b18493084628fc18686dd0db6043466e8cd319aa0abc0e5807b08ae016407a8f6d01b2035419a86db0db2325c672804108da11bc04d8ef5088e0e82211cd071f62108a249c72d053e1cac7b18fb71f5e251c35a849301363eb46778d0701ea3eaa7d6c2811a1633cc7d68cda9f6f3ec47d982811f6b34340e58cf49f67342c0e58cf29f6333bc0e58d06928f1cb414f8f630dba1b241898faf128e341c211c07b08453ebe6868d2519ea33747d6c0f506693d8e0e08f62866b01641868161066a050c7c7cfa90fb5251e1408d0b19e6016407a8947012e00c4024804119b63e3c6504947838207c466d830d02c2251c33b89488847115c396829f0dba1b6c6928cef1a0e348c02c80f51f56026c04b84310382043466b8ef502c20dfc21181431a561e54322875f100e10727d5c059006201240208cd7193a3e3e0b08f8e9f5321fc3c94fa780d23e8e05a8f679ece1dd27cdc4f702951e8e42e87a29ea7007c39682cb1ea20a7c00586dd0d920c7c12b83131ea63e6c7d18d2319e6037404b81c103e2336c1868161121d3e6e00f872d0e562b3433c8ad30d6a03847cd4fa38e42098433d8a769ea7294433d8a4e9ea31c847a9400b8e5a1c840058f51015a0b2c1ba829f1ea7087413e40ad9ea234bc6a1820700b6002c13f80ad014602bc1ba8f851acd02b605683751acd02b67a88d2f1a86081c056800b04fe1cb439086dd0db61b4416982ab053e0b1c13e802500523e5468f807b1f463e4c06c80d51b3632cc0ed8ed70806032c196846f1ea6143c0ad4fa38e420b1c13e8025015a115c7b080cb03d236a27c9c2ab00b63db27a8c1db1ea13e267c487ae9ea7016c0ae81791a0a3d4c0e58f929f3b072c0a14f519ea23e9468f800b052e359c7ce8cb301aa015c14a8d57055201f4056827f06de3e5c7d180cb0eb6115c3d78f6d1eea072c6a1831f1a093e960de8f989f4703543e482d69f4300d40b580689f3b3d440258f9d00be02b436e86d1065a3e7e0bc80769f3b017c05686d90da20b2c10a80cb04b60fa43114f8585ae3c041254f8390fe1eba7b8c05f00ed3d460058eff86ea261a76ec8810f41)) (q (ReplayFast.packedGroup 6 0x4c0028f8c9273015c3be879b1271425e2358f609a4b21743f540a18e4234940508d44a12b0b0c3475091a122347a840c2172101424e03081e70a02056a848c3431aad423e2178d5c90071fbc40142938e420a4c13c508da00202d2845c217047942263c480b4a10f02d42468ed90f0d421616186aea10735141a18d58a1031c84148827aa0ff013c83ec215047941ee02b80cf010a01ac83cd0310f0941de07a8142a0eb159425b85890abd41ce34186d90da21cac396907282db05b40b38cd2a0e7188c23786aea0e30af413e506f8e421f0282ac7fd07b1403e06f8297201d3f8e1ba8d0c8f830874162827c8ecf1f0400c88330ecd3f163948875110e22127b3cf6700d53e5605c80bf1f893d3e1c383d69e531aa43454ebb87d614623b8c7711039232e0ed83750d921b748258f951f4a0c54014801d130e08f2463c8951057221c4154539918e232c29c88c9124205940b08f4e918f231c4658d0f06ea1b4436e853902820cb4004836f03b62ad446481ff03f62afc065858b08fe346a465c8c70a722ad4464872103ae06bc0d5801d01fa07c40fc81f512422afc03b858b0aca232c2d8816702c6325a465c58b107220f4443883f1056226c75d86bd0e95231e29c81410dba1b441b2832a90ef21e443b4539956a232436486dd0da214e453383150626013c463905d065607640b980fb1da624840ad8c9b02e234642808d1b0b162afc0fc85351dc1231e29c8a670dba1b2418a8313009e043c3908a79156a232c46488c706ea076c836904b02e603ec7698d0d1242056c64d836f063e05c406a8d091a320aac7f185010f6e346c2ca88330b2620a63c780b48a93343c7b78cf68a731c8429c8ced03ae06bc0d580fd0a9207c4490454999a61cbc36486db022a05bc0b58a9b19fe326420084e68a730c1c55a86c90da21cac7b78f2912420ccc2a48ad5102e1c74449853910522a6c08a84b50ace33542af80fb0272162c0fc8abe9e533dbc39786c90da21cac36d817b02e61c7468c84e315aa2a6c28f8153155115263768ab50d921b44395833315aa1c7428d8539153604547944539956a152429c8abf0b3a41527a7ccd51936010c7a7506d99da412c669506b904620fc44d4819910e20627f1c05b0e423dd41258fe31a151f2e13687bf0f7a21c444087b30f963f84834c5fd20cf0b7c3488686a0cb1a4434450638e0216343a550619ada11946ba505f8e4209ec13c8029018a3d2a82ecf6f20b71b74368832aa0b300e403650578e560df282ac58b1a353dbe0ef8f6e837f1c840df4fe78e4200cc01a8cc719be06fe07e81bf03593eee06e8f629123224c4488f368f2b0b4c3ca800b14a219dc7dd8a529f3f342c3228d149da7038c7cf48b19da6326a3cac4b903b61b4436e82cf0e421e541968f6f128e41447cb8a41149222c482a868f0d16032c2fe8691019a07d41008fe71342168c2c981911a35415622b847908e611fc2ca8f6d01b2365c6c585591a2d16560ca85951a351e5616781db09720b4c1b2872b0e5a0c7c3ca86890d1e11cc35c47958e560b4c33986c90da2187c38d88b314aa1b9c37c8749112a221c415886d0f2922ce395872d1dae11fc823479591662944524872114821b4436d8519148e16446808d530552415468d8fa50f2a333a82ac4b703220d144d086c503f2191c7578a4aa0a711cc065505185520aac698504f88fe168a7e3c0591aa6352c7e381d31f3541361c38018a05b119c231902c9ffb036c7fe504b81fa3e52824c05f0e561cb403b80bd01ce411e35c868aa0671a24347869108ae0b7233fc2cf0556016c7c984570d1e1a2c2fe86911e063f82223c44700b61e343da80b50cfe094a812d033204a330a822c0db00ed410e2db85148ec735347868d4a8eb7016c15780b50f161d8c3d987870eb61f247f0867905bd4106163872104f209fc7c9503f84161834129503d80b63dd4128860d1a9540ee05a8f539ea63dd281cc8710f6540de6798cdb194240d60af8142a0670a2c1428d22a06321c43bc502380b6408a817c6451a7540b669d8f0d1a7140ae02c80b51f72052a814c4eb09ee169c6a047e391261f8a221cf0d085633242218d8288471ef421182daa04f13bc6135025850232fa811c03500d1408636e86d10659407e69d860d1b0114fe29f8088a03b22043c1501b9a1234543068f0d1a253b2e36287291d9621aa80cd0150e95405e3738f37202b1ca476588908ee71dcc448874aa0273adc42050119b0640146cb500f8096025a806c1e5200a354c0e7807f00b6403405a80d901aa353c1fc8ca0a01b016c805c78b0ec61ecc128500991021ef27a9cf530f65401e02d8fe0a00b11ec7e850039a7632a47f080d51e0540063c3887f0f013ffe026809a9ffb010404b4ffb8e4219dc5d84a358e42316c5d9819114693fe639780410086071a7fbc0330ed201b41268775002e1d6c3fc83d89f0f11b47c34faf88ca11a46c0476b900602d43b587908ed31ebc3db875b0ed21dd44008fae9feb1d8c7f9c78b0169124e24982af0e42251c6858d4b1a9e3284234869918b62ecc0ca8ff1816a1e1c3c5875b0ec61dd43fe8faf9f5e01b27f7c0b507b21e2c7f6c8710ff93f9e0f28f6f05be1f243ad87870f5e02d41288fe69fd70a5413c4fe98f6e20cc4004fe580fa0abc3908fe508be1a6463f8c5b1766) (q (ReplayFast.packedGroup 6 0x72406380c500ae44140ec81db03ba43a485280b50f1222043d087bd100e447485190f70336445c6b250f7a23a3c34889911b222a03d40d0835b06860d146468d731ada1914876841f002e0e2c1c685770e7e43dc134511b9a0a446c6ba511d99f2352c6b5911b81ea44661a181a0a22f066c0ce80f5068633da88accf719f6423c87650a18e8a4282889d0e71a8d44463a28d56a21f1e4405a51058cfa0a1c0eb90d720de251c0e480c7018a015c0ec81db03ba426c8748f9b214a0d0c05a878911021e843de8807220a4424786910b221a443c07a8198a21f324c87cc7451b1d324e2b583430c8a15642ad908f04d609b420e8c930e820d8487c510d9a02156467d510b9b5215647af51099b121d146c2510583ae435c8378947018a031c33e81db21d2072402b828703ba429405a878710fe203c34590a30d221aa46c28d830ab212248818d80a1d343a415982b51ad6428c6ba50e9a0de351c6a590a32139438e3b184651aad42de84e90e2a14b031c06290b7212e361485290e8a16f1a2c85186a91b0a11746c1509b9ad635cc78685591ad93e6e3b185591aa519f60eb90d720de251c0e480571f36426c33e8d1f1a16441415a80b4a0b719146b64d6581ea33ca33ec67d20b63e6c1e990d720de1b4436d81db03ba35946a38d75216e33dc28c84f71ada19142ac8c26a1c7351c15a8d748cfb416c84d8f9b03ae435c83789470392015c0a081e521c6351c6ba82b5016a1e244408807216e19f46b650b783ae435c83789472136072402b905b1f3635d46a382b5016a031c06280bf216d416e1b281d920b5441e06380b90e5e1cb404b809d00420134217844aa1cf439c6ab5105a1363e6c86b80c7018a02fc87990b7a16e10ba881c431085544060af806aa1ff10c424350fd82be051287dc03700d943be02b90eea1f3084c10890f78cca3b2a87ac4f719f543ce86b906f03ae43c629c8f9f1a3d43b63228420a1d71d146c950e78e8a354a84ec2b3213942de3c588710ffa0dfc016805721320f6284dcf9b08d2119c0ee8da89f370f4c14380c7018a019c34586a91f36118422d8d8b085e0e442044f9ba136031c062868f0bfa075c86b906f00ae42dc7cd83dd07b213dc1bf8387085e076467d4f9b928e07243fe87ff10e221743c58799016a0acc68581d919e603d47cd50b780ae031c0e490d720de075c4a380c50d1e17f484d90b7050e1a2c354869103ba354c6cb82b3091a02d42d487911006015c1ee83d909d60e1c2ce90eca16f204c40a88710fde1ff43c883d9016a0dfc1c382b3215b10bc6a6509b83ae426c0ed8d0ea137031c062868f0bfa072402b8d6503b6076467b80f509ee0f743ff885d0f3205940a24d6583ba076c6b94287850e35940ed8d589acb435c14380c7018a1cac3968d651f9e359c34590a30d72356c230909b1ab9359686b906f050e351415981d71a1a0d0c64589470392031c06280570e4202d43c488810f421ef44038d651ab63c346ae908f2146359c3228ba704da09ac20e87410aae156c0098213042219940cc90a986c23b2a847c2b30686005400b81a1083209b26b2c1d721ae41bc4a382871a8a0acc0e48057016a1e2c43887fd018e359485483d906fe0e1c84750a9818e03142fe860121593d863a28d62850f075c86b906f128e072406380c50e561cb4143868f0d1617f430f86910d72120c7b082ad03b207748548ff103ae435c8378947055a072402b80b50f1222043d080c71a2636146a58cf9068603d40d082dd0ab20a142218d80a1531cac39686b9018e42dc6c28463215142de395872d0d72031c23384612136363a7f8c0571fe13d860ee828721ae031c062868f0c3e17f40eb906f128e072402b81d903b633dc86c8d6b1ae613dc233876b07b90a1e0eb90d720de251c0e48057001243647b081dd1a1e32346ba8d471ae607648758cf7016a03d43c490e7110219142ac87a10f7a201c0d0819b083e10841a2833f0aee1cfc00b838d07160a1c1344f61a1ae41bc00490d91ec242dc875c46521d542de0ee90d7001241bc86c8f6103ae251c0e48057016a1e3442e87eb0e8a42dc85a8d529ec3075c86b906f128e072402b909103ba36a47b090ef816a1e3442e87eb06d543b606380571b1e3c342178d8506fe0f62875c46b08d2077419a50e99e1a363a143c2871d95439e0e490d11ada3c346b590e589ee40aa7d7cfaf1b1211846c950e39ae6079c67b50e18f0e02d286fc77910e21f3416f50dd9f0e35b286dc05700e1436685382ad1a8d435e0ec9020a1ab251c68590d384163de2069c46308ce034a7b4c0b51ed20b7a868c46308ce35b47868d6aa19f433c15c82bb1a69433e6a182b71ae90cd619a8d8ea19b15646ae50cb816a43263c3887f0eea01b2863c645174d3de67bc824ca18b035406b8cf50d5233f2861c8330f6e0932860c1eb201d42fe0b28f8ca17b09fc13c50bb84a242e678082de90db221c43686c4a16f077468d406980ae01a285ac34306d53e8e7d18070a16713ac2d4859c80d300dc03450b18bfa1a3a857cd57210234ba856c68f1acd42ae02b806aa153426c6c050a785660aa46ac50a5818e031423084651b0a36a4851c61f0d1d42863228d8e837f00cc01a8cc1037e336284fc057007201aa84ec2bb1aad426e24e842aa13317f412d4f8d80ae24e441987b70496) (ReplayFast.packedGroup 6 0x274026844a84c7362c22e8ccb0106162c243419f8ab2073c03d8197222a416c3b141979b16117481340c1832a065c131819f211a030416787611ae54236680807b211a35cc810837520de358c6a980d502ca0aa449c8fbd1066115c3e7868b215b1a4416f508d8e420d0c3b08d53004a09f20cfc191032a01ec02b90ad033e120c89482a705860b3c16490dd1a8e43446ac80cf00660a148468084a253067c23982870d1644a4252c42b085e1294896c027019544a60cf84730d1e17f434586a90ab2098c0ca807b1aba0354810906f214635346c082a921af119c7f8419fa15a01ec397872d21ae11e4215842f08620dfc1c88455010244a415382cf21ba067c84d51298e5a435c23c842b0e5e10bc1c88455004e44b2893c2810f29435e856855904c6065403d910d1ada362c22e902106ea41bc6ae8d4d21770aa47de50ad8ab21c841a190d7004a009c06080c304fa42b2131c197032a015c03082630ec235cc167831f1a82449c239868b0d1e1a4435485fd2176358a893c287059e015c397872d1b2e035c88e91291b1d44766cb807b08b244748938d52a23b365c22c807b208241361ba8d628ec301ec143872d0e420d0c6a9906f059209e488a827d1a82363c1028217056e34b401b87611b2e11cc88e476180ae035c22c8f79016a17f43c4868f110211f43ae904d1b09098e03080570ab2435c131909b059e0c7c3b0847322621a2c3478f0d0d221aa42fe8d3b1aba42ee06a82ab21751d8603090d704c6426c16782870ab2065403d872f0e5a1d8488f912988f210ac217912581960e4406e8454a23f362c22e91288ec3098c03090d70ab2065488f8f9b08ba44546c5426380c2435c2ac81970322065403d805707a6119c892912f090611cc89890dd1ada033c019842b085e10c41bf80870f0a1e0c43888810ec21e2400c8263016944c623986d90da20b3c347831f0c5144be0ca855900c2435c1e98467224a01ec397872d225211e4215842f08620dfc1c88455010244bc15382cf214a4372897c72d00f606542ac8467225211e4215872f085e0e4422a8061225b0a1c395868b019644ae06f86b8a253015c6b68d8b01ae0c7c69d9127856240ea7bfcf7f016944960308287223e11cc8668d4d1a8e10ac167868b22471294065511f80c20a1c397872d223e11e42159115085e351c1c882cf08aa448606e80caa23f01ec7c9c7211a9a35b46c582c720de09e406b8d3b04fe3e4c87cc3751ab9435e2ac819500f60a1c39687210686435c7cd906f059209e413e8205042e44546c090f908de447634580cb0d52445e07082a4a22b1c84164827d005a442e23c842ea1f3015c6c08d8b1a7611f406b845d056e1a3c879c5fd1ef1435e1a185590322065403d828700ae0f4c233905b090603ac23990cd1a9a431421580cf0066032c2188087054e423282dc4670ab201ec143872f0e5a409c23c842b085e10c4016837f0722115482d80dd214a032c1648d4ea04f015c3908d4d1b1641bc16480d7204d433623986d90da241bc16490c98c521a3a852c07b033f035c0cf505b8e420a9c15680cb04fa037c6a2502784fa34ec10b82b71acb34ac33ec0b5006e4322143c0c5018e075c14380d5019e035c33e8d0d197a345c7c38f2921e519f614380d7019e035486b80c7018a1c840ed81dd0cfa110c6b28d9d219a409c6b98d8f1b520d0c8635027a19a359414380cf01ae031c33e844303b61c848138ba7214a1d1482d50a59aca1c8481380c5018e435c14380d501ae19f46ce81d91a0a366c8528b9d09de16346d185bf1745429686b81d9018a031c14380d501ae19f46ce8d9b1b1207748525027a19a031406390d7050e035406b867d1b3a3594067844303ba076c0ec86d10db60d0c67b8d751ada191487c8513204e35c287cc1db050e035c33e90cd068635bc1fb8d6aa19b031406390d7050e035406b867d1b3a07740ed90c1a0de444a852c6d10db60fdc2894d9d8d16428c6ad86a91b05359614380cf01ae031c33e844303ba076c06a90d7018a426c6b2910b21f219f40ee80c5018e435c14380d5019e035c6b2910b20de3e6c0ed909b0686076486687210ab219146c290a51b3a059c0f68954a14b0a1c06b81dd07ee365a6b2c68b214642946c1467d83ba076c0ec828701ae033c86b906f0da21c8436d83d30a32359433e9113222e0d0c5d38b9d2236191488a90c0a23736a427b8d04a22f1b6c36883d30a3235cc67b8d751ade331c27b8f8720b6309a33ecd6503ba076c14380d7019e035486e91152182156433e8d62a22b43dc3a29105999e3e1c6cb50f799a23e1c6cd50c1a1f2364a33ed0d720de0a1c06780d703ba43140ed90dd0686076486680f51aca02940eb8947070e15646d48ccf0c8a19f48608d2ca1bb35cc6b78cc70ab24372866d10d19763e1c67e50c59aa6330c6a785591f0e35326b2c6db03ba1b440ec83d30a32076c14380d701aa435c83780c7018a1c8434590c50ece359487b86a9210643346b150f78e4235bc6cb8343219b13dc5ce4d65850e035406380c50d1607740678d65214b1aa46628d631f0e43326b2c287018e07741e980d7019e019c6cb8ccd0ab2362c215844508111d9e6a286a91a9d19f602b803704121d9c1364287a1ae075c06380c50cfa0a1c6898f0d214643ca143c67d050e075c86b906f128e)))) (q (q (ReplayFast.packedGroup 6 0x1e043a287caa1d700cc0444d6599823324405c60d1fe11f2e03d82870e42355c13c827d04fe00b410b842d1a5e10c44058037011233420cfc5590182425c0e7807b1b26067c3e58d4d21d635b416582c10f7e3592875c559018243aa3e5c19f018215643e547bf81aa43e20cfc0c10ab2364c0cf8d4d056a425c0e7807b00ae448c05a80d51aba0dd43df5123818215646c9819f1a9a0ad43c588710f6643ac6b6818b1a7635f61ba8008833f03042ac8d93212e073c03d819f01aa033c6ae82931995359669d875b1ab91f2e6c982c70f7f1d146b6419f80ae1c84837827d1a76085c15c8d648317015c7ba40c180f60a1c02b80c1033e062c7868479085644542178d850862354c1bf83911afa00e43e58d971f0e333c067911d054e0b0c1668d631a820a14105826700da40c43df511d88f210bc0139117a2461a2a3e5c07b00ae035c22d87cb054e0b3c6b981cd21951f2e22d80d70d161a3c34885fd09123b6c3e7418b833e030403d80571b1e062c2399117054e0b0c16682cf0592358c6a08d731aa6035410581cd223a361489484170f9544a602b80b50f0e21fc1f8877520b235f288ec4611ef2181c6d25117831611cc0cf8d8f018201ec143868b0d52358c3b08d53222e3eac0308f22a22f0aa406a868f0bfa015c81d8d85214635041058fe11ef21ecc20b88710f7e09b281dc0d508c23fc20c5c19f1b1e01ec02b8d9701ae11640c582a7059a0b3c1648d411ae6354c0e6903a832721c43d98f748317067c6c78d9708b2035c02b81930d161a440c58d53222e02bc0e68fab1ae60dd418f8d631a823c0616f8f011ee9445e34785fd033e363c22c80d700f6015c88b8d73223a3f7c6c290a31a820ac48694fdf88b2015c7ef51178d1e17f422c80d700f6015c15980b50f121e2c44088710f421ef43fe87b3211e1f3c6c290a31fc235023e7c05707b1062e3458691033e365c06b80c100f60a1c02b872d0e4241bc13c827d1a8209fc012821701960bac6b182a505560b74046818b1349064e0cf8d8f1b2e116406b8057017a11f46c28387222e35cc0c98d530f9e02bc7d5831f1a820dd46b191259eea1ebc3b4911f90fe17f43e48d2da15a1a223e7c19f1b1e0e1c22c80d7018201ec02b911d07b217f434486911a5a116405a87870f1221fc440880f0f7a1f3a88ecd8f08b2035c03d80570ffa21c43c580b51a5b0aa482641938e42365c06b807b00ae41bc13e8d41040a085c696803700da1dd443f87590032064c88e5117833e11f46c28387017a116406b80c100f6015c0e682631aa60acc05a87870f121e2c43f888110e2203c3de87fd07b217f434486910f9f12242188415086610e41358d7d199e164e13f8ffe84c7015c390906f04fa350410b82b70cfa34b20cfc19f0906098c16482cd05860a9c0648559039e01ec3e78f0d08563e1c217837f1af2435c24e80570d0e17f488685931a71443602b84671fea415286bc0d5019e331282ac05720a935e62ac81cf00f6015c8628763019e00cc23390ca8f9f0b2416682c3054e015c6a68d5d1a7603541058d910f9e36041f88d79007201b43ba887f0f5e092a7c9c2831d951f3e06a84670c0e3fc22c9c20b0d0e17f42c98f78833f098c16782a7019215640cf909b1ada35bc215842f08620dfc852419f84c60b3416182a7019215640e7807b00ae067c3e78f0d085610bc218837f07223e4c2fe86870d22435c6af8d831af6035423380392195435e0e7807b00ae035c22e80b50f0e21fc84cc80f09113e4e0e7807b1f26357c6c180d521ad3e4e0e7807b00ae035c22e90a521a634e23e7c0571b1634ec06b845d2075098e2ac81cf00f60a1c02b826308e61a2c34786910d5217f43b084a51a9a357406a82a905be1f343e7887110661ecc3c78fe1016a34ec23390a31b01098e143872f0e561cb47c9868b04c610ac21780270722032c895845484c73e4c34582630ab235b41ba872b0e5a1ae27c9c2631f2615640e7807b08ae11f423c8d811ada447c6c5910d01ae03d427b902b055243e27c9c559039e01ec143872b0e5a3e4c3459099085e009c78c86b8a1331c846b68d8b1a9a035c22e906f04f234ec17490411ab93e4e03d845708f23e4a131c0c104c60a1c239872101d622dc06547618e4209f4012911684c70a1c397872d04c611e4215842f004e4492131c19f056642642ac81cf018201ec02b910d1b1603d406b845d016a1e1c3c4878b10fe2204438880f0f421ef43fe87b3033244a46c5845d01ae030c05e847d1b021d841318266833f15640e7807b032e067c23c8027085d42661438061213244be2398f22a247448c21551178e5a1c8413c827d0196085c88b509980c2073c060807b050e015c397872d033e0acc84c8f0d08f210ac21780cb0d1610c41bf8391019a1a4422a80df225e360c6ad845d1ed144be0e7807b00ae119c8528f691abd42662ac81cf00f6015c6c580d708ba02d43c3878b10fe21c440787fd0f664264894c68b0d1e1a442fe90d11b02428c7f08d3aa1a3117406b8057091a16241ee509980f615646c580d7039e015c22e80b50f1621c43fe878911021ef43d0878710fe203c3ba8061050e02f423e8d810ec2099c131819901de0054001908d87ae01ac82dc4eb02ba056a3b0c057040a005c10583d9213234ea131c1b10e5e1cb413f8263012e) (q (ReplayFast.packedGroup 6 0x433c02b90af040e092a2cac1cd00f60a1c02b847f0b4616a42ca906f059a428c3458d4b21361a4466787f90ffa21fc438880f0f16123405a82ad0ecd1656143847f0b4e07342ca904d204e426c80284ff1fb234c46a88cf3218b059c7c6509ba13636046a58459219a360a84dc3d308c2116c6a690cd1b15413615682b71a65409e143859508fe073403d8057016a1e2c43887fd0f66333c8138d4b1e9e0b24858502788fe169c27581cd00f640147ec819f19e53f66395872d05921a2c3b086b89e9f015c3908d391a960b2413e82050499333e143847f0b4e13ac02b8f4f0f970f4c6a690cd204d165623f86d90da20b0c347862900ca122e07480ca833f03d481540c18db21b4439080c1033e36a42458f0d1b0a1f2c6678c931ae616540ca837500123504316860d14ed16566d48595056a11a403d8057041634de3068f789927333c03d81cd0686324a667c0cf01ae4412649cda9056a3c346c2846900ae02d43c3887f0f02324c6b18ff11afa365c7c3846d1a6e333a6bec72b0e5a1c8424186990d6a19ec5da4c939e1a36a46c28469056a015c05a878710fe1e2c43887fd0f66324c031878911021ef44078287057e35946cb8d7d0f9e17f412d82050cf609b26bec2b506fe005c216826d086219dc2444c939b520ad46c28057207e35023e5c0c1033e36a42458f0d1b0a11a403d8d5320de350415c860d1926128c6b981cd0f95324e0cf8d530916035486282bd1ac51f2e7868ff11b09122e060819f1b52363c24580d5019e358c66783751ae60a4c6a9864506861c8453c44a58c5a18345d84293857a0a4a245c0c1033e36a46c78465091635cc2518d530c8a12942cacd7d1a811296060819f1b52128c6a9807b030e1c841ba8d630eb6165453c44a380ae1c8483782c70972350413e827f0572081412587af10fe1f2416b904c891703040cf8da908ca01ec02b81cd057602d43c488810f421ef4403848b20de354c3228343192609b40098198891703040cf8da908ca01ec0e68057057602d43c488810f7a35042458d530c8a0d0c105826c8917067c0608da908ca01ec0e68057057602d42458d6309461a5c6d244a385763da2245c78911021d743c3887f0f02067c03d80570e420af4149827904fa333c13f82050066104e87580850826063e0c78018833f03040cf848b094612943e580cf01ae35f486e47cb891603040cf84a3094a35d415a9097039e01ec02b80b50f0e1e2c43f88710f02203c3fe90ff0012356484d87cb1ade3f6486e4d37850a34da87fc0c1212e01ec0e7848b033e128c2528d75056a015c05a878b10e21ff43c3887f101e0a1c15f8d65226a41661ba8d6e9af3015c82a86751af1415602b90589af31234244858908620f5c1bf842c894b073c03d84a5057e44cc25282bf20a912966bc82b3094a41563a29054a14b127c06550598f9e0f741bf858921fe10b282ad0970566015c05a878b10e21ff43c3887f101e1e047868d891ace1f2c87b8d9b1fb30a142368d37a20643aa252c745050e359484b8057016a1e2c43887fd0f0e21fc4078f0d1b121f2c6cd44a3833e030425184a51a6e035406780d721ba0b048954d378182067c24584a3094a35d4064842f07220dfc1538f0d212e073c03d8057016a1e1c3c5887f10e21dd43fe8fd9058244dc886860d20b234da7ecc0c11aea015c84d8fd91a691296064842f06fe0a9c7869097039e01ec02b84a5016a35e606780d70e8a43da252c7450f1621c43fe909700ae36242c883d68947067c6bc84a301aa033c06b90dd06ea44aa251c48b018235e46ba82b5033e3c3484b81cf00f6015c05a87870f1621fc438880f225244dc3d987fd050e162c3e590a508da1294215842f004e0dfc0659055094619ec33c8c70a26f35d469c875b1ab544a6060909700f6073c2458d791aea0ad402b80b50f1621c43d987fd0f0e21fc407819f1e1a0a1c6b29129226b3c343e5912d86ea35aa894d0a51b0543e61ba8d34a14b0ad402b903f1a7935e6060819f0916073c03d83430e8a35e2252c46d09493fd61c880df08a935e66bc80cf01ae43da6bccd4304160acc84b8057016a1e1c3c4878b10fe22044388775101e1ef43fe82671af2359c891828507223344222842c9af33c346c49097050e1f2c6cd8d6588da03b451ad12d085d1f2e02b85910b160f5c243837f086210b2245c0c10f96122c8378d7d1a8d122e06087cb1aea425c0e7807b1af2122c15382c7057a426c69a8d590c1a03547f8448b9af203043e58d75033e431424590cf055e0ae41ba8d3289171c8413e802d085a10c4217846d04f209fc3688f0d0db218b484b81cf00f6015c395872d016a1e1c43f8781101e43ac6b28293012a1ad42c58f9b146a122c69e860d1b053e6e33b86791ff606445194d75801635d26bcc19f1e1a030484b81cf00f6015c6ab8d31057235e48628ff5207935e60608d571a620ae47cd819f019210ac217843106fe42946bc503d8f660ae481e47cb833e1f2c06482a721f20af4894913381aa035c895d0d71f0e357a894c0c1033e10bc1c89097039e01ec02b80b50f0e21fc3ba87452247015c82c8d7ea1f3030488847cb833e030486287cb20de4442862c2870e42033406a80cf01ae431413e8025019611b46af829319991f2e0608365219e067c84b81cf00f6015c05a878710fe) (ReplayFast.packedGroup 6 0x11c4395872d010a1ad40cc8d7508ee11ec22b80c9030e1b6436887210c5a124c13c827f031e06543c28b8b8c1a35f469947858e423fec5d9418f8a7e01ec02b818f1f6e357229fc2af057234ca249c05700ce3514698860d092502160cc808520de1e12042c199018211fc6ba847708f611c406486d90da218b40428b8b0a7e321c0cc8375198d14fe397872d010210e4228853e97171c846a6901f04f23fec1748bb28a7f1c845c6867b171502160cc80c108ae01ec0ca81910a7e08440428c8785261e161ba8d46810b0664060847f1aea11dc22b8cc3010a330229fc199018211fc6ba847708ae353469d808585720212108c033070e10e404387850f0621c444087fd102214fa0ccc0c1050e084406680d501ae1fa40cc82831a563b5c1b285870dba1b448088330850711c423d8d828333030410880cf01ae321c06a87e90f760d0c066828700ce0f4c0cc85a31a560a0c7c3842b088a16e42034d2b80c60afc0654199818211dc0cc4c879dae3332141c3d3082e3b5c6c58d9b0c8a0a0a3f4ced71abd1eee76b84a5999a0a4c6a744439aae0a4c66844178db21b4469541998422035c06780d5014e02940e680c108e225446c58d5f199a0a4c6a78343033222043f4836a83331e843de880703310a0e1e986d90da21c842528d3c84230304143844305660d0c20b84111e1a11dc2d18211190e0a0c4aa8da3075b1cac396848308be3d7c1c2c2cd208d0a0e0608477085e0e447868d77191e0a1c2d185a906fe009c21584310822161c03d8d391af619cc6448d5b1b46082c01c805700da1dd43bb877910fe220443887af0f761fd4409824d04da099c1d683af091e172c32c82830ace18bc1c24d7b9e1a10447af845f1b45321e10880c1050e105c23b85a308861cac396846908b6321c6bd82cd12aa44748234d7b88ee10bc1c882870b4610ac24d82b300ae34f46bd803900da1dd443f87af1ee9321e0608477050e168c215849b1b3525562178391004e10ac39682bf1aca032c06f871e882f110c0e680c1050e084422b85a7190e105c6c0900509fe33ec6c6816712aa36546c9845f1fd5365616690a292ab33ec1598f8d1a75105e06084430422321c1a18459082e0a1c22b85a30b4e161c14387211b4613fc0ff8ed712aa1d040b38d949b473b5c6c14c898db21b44161868f082618a2643c46108b63faa135c2870426169c27580571b1209ac27f80f5028a059c6d14741a02233f22adc05721e509ae6c490051a09084e23d847f1b11084622182b3068601ec0e690ee83330d0c15981cd00f6156c2ab908f0c8a1074136826b0862199400982090426084413f8741033206c41b080831d96321c64490d38096027a859d01f21a5409e2d4848c9a570b0c864495188e211fc6cd453f80ae0f5c859848688870734060807b0e4225442088f0d08ee10ac2178431005a0e4469590af222a09f413d82bd04fe43dc7af8d5b1aee117c01c84430a7e409a87bc46908b635fc87b9123007241e404450af88ee0a1c2d1842b08221d8c22d849b1a9d34ae14384770b4e13ac217839106fe00b4786836500ae1c84695906f222a09f486782bd016a1e1c3c5887f10e21dd43fe912321fe42bc69c50ff80ae0f5a695c28708ee168c2d4842f06fe10ac218841100ae1d8c69487f90ffa21fc438880f0f16121c05a8d4f054e447484e495181822544695845f08ca3fae76b8d8a9a57254415d81cd018201ec1438057016a1e1c3c5887f10e2203c3fe87971a5641bc6a68d3f1a96401423d8cf30b4e03d427584ff028a059c6a84d3f870e34fc694c28700ae34a269fc38720de015c2388d4f1a6f3f7c1eb84eb0b3a16a433c848c9a57254415d81cd01823fac0428d2b0182073415d807b00ae02d43c588710f2e34dc14380571a72401423d8cf10b4e03d427584ff028a059c69f4d378576015c05a878b10e21e5c3c3887f0f920a1c3908d370192169c27590af200a13fc86e90ff04f609fc16b50ff8f1621c43d980572135437602b8d6119ea059c0a450af8f1621c43d9878710fe1f2415d80570e42356c813827f04f6426e102824aa04f0aec16b4d37850e1cb4390827904fa09fc0128217054a34dc23d91209a6f1e1c43f87c905760b5c6ad4d2b857601ec0e68057016a1e2c43887b307a6063c69d901f04a1063e03d8057016a1e2c43887fd050e0e1c0c78cc9019234a62d384eb07ad33263c3887f0eea015c390827d042e43ec690418f870e015c05a878b10e21ff414387210c1a0f7c27585a7019209f41028f78810b01ec02b80b501820a1c39082bd21020a4c13c827d04fe009410280850826063c6c0441388f6122a0c7c78911021d743c3887f0f0201ec02b8d29199200dc209408580f6015c05a878911021d743c3887f0f02063c01b8cbf1a7633041c38084997f015c69b418f8f1222043ae878710fe1e0403d80571a5632fc1c38033010b063c0424feb857601ec0e68057016a1e2c43887fd050e353469890271a96401423d8feb19e5409e1438057070e18341ef8fdf09d6353c23885a692a303042ca8d9312a2355c8378365219e073403d828700ae02d43c3878b10fe21c43ba87fd1a5e3624802847b1a0a3fae2d380f509d640aa697c387050e015c39083d700da13ac01980370b4e334469780c91fd5333e3c588710f66355c8378d4306ca))) (q (ReplayFast.packedGroup 6 0x1dd4038806d02ca05c40b58031006600e46798d5119b6330c6a481c109be3b82882c47908fe44f415f906f010a01ec02b87870f12030443f88810bfa1dd440787a10d121a4424691451ae644146a9514588f21e2c43887fd00ae45046b68387228716341eb51418b1a066289fcd730566354a060c78b10e21ff43c488810f423f7c3e780c11ad944f61ba84248947128c6a9500ba01602d289dc2b11ee944e62bb8eca9e530b0c7945137a00a0cc2864c457050e168c7d790c91b0544d63a28d971aa603b489451339b2e1d146cd512d8416423c5d3819d0342099c20d86410c8e1d0c2bb80f901ee42a26ccc6071b3144ae4408806a2530af4065475b80ae1d6a886c45d08b20cd2882c34321ff0684001806ca1f31634246506180ae02d43c3887f0eea01b40028f7885d71c8413c82eb01953b6e07482029b4b43b420d8d4708720a4c6634d7d8f1222043de87a1039a01ec7af8ccf211e35f26bfc7451a8535f63c48881100e1e840e68457017a021403d8f5f199e106c1a18431086610e40ce8d7f19a206c4660c04d013122ce02b8eda8f9734c41498cc08eb70f4c1eb83dd06fe0e1c217901f1b251d0666382931a8d155e0bd840c884b1b7436883288333015c3c4878b110221c43d087fd01820f5a0cac1950c0e350427b8cf0832b369427b8d0281830734042807b002a0e1c0d083430f9502160608199010a035406b8d7b06ea1fa2042c0c1010a41842ab82cb11660022042c195084a03042c380851afa418476b807b050e34f46af8d830e823c340e58d8b08ca1d6c8208d4ea0c3065406081991b4535f60428673084a06646b590f91e1a4182042c195018202140cc8d751b46155c76b90f68aaf03040cc8d7b032b10940608287010a168c2d38199032a155c6ba845f21fe00246ac82af1af943fe0ca82bf06ea066404280c1050e169c2d18425032a155c6ba845f21d235f22abc6d10db636546b5831f033f14f428a4195890610940608287010a168c2d485a709d60664395872d0e42155c6ba845f21f20dd435a853f176240140cf869921fe065453d50ff8d32117c03d8057210d067e03d81871f6a067c67a4bb189061cac39686b50db21b445d88d5aa1f3433c6be5047816a3ee40a2455789060214060872b0e5a155c87c82a7208d43e60608199010a155c241842521ee35ac6be8f0d08b235b287bc72b0e5a3e8e16790469afb10940608287010a169c0cc807b00ae35ac80284ff19ee35c40e581671f45155e14385a7082e0b0c1f5868e884b03040cc8557084a35f487b80091af543de06090f3859a22ca6bec4250aae02140cc80c100f6015c6be8d7508d22ed429f87fd10e21e2c05a81951dae1b441e986d90c5a1cac3968d3d0d6a18343c250c9893610aa82cc37f070e10bc6c54d7d884a0f4c0428d7ca02302d43c3878b10fe21c43ba87fd07ae3b6e003806c9afb06640608791059e35ee76b8d6e8f231b6436890c8884b155c0608287010a168c2d485a709d6066403d805708b610948378b8b1aea00246a38d59056a1a642468813102a21c43f787fd0f220f7405a81951af92e2e1668eda884b116c2ab80c1050e02142d185a90b4e13ac0cc807b00ae3fec6ba853f1716065405a8c8708492e2e36883d30db218b45c58d7a9ff7116c02b8edb054e0b3c1648d471a6a082c7f583d706fe0e1c2178d6c9fd71fe4400887f1066203c3db848d049a1a442fe86869fcb41bc2d185a70da21b6c6a78d470b6e0c7c28a4557810a0a1c2ab8fb781d234aa76dc45b0d161a3c3488d378bfa34da2abc1990182155c6d1ced720b12ed623483d3050e169c2758057176a0dfc1c3842f203e0f72694cf9701952ed62348d288aaf06641e98085082e35d42ab860d21f1155e02b808501820a1c2d384eb0b4616a40cc83d3082e35d42ab842508d21b4436c862d00f62ed46bdc4691ff634de1ee8edb0919109623483d30f0e1e2c43f8871101e1ff424383d707ba10c41bf8425203d155e0cc83d3010a105c6ba84690da21b6431680c1050e168c2d485a709d601ec02b838707ae1fe43fe887f10e2203c3c5848d0aae2ed60ca80b5057243e22abc6910cf21e12042c19901821b64368872b0e5a11c423d847f1aea02146b582830aae356c35a800917631a64316860b959e19ec56945578332030423d912d010b0664060847f1aea11ec23886d90da21cac39680851ade155c35a80091a7a18b43068acd0cee2b3a2abc199018211c482c80858332030423f8d7508ee11c422b858700f6015c395872d0e42021415a8bb10d6a34dc0048d6d191a35642ab86450d322ed40ca833f016a1e1c3c5887f10e2203c3fe84891fbe10dc30590189a6f030423f84710e561cb45d886b5033235d404282b508ee11ec22b807b030e015c36c86d10e4218b469b8645190e02d40ca8d778f0a19e45da4d37850e015c6ae901f1fc9321e3c588710ffa1e1c43f880f00ae0e1c7ef83d70c1a13ac699859d0d32409a5d8c199018211dc69b8c870332030423f8d75010a11ec238872b0e5a1c843228d77176219e43578bb49aef1b643688622990f030423b8199190e34de1ba8d6c990f115c03d8199018211fc6ba8085056a015c0ca80b50f1621c43fe878710fe203c1c38d3697671c845c6c64514f10216060847f033202145c6906f0012351a5c6c0c108fe) (q (ReplayFast.packedGroup 6 0x14fc056418f8e5a06240648721030e120c050849304f209f410b82a504fe00b41e9807b00ae02d43c3878b10fe21c43ba880f0ffa1d642228481031e34bc6c94445885a10c422284890d32448a249c3d30da21b64316872b0e5a1ad42498d568eb334cc4058d66814303240c4805708fe028405781cf1a82358c2c991251aa5164e064872104fa09e4131c20504fe3e12050c47f031201ec02b8263014235046b182ab016a3d4c4aa40a18312028412e859320a20ac46994593814203241318479031201ec02b80b50f1621c43d9876701e6062c69d40f380f6015c05a878b10e21ff43c48881100e1e1c43f880f010a0e1c7ef842107ae17f4275868920661a44130848d0b520e2a050c7210192098c23c818900f6015c2c9827d04f200a4102821704fe255405082ab1a76348401b806d0eea1de443f88710ff21f347ef82e10bfa4192050c0c90186062403d828700ae35740508387006e01b43ba887f0ff21d641eb801909d613dc27680f319ea358466e817702b5255606487210b2609e413f8057016a1e2c43887b31eda1d9e7ea8d328b27015c6a28d31055602d4830911f0f0d098e23f80c9010a01ec39085931ae6098c6a9867d868629c22c9c4790192062403d80570e42164c3b3827d042e066469a8d591a4e0aac33e4199831201ec02b904d016a1e1c060819910fe17f440786890d2243e22c9c479017a03240c4807b00ae429c05a8787018221fc2fe880f0d121a442468489228210c46b68d59087210cc16e8cc70b2635a23b3c0bd0192062403d80571a8a351c69882ad016a41843c385fd10fe1a243ba87c90d2201b416d8033006a09fc6618f6319b5062614382d3227a018c83782bf0312115c13587671b3a425c4aa8d7508ca34fc1414955a12e02141438b8b082643223b3c26b08ae0afc1e9846108ce0a0c6b28f291f5d0a0e6cb8d8b12aa168a135c45708b6117c22c910d1ebe168c6ca89551b0106260c4826b039a0dd46d187a484d70dd43b38189227a0afc837806305a6021403d828700ae0a0c6ce90e9016a1e2c43887971ae232441354d719ade34fe07680ca85070a0c4048ccf1a7e1d145c54d3f9ade11bc6b54ccf9012366c2378d88943f353c2378d4a901311cc23e8d828ecf0dd40c4913d057e41bc042807b050e015c4048767216e02d43c48881100e333c50f807b227a41bc15f818910121d9c031828719231d1406580ed1b351d9e16980570d161a3c79487670bfa35bc82c82b31fdd20260c4913d20de01ec02b8c911aa242dc05a88091ade11c46b948098f12220440381891aa244f4837808500f634fc404847108ee254439f8d8a9aa311fc2398d969923062489e82bf20de021403d828700ae324485b80b50f12220440390a9199f351c6b78d751aca1cfc6b64c9180f61c8423c84731b1635bc6488d4f070e0acc1a180b5174e1e2432086470e8622043d087bd100e06846b8819c9927169c0cf85a284d70afc8378063010a0a1c3908b8b0b4e168c135895517460d0c5d38645082636025d1c4eb00ae352c28684ff19e6354407a816702892e2e3908d851aa636a47868343218e363a50fc78b10e21ff43c48881100e1e8489e906f010a01ec14380571012169c2d184eb12aa0f5c667801522312026042807b1b52354c649873f1b1d1fae14380570b4e168c27585a91715062689e82bf0312018c143848a83130dd40c4473f870e43b21c6c3d7002a0e1c0a58cfa80e31dd4038438b8e422e8c2c68b9c832f0ba404d41898312065c0e687a508f635aa0cbc189227a41bc0cb90b7010a01ec02b8721016a1e2444088070fd632346a38d6b1aea3c3423d8d6d1ae619146d28ba7083e0e2c1c68345067e1cfc21a84371d951fae89e906f032e42dc03d8057016a062424180850e561cb43908d7d0e8a1fac1a18ba70cee1abc5d447eb9aa611ec6a54189832e44f4837808500f6015c39087eb039a1e946a38d7508ee35b41c386451b4a2e9c404818910e2084450f8779198e07047d08cde8fd744f48378197216e021403d8057016a43bc3c48881100e1fac6b98d7508ee35b41c38da48fd744f48378197216e01ec02b80b50f1a21743f590ef216a34fe8378d5308ee333e3c588710ffa1e1c43f880f20de333c69f8d4ca1df065c89e82bf00c601ec02b80b50f0e21fc3ba90a91fe217f412d821521f6349a854c07b00ae02d4854834321dd42a63a28cce832f44f4837808500f6015c390847f08f211f43d281971ad6323c6a58d851b020d0c1598ba7016a190432387430f1222043d087bd100e06740d0908f1ae3106c2bb801301f203dc85482668f4b07340e78d72832f11fc89e906f00f6015c88280b5227e01ec02b9105016a11e489e82bf00c602141438197056635b41c387a50d121a448a1887f0ff21e7c40283d7084213ac27b84ed04ca33dc6b881a102f603bc0ad514380ae1dd4407807100da12340ae816b006616a466f8cc703823bf23d2c387010a01ec02b85fd1fbe1fe43fd887f11021dd43d0880700da108400182650341065e89e906f00f6015c88280b5010a11e424182bf1a8e065c1c391450d121a443d285a9228e1dd443f87f92285451e02b807100da05740b580331dfa336c0e08cc28f4b01ec02b848d1026205443887ef0ef21e94036800306ce06828a2d06f00ae17f47ef87f910fe) (ReplayFast.packedGroup 6 0x21fc3ba818704cd06761c680f709060624395872d01821ad40508085050e099420f81cd039606743d2441f8182433c03d8057016a1e1c43f87c901ee107c321c69905bd107e06090cf00f6015c05a878710fe1dd405080f71ebe01b403d8057016a1e2444088070f4202140188007000600cc20d819b0c86334421881b104fe027a1c6c0f709060624395872d01821ad40508085083e41bc85b8389039a0e321c4cd751ad6351c34c8f0d07110e3603d8057016a1e2444087a10f0e21fc3ba906f09060624395872d01821ad40508085030e191c23d838c8c8f1c846c48d4b0d320d0c5d4441f81ee120c0c4872b0e5a030435a80a1010a099423d87a5010a0284060848303121cac39686b501ee099478690cf019201ec02b8721083e35d46b6869918be0b74322827f04f2351a20fc0850142030424181890e561cb435a826508f60324390841f04f209fc321c07b086b015c7b6441f80f6015c05a878911021e843c3887f0eea03040508085030e0e365c5874504cf42441c642658db21b446c4862d0ef103de0c480c1014201ec02b8d591ab6359c0e682bb016a1e2c438879701ee063e7b080f9850e169c28684eb09fe437207bc18908f63d82060c0a10906062403d8187018203dc07c906f03320c7c23f847d1f5a33e485d8d4a81f3062407b90f700f6015c23f847d1a72361415581cf208202d47a98d4a81ef356c23e90f6818302842418189010a01ec02b87210182063c837819921b211fc23c847d0f4a323c6c08d851ad6352c05a83430f122e9c44086410c8e1d0c3d087bd100e423c0d0841b002603e407b84351f26099a0c7c483014203041438265031e07340e587a51ad606767e88cf6831f028424180c104ca0624042807b050e015c0c78d6b1a6a3c347ec82ab1ada351c05a820b0f12156c440868f0d0e1e8440380bb0d220b7413f82850502331c693804b0136025c21881b1083e09840ce418f89060284060807b00ae0ab405a87870f1221fc44087750f421f3c0c48483014203041568265031e0a1c7ec426580f6015c064847f08fa1e9469c8d6b056e02d43c3878b10fe21c43e487b304ca17f469642659a72015c7f08f4e8183062403d82870e561cb46ac8d5b039a11f47ec8d951a8a34cc826820b0ab61ae434340a18906062404286d90da21cac39683d301821ad40508009015a18b43bc87591a66183433b8c588143120c0c4872b0e5a030435a80a1010a0a1c02b864320de099439f81cd0f4a35d42d385a30d321de427585a91a6d1cfe060864320de42dc042818909061cac39686b504ca028403d8057016a1e1c3c4887f1102203c403875b1aea351c34c873f0912440c6b6475b8182190c83790b700f6015c05a878911021e843c3887f101e1dd4042818909061cac39686b504ca0284143875b0f9f0d0c1c6475b9aae1a6424687450b52168c6a9464389060624395872d01821ad405083d3010a01ec02b86d90da2433c3168643016a07346ba87791ab1190e1e986d10db218b486784830e561cb435a82870f0e1e2c43f88710eea1ff43d9875b09d6169c2ca86430ef31a643ac464380ae350c31fc06d000a092a2cacd59070b3d846b340c18142120c0c4872b0e5a3e8c0c484830142066414380c1039a1e942d385a309d616a47fd41998e561cb41c240c1831201ec02b80c1214e02d43c387890f1621fc44088710eea1e843d9838d06863dd469a40f380f6015c0c490a7016a1e2c43887fd0f1222043d0878710fe1dd412e8085050e1c8484188e1034203bc00a800301ea0f5c035905b19e903060c480f3018241341558d34818303cc050807b00ae02d40c79115059242c4060418f80f6015c05a878710fe1f24698906920c103ce0c48d591a8a445416485950332358a050c48303120214395872d014241bc07980090d6a09940c781cd0f4a35d46a384770d320e266b6864518bd063e0428189014241bc079800909061cac39686b504ca42dc03d8057016a1e1c3c4878b10fe22044388775101e1e843fe818f071a0d0c1a2833f1aea323434c8c5f091a1224321863f0cf615bc3e783dd0e020e24765438d810a01ec02b90fe84cb1c848418d67174e19dc5d4418f89061cac39686b51a8e35146ab869918be1d1433d8d531fbe11dc6a640f3814211fc07987a5063e3eaa079c47908fe028483780c907a6062404280570da21c8436d818f063e146424980f305521d9c6138265173903ce0c4807b00ae02d43c588710ffa1e5c1c6876701e63ef468040f381e643d23b3cd6309ee33d2249c3d31aa6353467983871f8e13dc3ce880307ad063e23c80c90906062403d80570e561cb424990a7031d124e23c80a120de0324241818900f6015c395872d1a8e3514156818f816a03042fe86b90d1102861e984830312021436c86d10e561cb405086b50c5a11140c781cd1aea1d6434c84931ab11d6662f867b18b5124e02b8d330ece18343b4418f8312028422284830e561cb435a808500f6015c05a818f0f1621c43d98493015a40fc699853f8d322ada249c189014211140c7825d00f6015c05a83d30da21b6431684830e561cb435a853f0926350469a8d4308ee0d0c643901f0f0914fe12e8189088a124c6bf8d34892701ec02b80b50f1222043d0878710fe1dd4042818720c201b430680031aea42440d04445a19e))))) (q (q (q (ReplayFast.packedGroup 6 0x105c3f580c1016a03cc3c3878b10fe21c440787fd21a212248818d8e888b01c414380cf01ae33347d28d16871301c423f80c108fa11e422b818f056601f414182c3050e015c39080b50f1621c43cb84450712345c6a88f6f035e33f407780fd092713dc87e8ce4888b01c414380570e42344c7b781af19f203bc07e903519c10e26038828700ae1c840798d151b1e3dbc0d78cfb01de03f427b90fd19c509ae7b781af19f603bc872418f85060b0c1438389031e41bc6a7826b1f6e110e0388d0b1ede33cc3908287035e03f466d815f006a14e402b847908fe11f40c48d5304ce106620c806b89ee01ac1c6c3d705d71d943ba428388e63ca207bc071050e1c8468780f71a8d063e1c482c300e20a1c0c784170d1e1a2c03283d30bfa0bac3b18d4f1a6201fc22c82b708260304830418f87120b0c038847908fe11f40c782670312030415b82828713033c06b84a4850701fc22b82c300e2015c05a878b10e21ff40798d171aa236647b78fdb19f9099e03882870e42344c07b8d4a831f01c414387211a1203dc698418980e20a1c3908d151a9a03de7eb81ae81e701c429c8415014103060e881d51a023dbc68d40a180fe015c04280b50bfa1e1c344887f0d224262042c05700fe1dac7ef4071850e021403880cd01aa035c05080f321ae357c7c387bf0312002c06080f71ab5062616784731a5103ce1ba80a183120a1c042807101aa033c06b80a101e6063c6638d751f0e33bc6b6418f8e42021433e818980e2035406b80a103121fa42ca418980e2033c06b80a10f761d048608071019e1f2c06b87bb0142110c14380850312063c88480652269063e36c86d107a6183431688f122690626143808500e2035406780d7014203cc36c86d108de18b4884860d18b219dc24b875881e71b6436887211abe35bc6cd84a506861d145d38d970c8a19ec6c58ba51e1a11dc141862c814302842398f2920ad02b676e87fa814301c406b80cf01aa02143908d5f1ade19f42524071810a0a1c0c4807108ae02cc05680a100160024222849308d203cc1c690e2814302b403884570142062414382cf0d161a440c78267223a14fc0598ed70712128c8168d408947015c78043899aba118c6b142678312028403880ad031e115c058808500f61c846af81991a7a19fc53882611569063e1678457050e063c1c48267223a35342318fc8892701c484b80a11b36365c234846521923c346c544459f9e359a1c4c4571fb1063e6af8d4505921d82038c189010a01c4056838900160024222818f071b015c03386d90da21c845388ab50cf6098432286771566400c786862c831f062405683890012111400580710142021403d8187050e015c36c86d104ce063c0798d31156a19ec559862d07a61d8c8068fb32015063e0508071015a099c0c4838900121114005807b00ae11c40c780b5039e128a0c7c0ad014201c4133846f03120e24004844500161e2c438838d031e107e02b8592871b40f469842679a9e0b1c1334389815a01c40508189050e0b3c1c482a9071a107c23984930a7f018c7914493815a0b3c0c480a100e20e24154838d083e11cc345869100f6015c76b8d41039e3da220fc07b1a7a0c7c0cc8cfd1012354407a81cb21c90e360388389055202b416780a100f6015c7ba87b70f5e20cc43f878f0f9202d416f81cf0d2235443454389850e02b4167836500e202840c4805704ce11cc88e80f30712428c18f8fe50926352a1c4c071050e062405080ad059e099c23980f30d1e17f488e8d4d00f6061c02b86d90da234c476b862920a2402c8068fac84cf1c8402b8d4f20de12e413e8d3d04fe08141558f8484cb40bc6a1419d84f609fc16e418f8192332207cc057016a1e1c43f87c90ab6419a056c18920ad01c60508189010a0a1c6af80ad00e2359c0608d5b1f9603de23780f319de3512079c2c70ec103060048d331ace1b6436883d30c1a18b45594071815a02840c48d5f00f60a1c02b8473059e1d843478d450bfa01c46ce8d331dae0ac46b181cf201501c614382cf223a3574239868f0bfa015c1e9838722620f6467a87f910fe059403840ad814206246af807b00ae35640e680c11ace0aec05a878b10e21e5c0568d5b08de35646b381cd031d02b60c48d59039a01ec02b80c11ace0aec05a878b10e21ff405080f320de02b2079cd671abe16542388bb4818306246ac81cd0142357c23980c120de0b340568d9c818302840c48d5f08e635640e68c8b010a01ec14380570e42413469980b50f121e2c44088710f421ef440387970182356c7e58fd901f23514841912d1ac503060c48d59039a02846af83d3219a02b60798d448143062414386dd0da2120c050845708b6117c22c910d1ebe0eb487b913708be116c22c8f5f221a02143908d6b1b02445433e90ae8143120c0c480850e561cb406086b501ee0024056853f0142062406080f7001202b45d8844500f6061c14380571a66067405a81cf1f6a40146b1419d80ae1c843c588710f6606746a282c7213609f20cecf0d1aba021467740f789060624395872d01821ad4050808500f60a1c02b872101ee0e340ce906f216e0e240e680b50f1621c43cb82650d321d145d48b8b06862e8c2d342658182067483790b700f6015c04280a109060624395872d0d6a03dc1c481cd016a1e2444087a10f0e) (q (ReplayFast.packedGroup 6 0x10bc22b846d08ee11146b981d31f4d063e04480f7057a351a044c06b050e1cbc3968089032a41bc15f818f04ce03cc241842b085e3fd46954195811201c41438721033e0654786842f1a2600ac0d74195833e01ac867808900e214e414380570e4206547b781af031e03bc07e82bd0a7e169c275838b0b26191469d8cfb19c6082c0af81470f3221743da82530c0636422c9cf6f1a9a33cc0e884128717015c6828d571a8607447c0838a8a7f0af403880c104d6104c19ac7450669104e3908287035e03f40778f6f00e214e402b807f08ca191466d8cf302be050c3cc885d0f1a02d406783679f4a330a135c07101821c8414381af01fa03bc7b780571aae36a41c5807d212e1e6442e878d0a7e02d20cac071050e344c68f80f300ca0af42098194833f01ac867808900e20a1c02b872104d6169c275819f082210bc016802b06fe3d2c68f8d09203611a41ef880110661edc838807100ae3f84685419f81120a1c13585a709d6168c1e9806b219e1b4436d83671ede067a1b3c3d31f5e01c402b8d1f1a123454079860d070e42041ef8d071002081c861426b80d60224038828706ce10bc0158f4b04d50d9e03583d3219e02240388539050e3ebc1b3818f057a439c03e90a10e420a1c0d780ef1ede01c40608d05223640ac29fc0cf0b29063e390818e81e701c48784089811203cc064806b20de4174133429380fa40aa133c0710a720a1c68b8d1f1aca3e7a079c0710112084c06080c900d614e41438721219e03cc66782671ede06bc01480ef01fa09f450f864505263c346b28d8285271294222846f1b01099e68b846f1a25084e06480710a720a1c390847112a211dc68b8d8b035e1914014827d1a9d03ce035808901920a1c0798d65226503ce03880c100d6433c0648539050e1c840798f6f035e00a407780fd04fa129406790e70b2a19147d28cca81e7115c06480710a721c8468f8d091a2a3e7c03f829304fa32f410280cf197d0226035807101e6084c060826720de427482e808889030fa4240426780e203cc10980c100d6433c29f42138192030c0388539050e084c209847704ce19146c0453f81ae115c064828700ae1c840448f6f035e00a407780fd04fa12942088f0d0ec633e4670807d02be3f02252c45700e214e402b84a500fa02d43c588710f2e0e2c3228cfb206a338a1c5c0570715129622b80c900ae019c0c4807f016a3ee481b408981ae115c06480710a72015c3908d131a3e3c347cf8d1521020a4c13c807f1a0e32f413f80b5006e10e48008088890f33ec671841780fa00d40af8fa681e71b74368806b082e3dbc195408b8e42032414381af005209f407e80ef1ede01c429c808b08ee03cc223c1d11a0a33ec132c64519e503ce84e80d708ae01c429c805701e6129403e80b50f1621c43cb826500ae18341c5cd05206a33aa079c0d708ae032402b80851b2634ec0c48cfb088e338a045cf6f0da20f4c36c862d0e42032414381af005209f484e80fd01de00ac7cc81b101ae120c22b80710a72015c36d80c10902146421684310a7e03cc889807d016a1e1c43f8781101e122424385a90716098404585930cea16567d28cd08b271634612453f80e2030484e80571b52354c6a08d0119ce111e03e820b02be111a079d09d01ae01c429c805701e6129403e80b50f0e1e2c43f8871101e1ff42438d790b1240ac68244a59aae183469840f3a13a035c02b911100fa03ca20bc0710a72347c20b906f0949105e0388d1f0576035c22b85391a12183420b84a59f3e106623b8194882f01c402b82931fee32f21b3c07104d7347c0cac7451a3503ce05a87870f1621fc438880f0ffa4152035c071050e1c841618283088a03cc68781af0046122c03885491a1e1c8414381af01fa337c0af8fe700ae115c23c847f08fa35b46b98d6b070e01aa079c0f304d60b0c0ca868a84d70b0c079868b050e105c0328f18832b018c1438f1881e703cc141844500e20a1c36887210db6115c23c847f08fa030413581951a2e35446c58f6f035e01fc67e851901de13dc5ce8367205509ae038847f018211f422b8283088a0b0c14380570e42099c689807d05663dbc0d780b519f203bc07e878b19c221c40af8fcc832b01c423f80c108f2115c141844505860a1c3908195031234546c7807d056609aa0cad05d0329065e27b90fc832b0654837807108fe030422b80bd050611141618d0b056602840428431086610e42fe8d11197a1a240268196832b01c423f80c108f2115c141844505860a1c39081951a76062468a8d8f056e01f4135419580e211fc060845705860a1c39084191ede06bc014827d032a0acc15b8d30832b0e1c03f8283088a015c04280b50f1621c43fe819507ad1066038847f0182115c14184451a120adc04283898c0e3472079c283088a0b0c03882870e4203cc68781af0046122c03885491a1e1c8414381af01fa337c0af8fe70a72015c22b847908fe11f46b68d73083235aa079c283088a0b0c03882870e420e240798d17031f06bc011848a81e70a0c2228389050e3edc14184450712105c786806501e60b0c345868f0bfa063c159807d00e20a1c02b8c890182443405a878710fe203c25290611a7512963488283088a01c429c8415091103ce1618283088a0e2434586910d1e17f40c782b300fa01c402b83d308b6) (ReplayFast.packedGroup 6 0x3f4217842d08ae11b423b8431070a063c0ce80b500fa01e41b3419d80ae1e1c3c5887f10e2203c3cb819719fa124c6cb41978d3212220c7c0571aae341420b8cea81a701c414380571a1a33b44a38d1f01aa11a405a878b10e21ff4069842f06fe0f5c27584f70b4e346a0b6c071050e015c7b78d0d128e347c06a8469016a1e1c3c5887f10e21dd43fe80d3085e00ac1bf83911a2200e484640d380e2106468f40a180c611e416691170331022e0428f0d00e20a1c02b808b014602c406084770b4e10bc29f84eb06fe0e447b78d111a2600e41c6806c811701ac82680851e1a104403882870e42022c7e58d131a7203547b781af01fa094a045c06b010a413404482870e4202840d7802b085e022c2368477226502868268089082201c402b8d1f1a1a342480d846901aa41843b4800f049902267868071050e015c23c9115085e00ac1c88f4b1a2234346898d091a1600e406a806d0eea21fc3d783891fc102160388539010a05b483780f31ede111c042816d20de03cc3908287035e03f4035818b1ede42740448057014233ec6718d4d006a057c03e80d3016a115c1d690971b163b5c6c740d380ae3d9a050c08502da41bc0798721050e06bc07e806b03163dbc84e805700fe02840cf80b4814301c429c906f01a6015c3c3887f0eea063c32280a119b5063e3c3887f0eea015c0508cea82db0224042806b00e20a1c397872b0e5a1c84867818f1ede3e640d780fd032e07440608cf51a0a33e467d847b0b4e168c76b8fa509fe07cc35a8cfd08a232ec67f8699087205b44b1419780d6021404490cf031e1c8414381af01fa062c7b7867d010a433c0358089031e065c0ce819f88c611944be419da0be01fc3908287035e03f4077818b1ede015c05a878b10e21e5c0ce807f037d067602b8cf5206a33720cbc721050e06bc07e80ef1ede104c1c5418f80e20a1c68f80f31a1a34546898d0900fe11940c781d101824014676418f81aa01c429c80570e4202d43c588710f66402c1258675040a067207cc0d50153015c31f4089810a01ac0388539011241bc0798f6f0316111c0798721050e06bc07e8f6f213a0f4c7d78057015203e42438d4c81f30a1c7b783d30da21b6c649909d00ae01fc05a878710fe1dd403885391ede1c8414381af01fa3e640d884710426063c10886450b2902a60798721050e06bc07e80ef1ede0f4c7d780710a72015c054807f016a1e2c438879701a603e4322911b21fa33aa07cc05719b6065c6a940d384ca3412054c0571a9a33ec6718d8f00fa057c27b904681130f4c042806b00e2433c0548f6f0112030429f808b042502260358085219e02a43908287035e03f407780290da23dbc0c583d30db6034c6498085219e01ac0548f6f03161c8414381af005203bc07e80d307a63ebc02b819f016a1e2c4388797088a021403590cf01523dbc0cf8721050e06bc077818b07a63ebc04480f920be06fe13f8434833f1b6c36883d30a321b64316807f1b2633ec6c7901f09ee23b207ccd5d19ea1d9c03f902a811302a47b7818b0e420a1c0d7802901de03f406983d31f5e015c04490e704d601f485940d38e42032413e84a481530f4c36886d90c5a3ebc038872b0e5a347c68a8d090c1a02a40608ed70d6a0da43c240a98c1a01fc0388d0d01aa4182042c06b050e021405480630cfd02a60cf808500d601c4143872101a63dbc7cc81af0362008c07e873f059203e405481d1018214fc67a8cd319e6169c27f80351f4a33fc65d816d050a41ea07cc085050e03e42d1806b033e3dcc06940f980d602140cf80d31ede0a1c0c58721035e008c07e873f0592413402b80f91a6206fc6788cd91a8201f40af902d1f4d03e60358085033e034c7b7828703161c840d7802301fa1cfc164802b209a03e412987410ab6191a3a0c6870da21cac39686db07de144c1fb86b88ab7082c03e80570bfa156c7f084630f6e3404673883302be24e239fc2870e561cb434580cb0b2703ac35c425399f2164c67040f999b6164c67940d3a09a01c41438d0d1a2a344c68480d501a6169c28684ff19da34640e890c481a701c41438fd91a16082c03f8d0d01aa030468d80d301f1067e042806b050e1c8412981af0046067c33fc199059a3c8a0cfc08507a6094c7b7853f00d6062c3908287035e03f4826819f0592022433ecd3b0c8f33ec671859382be3e3229fc071050e1b4436d8c930181062e1438fa521ad0226230807f209a1c8414381af01fa03bc7b78057016a1e1c3c5887f10e21dd43cb87b30112062c222ccf119b240a487e40898e420a1c0d780fd1ede336c67980891a61094e042806b00e2343468a82ad00fe094c0cc82cd0d1e17f481d8ed70181094e1c3846100d601c468682ad01aa34240cf82c91a16082c12982870b4616a42d384eb00e2015c1eb8feb04cf3b5c68b425380e234240cf82c91a16082c230807f055a035402b80c1016a3de43c385fd10fe1a1c3e490ac833f0f4c3c8408580d641740424195a14e43646a2418f888a015c66d8cf3014300d4880408982be408a042c07108fe0304239844508fa115c05e80c900ae343468a8d171a260ab403f80a1010a10c421984390bfa344465e804d013609fc819406b80e214e414380570e4201ac0448d0f0a9235d40d78fe7005603f466f815f031e01f415a86451ada))) (q (ReplayFast.packedGroup 6 0x1fd231fc88f0e5117ee44687288bf3221439445f791061ca22fac88b0e5117ce44487288b2b21bc362455b90d61b121b1c7e706c500663ae80188a930d0c0e682b306d514fe02d913a8a7303d402c8f9c89d3017c76944e78e0a3d02188c04f0621139637885f4862f1bd418b425b80c6096a1a7c721069d138e37984e282b701840ad44e18de217ca252c6f10bf5124e37885f6890f1bc42fc44478de613a2222c6f309c9110e37984e0886b1bcc27343158dea0c5218cc6f506311096377871a86ab1c841aa43518e420d421a6c7210699107e208819e883300246574417801232b2209c00919510fbe0048ca6875b0024651438d801232821c5c009193d0e260048c9c870b002464c43698012325a1b3c00919290cd60048c9a862700246524287801232c2141c8690f89099e06e8099012e099c101426b8eae0df2133c7571d7901de02f807684cb073402d907684c7010402f904484bf07742dc820284a701941f7421383ba169a108c8330fd907ce06a90be837f1cd41be419f86ea03020cac1950a7106762c68b18832b06540ce81911f3628e20cec7211aed06563ac867918b1064e3f7880c83170114787406b808601aa03bc15d00ed062624e844a82db21fc3cf40c1a0ba03020afc02b07a1030682b80c1084a002464d80630d921b74368872b01ca34740c581951a0e010403b818302fe346438e831319aa1c541868a6a8183030421290570012067465240c1a0ae109483780c102da06240c980630dba1b440c5872d02be0a8a0c9c0e9057e018c36e86d1032506261a18009195200245d98cb282db1094837806300121b743688ca102be10948378cc3001232846a6872f0d921b74396818b1a460c4c0b680431ff2011c66d8d4908a606cc186843b13a90306212806300121b7436880c1195206540afc04102bd03062128189018206760ca804102d9065607482bf20de018c36e86d10e5a062c151819385de05b400f825b065641cc0c7c1d90195062e03186dd0da201140af40c18686062c1a1800901d21c840608d2b08fe22c4538418b80120a0c65580e90e5e1cb43908c9508a210e45c488b103ba11fc69541898506109483780090e5e1cb46508d4f0312010c02280411ff23d6c0238cdb1a4611446618d49087206cc6aa85e113f90626004906f194205b603186dd0da2057e769832a81ef053408640f3842a0902069c3eb0a2902d63c680b48183031c062868b050607ac1749106815703b4050c46f0195022e076808988e2032a042c0e5019501c623e80ca80d705d403b400980d60dd4004807100d60a1c050400980d601c4143906f011602147d2898700121e544659024801301c4035808500120a1c04582cb00c63e640fa80cb08fe0c7c0448cf503a6358a045c06b00e20c7c83780891f5a03cc1ba90f280e3030404580850112028c057806b00e21c846848d0d0156342c163827d005a107c21740ab810a01c46868d0901163c346898411011202c405180af00d6015c055800b20361da47f040ab8112028c057806b059e11e434586910945022e06080850112028c057806b00e2015c3908d091a1a022c25c82c704c609f2045c0711a2a022405180af00d603cc68582cf09463ddc34887b70d161a24419847308fa17f44008d171fbe344a044c06b050e022c0558089010a02860508008815702ac03540898182022c0428f0d00d601c402b86d90da234246898d0d05560224005862d08d2183486a88c52081022e035808b0157034c1ba818a811701ac045828705960c7c837806301ee02cc0b68f99209606c404280091f4a07d40f880cb031202ac1548cdb0886057c48c40ab815601c429c8cdd1a8a331401a815f04be41ea0c4ccf5055233ca0b6c06b00e2342c1548fe281ef01ac04582870e420b2c031805701ee3e640d780ef03ea032c22b816d016a01f403f818882db015c3c3878b10fe21c43ba87971fba01ac18f807100ae3e8483640f780d6022c18f906f00e23454079894719da02146868fbd08ae11846ca8d1281171b74368808b01ee034e06a806b00e23f8a045c6dd0da2022c06980f79ede0cb2069c06b00e234241558fe28117022c060cf6f2041022e04280711a1a3454684808b08c611641338d1a811701c468a807f00d6015c05a90410f16064c685408586ea01ae038828700ae1c8403580851a1e35642a48f6f035e062c014802b01de03f40458d6d1e1a10bc2168d6b0192115c23c846d08ee10c407b827d216e35d46b9807d03a6067405a408b80e202142a48d0f0e420a1c0d780fd19be057c077806b031614e403f808b1a6a41bc6a381950c8a35d406980c103a643cc6b940c180ae030405a40d388ae11846ca8d6a8183015c7a8408b80fe01c404285491a1e1c8414381af01fa337c0af8f99036201ac0c58fe720461ddc44087830116074c6b98d7b1f4a331c21c8086811701ac0428d5900e215246878721050e06bc07e8cdf02be062c811877510fe1e4c3c382ab00fe03bc02b80b5028a115c23184eb0b4e35ca042c06b00e20a1c02b80851e1a022c031906f032a028406980a30162030423b85a70b4610bc215853f09d60dfc2188f6f1a1a344c68f85bb07ae345c3fc8ed9032d034e786841100e20a1c39080d31ebe344c0d7802b085e11dc19a40d3850e015c390816d01a606bc0c5802b01de) (q (ReplayFast.packedGroup 6 0x1d222cac5951a471d8c2654d218b06114268fc6730e91347637c87169a2f1b847854d158e12034a689c5790a6a287a688c5c70bc9343e2958d0d896a1332685c4b30a421332327c5c704c210543274d098906341e2fa876f0d3d219e43385f49a0b17d43ac85e290bb118442e488b9116192a680d0150e910d1e1ac834699ff19742fd4cfd8b16157a3ccc033215641e43cc47718ee21332465c8cb0be5220e5da84ca8e0b1b9c44145458e0a15147934cfb858a087412d4cf9857e33ca67bc6bb0d7e13e23f1c6590cf617e444a8ce4868f196413085f70fc60d1a111c223044a1b9267aceaf0a46162443c4cf3842a096a678c5b90b4933be07684ae99db11941c3860d07bd33ae30683dc99cf0adc0ea8ff2834f07841a581a699cb1bfc3a44ce383b6032a670c0e919bf07740654cdd857a0a4410b827499b700ac65f8eb3026d1eee07187ba99b3196c64c4891912221ca66ac3e3005d333e0308cce99a71a84668c76f10f5059e6f781671bb1231e463855e999f01942884ccd81d603746f6459f88b6167c1ee42098c8a0822043c439010d332e027813a99931ddc2fd4cc7858e032a662c0f101ea376a661c053005d32fe2e98cbd8e161b9265dc0bd01761a2a047c2e70ce2023c1504cb388d218041ec4cb1857e0bba657c76b113620b43ae86770c921aec3a34cad83861cf2655c36d05fa0d32654ceb90e95329e5348a6b0c6a298a652c0990541328e3938c970b1a205c650ceb70e8d327e2a98f32993b163464dc7270a3a3cb264cc5c50bc9325e259851d09991d063098741108132362598c8c992b3cc42664c93a0c632462d88c8f8eee226a646c51d20c6133440d8896991704ac18a413f8af2110a09cc13f003a04e2644c6770e91321e3c7883898bf110c62dc6df09c1316633386b8984f038404d4bb58ec617ea5d9c58b176315942d84ba99032210c2f186bf09952e9e17b8314974b0f2c21a4ba38e1a14625cec70d06552e2e1e28b898976111258cc3c5088d2ad63ab85c094e303a42e081dd1dd1287e25d84e292fb151c22149558796121a4a8c70d02a60caa4a3c75712731bd439e48f18ec217ea476c70d02a614ec28948e1878a3c52465c81b099922c6323881091271d5439e488f825e10d2446c5d10b9e00ba445c7430bed2226363873c910f049427148858a8e1702441cfc50e2d220610b827690ff04c418c4879905620e42d848718b8e193a437c7570e7921ae02d88011fda3d947f9800f049921a603f84650f11217e00e823c90bb0e1c42dc3d90b3f0bac03641f788f6075c2838eb503ee167a42ac1dd1e49214e02c84f70f4a3bec0a548518dea1bc4121484f8072213606a806c9097010404c48478ce2114a422c053048208fc016813107a120fe0e88142907b08fc12082f90629108e38a863a84130a041048422906b01ec02d82b7039a3dfa30dc4ef0295185630a861b0dc920ce2c0873c905f094c204482787360e64372482590060f5a411cf89049909961328f910495112622481c50131208617a8f0a8fab1f54187481d80c2079406548158efe1b2424646ad86f61cf20c7c061031d1aae35686ab0e7920362bf873c8ffb07a43fe437786ee1cf2405c53709763d0a404c38107ad201e7c4806e900b005c1ec46818556180c34b86808ffb0b3c77347f98a723e4412847f581c63dc214dc29b0e791fc677682408fdf0aac30186971e0609321d8c24d0f621ee432388030e520ec41ed851f0c711fb627b814a8fd70e3c12947e989d617f412947e79eca1df486d47e58c0e1edc80347e187020f623efc46f04a51f6625386b88f9f0b3c03847cb893a1ae2211c2a9084609a23e3c65b0bf11f1677885e68edb0f04336876d09c11f0e0b590aa85af0b5c3af87cc8f7f0e541c986e48f7b42ac7c5853882ff0de439e40d181c605fc0218f7080f317ec3bb85ae807b0aac068803d051601e23ddc0451ee1099e02481c104cd0cbe0ad870d06510c9e19386d7065d1ede7f483d88f671c5419c475fa06201b203cc0790ebd1ebe02d8f788f5b016c80544a38556128a3b4c05d0ed1145e09385168f570ab416f47a780ba40fa3d2c4631fb51e8603c907a8f3f013c78240ab80ca02aa3ccc07921d5002600488b08a9f1bbc2a7406d80ae01b2037c05700dd179e37485e68497016c125426980fa09a20cdc07b0335068603d81a087b701741ed43d980ba0f6220ec07f08390f5e02e83d687bf01741ef43dd80ba0f72127c05b049d093602d824c84a3016c128414b80b2052a0a2c0590289051e02c8146829301640a4414380b2050a20dc07f0835021e03c8086861f1bb418744d18dd61342267c6eb099d133637584cc84db01f4136442180fe1082265c6eb099517a637485e88bc71ba42f145e58dd21792035c06100d51e5e43c88208f2721e442245f9910e17e23c8c8870f851e3e44387a68f1b21c4427478b90e21f7a3c4c87f21c11e1e43f88048f0b1fc43f247838fe21f623c0c7f10f8d1de63f887ac8eef20fc41e476b907e20ba3b3c83f10451d8e41f881c8ec320fc3d5475d90d2216a3adc86910991d6643488468ab7224c2ad4743912621523a0c89310951cfe3f7885e8e531fbc429471d8fde20d238dc7ef104d1b263f7881486c720cc1b146c59066214233fc85d104919f642e87e08033220400c46479102) (ReplayFast.packedGroup 6 0x15dc5de49fb8ae615b42ba89faa08b012c04c5041861e1b0c267503f8cae19545f0503d81c202622ebc39f0bad368e6d184d0a07734d4270503786da0df25dacbb509a140d63848622a0671c8417e8cbea05f1634694502d880a011c206502988f21a3a812c4b50966308a811c51f142930c628f8c30a043171c32a901f9de2179280dc57f088211b422184bd085d405608f802ea01b323c2d74f178b623c5c38b500b8b1a308a447c57f079a223a803c6e70dda2372628c67b18a140160108242a0070f046a85001898200ba438c65510e13fee0a98f569f0f1d0c43049e39f0e278a112c225042e13927fcc70b06513fde261802e9feb18cc6a44fef8dbe1b4c2874feb878234fa7f3c6790c663d627f2c32b1fc7077c08181a89fc318d43504fdd88f21a2a7edc36d069d3f6606c82ad1ed93f5e1b28187069d34162e2862f0cb634127eac8630d3d3f4637f86790e8d3f3e7e78c1c86e70dcc1954fcf8cf2305a7e6c58d09f53f2e1af89ae9f93038c2044c6d8cee19ec6364c198cee19ec60c4bef8b1616345f74d3b896a34ea7e3c4c30dc930be2c88c2e9f7303ec1964fb58986055c5d14fb398e6162c6304f798eaa3de27d7c52909a13eb619989209f571d541be4fa78b1a16c27d2c76310fa34727d1c6771eb122663ae88990e913e8611c84869f3f12741e084089f3b1b9c3758b669f3719e46724f9985d21ad24f6c35706be27b27c9c6071c693e1e1ab835f13e13e164f2835b16993e063298c7c9eff21d438b4f7985d20df27bbc3f70c4d259e29189669eeb321432d8c7a9ee7075c0654b4b8a5214745b949e396960d6c4f14ebd8a5214ac4a547418c5e1d02321c0d90c85339e02d8ce699471c04651459f81ae167a429c1d310a5099615b826483e70aac0f944a381aa128a6fbc35b1d7935962b68d649a1f159c6874caf8cee32ba0d0c1cf0341351e3798d468c37074c30d4ceb88d233aa678c1dd19e11f663a987d88f9719a43e547a7856a1e9a3d2c05d0f4925f62bc897c9b07078c6fb4d518b06360a69cc1d91aa133663298d38996303946584c978c5e33623a7c56d192d112606e84488a9f1d3c2a741e18e4206b401581ab018e10bc0f080c09d8f0b147634f6f88ee10aa7b4c0c908513d9e30687689ec712142d7428f845a0a3a760cec1051d3d8617e83289ebf04546854f5b8a6e110a7abc5430a213d4e014801d04853d463c4801107ad3d3e32d85e29e931c2c1968f418dc218a279cc0d50ed11f0e0b280f1006a1f0c0a180af014609447c490aa8f8700d43cd8ef91eca1dec12880a50f853cc6371832c9e5b011483e4f2987020f6a42dc0e101391da642d876898f311fc0f485a293f3159c4fc4bdf97be31e432e865b17b931e65ef8c790cc22fa25efc6530cae19545ef4f259626197c60e49f98aea15cc4fc4f2386be0d845764f058af2138a781c9690ad623fa6dbc16f1b6d3c0638585cd0c452f9e60d83a717cd1e8601987a09dcf141c7a44edd816602c41258f9102913b6610382b70495212e06d884a9da7085c1204ebd8ad63ce275cc6e50f7e3abe2ea802e9c6b1be47ab87469c2715b429487048d6b1d5435a47f3843a1fca6fdc2b70f590ebe01f85e1075d37de23b85a28d1326844d8822d13451a1e34380c90d111d062e28cd90cf21d026e8c2bf04b5373e15680d90d3a421a6e2c04d012d36f66de81651c2536ce29085250a4e3032475c86f0405239633085e291c723ac472852311c523ae294851f11d5356e3068d5a9b5315fc21a41bd837a02626d2c567096a132a6d1c819107216d2664ccc90b6936760e984f70289366e38683309b33138438ec6df0869165e2cb871d0f39365e103824a9b2b082c3d74d938562401a686d1270719104e20f84128ab7374421d8db2841f159c686420d841e08342ad4d918b8e19542f24d8f8b9a13926c5c6df0da614526c4c5c50bc518ae3aa8d4a8c4f18ac3698626974b12ec2bf8ba49b0b1be43a34d838ce2025422a485b802e001442d4d818cce13826bfc565203135f62b68d289af7090c6bcc66f0e7935de08a84d09aeb12cc2654d7380ca018402f8dd31b8a13c46e74d71818602fc2d14d6f849a3e440a54d6d994220da212c707084935ae031806105ea0cb26b4c66f0949359e2e686289acb045464b4d63840e20047b2824e9ac30aac3d747698ed209326afc27d05fa0d3a6aec2071ab70ae4126475f8ebe204a6acc021004e00b475984449aaf0e4421441a18ab206826aac1cb01ea052a6a9c39f0dc935460b9815a8d6f01441e884df08191ace35987330d6d333e0e8814a96c70f3c027848692db14f42e08ccf095120b63ae882c928b10443244907928a25b44838115141525b6088811712d925164a289df02262d8a6a7c0610195353603180ca9a971c8439e4d498df61c5a6a3c4bb1a8b1c3437247df88161f7c2074d438b8e178a6a0c1db198d32be329858b195e1afc35e86491e8e1d1a005c00b059e1a22657c58b0ca632bc69d4c8d8ada323269fc5cd09c134f6386850e9a7715942c5855c9a7319d42e586489a6f19c404a82a09a6b0edc1e4802e82bf00740af4d33809a027a698c37d05a61a82697c79310c91c0e38184258ea21092411c82300d9193e32b864e9a5b34b46fd84331bed34b621c843b1c6901e624280789a5333242d84d279d6e)))) (q (q (ReplayFast.packedGroup 6 0x339462e858b18dd348604a8d20a30f054c19351859a7a1c3489fc6e306512ff65f8859117f925de89f89830b2225da8c1c58d0b162a825d1c159174503fe07f81010dc946062c18846a2ff1974382457d8afa21ba046c08d05ce0a82866c35d219945f623d840ca2f7149c4b84b0b9616147c296892e96172c2c293892ca2f32c5c58f8521127545de37f8c3ea2eb08b452a51738b8e192251ac479146945c6253840ca2df404c3a64c29896a12cc6144d1f8df2225468f516d87d614f4205516b893614f48a751698e161892669c67719a634727eac8431fa9446e88d85f6a2cf1c0427d8746918f1c042c884b7118e1d1a8b2c0bd0b4d458e25a84b717f530b64c58527185925e6291852f12f145862918bf283470bf40d1515f8a52296a8aec7090dca3abe2e98eae831319a41df8188a2b742bc0175159a09e188a182c591060945561dc843489f741ac27d505d821e45527ebc4b5060b21d4439882b1d6e3f5c2af41a3a0ba0c1465587f303e2068a8abc5230a522c2a8aac3a3088d42d687290b49a23195468851538a4614bc4ba51518a6e287a82dc66920b5453e1f584049e771c3479d514d898232fa59cc6630caa2ce28a5c4b5222d45263188abc9627198c32a8b129a231c5c7628d10a28f14b428f89769a4f1e5c27d48619a4e2182182c02906091d465428569155d139e3a884e6a28b1e4c41d4c9199221d2a6b6cd6d0b61450e2c5858d185145062b68b0c833b162c0ce513f8b1616344ba4899913244f62e3864aa2773bc46a14bff8ada15945ff51378ada15945af50e5877e4392852c4791aa610ba842c491214920b6416864880e301940384b318dd24212581cb03166144d635c818b0811209e4138252a0431ba481051338a26145423d85a2a2630e8c6c0512d89c2014c11e512789823b3a892c52d12353b2e41c88951d95448e2aa87de99a3334468e511f89821b9288ec46d0855445e40d9116882310441d1844aa22f445c266511b9e3e157a88cc23b062d445e08783149d971c042c68ecaa22b16347e8511399fa01340e351118d8a18e2886c3c9092544261e0844aa20f17e444a8746a20b11dc21451038b9a40d2880c1151a1d43fe1f5840ca1fb085c13b50fb8b9a124a81ac3eb206941462e68bbb8e162eea792c6671b1d366e33384a497770fac3144b57979a2eea57fcaff0cca195c5894aff9782196457f4ae9a0a22d5c5744cfd838e037404d4bbd82a6366a2b0c4b50ac12eee5de856f0aca2eea5decbbd0ad22ff265ec6f10b9a32f2595c4b519f92c0659586570cb22c02595cbd70cca2caa58acf250ca6196458a50f99e1a143a87bc56d0ace313a7d7c56d1f5d43d62b28c02a1e7018402f818483473f6c1b681a302b60c9a5b4c5cb0cea192a4a1c58d0b162da24a0c9411286149c5b549418a5e148c4a050f18cee38d25abc66516ad2d4e2b7856516a543be181834ea1db24ec2928b1ea1d726242928c2a860b06941a9430386060c14017495b8ade15944ad4277857a09da03cc56f00f13d6e25d85811eb532be20a8cae960f12ec7ad4b05960a195c32c8653160d433e86786590ca62cea874d0e90cae196458450e9967219945f550e7890a16ca806c58d0a4640346c250e58b0204942a68446a1c70db47b050e18b22361286ec6790c661a7a86cc3c521313fae3368feaa1af3bb411e50d5859a1a2a858c2fd216141761b68cab0e1a4172868c58d0b5d433e642865f167130062b68565180143361168ef297d31c2c8344b378b1a3cf2582cb0517d2199459b50c98ae215bc4ff50c7872210b2862c5f719431bfc33c858d19412c1632e865f1609430e2c58fd0a1830d744e6509d8e424272805c58b201542ee1168a4aa16f0afc35850b5a16a15a42b28bdaa16b313c2b78bd08d833c6c360830ea1670d744e850b1a0ba0d32857c70b0baa1b92856c5910b1630d2854ca21189e15ac5154a218aca15c45104b5596aa15a45ba435386a63c4c1a750a7a14e27742b58b74a14f15942b889daa1470d7c1ae89c88c571bcc334857f0c5542867628716a13b0bf46a3509b8b2230b284cc6671a7d425e38486e4a12b195432c89c8a0ab4154501856f145541562bb857117b52f4e5e9856f0ae227f25e9cbd30aee288a75cc70b1d713f5e7eb8f369f3319ec82a8f4719c927ee333842b085a11b423c8f9913f52c365868565161d42463358f98940f281c2b2856b1411281e5fe8571140d348e33185f89093348c424508f896630aa50dc575143541661ba86b29d971d1c82c85ae8bbb17747654c4b8ace15b46254a1b8ace15b450d508d874e2ea2842c35d2109421e2b3856d16e92f362b385730ada2f32842c22d2041420e06e8096a0cf15ec833508189ee37c283ec793193141ee3628800a0f316343a35077a10a1ae2838d0950d7141b6385832c91071bac441506999560db482e4081810206e2833c4a10b81419625086aea0bf1c241f5850ea0bb1fcc7b0505b893a1aba82cc4830ce61aba6a9c39d1aa5415e28f852918592c0e32a8b0293f700b401089faa0ab172c33d8648a0a3196432b8ada9a3f347c357504d894e1aba825c1f10275411e23c80ca9fb70bf47ed4bdd8c7e1de40dc4b319662198c3308b0496632cc43328bdc9607196432b8b0293f70e7c1c8823d090d27de4fd904713ee15bc50450478ae2) (q (ReplayFast.packedGroup 6 0x40c0ef4f0780863c1a09dc0430275479623a839704a5478e11f80f323bf0bd402783149abb180c6ae87b90e5218da6b1c6071ac60f628e8c011002e1eba8bcc391220943e6335829ea1df1c241f5862c97630fa440e45898b122ec2865c33315b5412e22c8488a00f15c46944fd985f600bc08c83149fab15e4253875311093e962e983ed0c513e4e259851f1f4a1332729c2f51ca646627b6c6e90e0a1aec80f4f39825615342224f3782623bba6b9cd73126614a44964e15962e2cbc295893a9ae714bc2968b0e96172c2c8bc4cbf8dea32fa698c6771faa364267ac679193222b4421836510c634c2477c8dd191123a6219869e91bf0dbc1be48dd86ca474246dc57f08a92366759844291af11740ea8fd8915f0d941248328915b3e6c8098c9691530d6c2fc475981b211747b644498b8e1d643ae84490bc9229e77590f8914b014c8d748a3907222542d786950e8d221e03090ef020600ba41ac2ab1e711fe63e18ad30fdb197454547c38ca6195c54641c5838a1cf20cbc0d9032d1e3e02b90ca875f10cc1d744f588ce2022044c0e700be07a4044424f88c20e1c1eb420d83a61fb20ddc3c50cde34fa061c8bd23c6030c45a833300c601841938365117e146c2c6906311361ddc44f81f10b6215c445540c3818602fc2d28887117e018402f81bb030a083412784f5084a22a227ac5251b79093e79388ee841b018402f8185041a22942978dbc841b018402f818500ca018c2918dbd23ca35cc7498e691c7e38547c987c28377008c00d904b110e477c21281bb11b223bc474810f00c6018419988a5064e438c092836511be22bc79b8df70f1e22520ddd1df084a030c05f85a511a635cc45f80bf00ca018c03080230036148c7498e691c7e3e4c0dd81b1026a06a40ae8e4b0a721e6c7b287f9049e029400287bc8377228c21290071156049445f852300c639a40308e3f00ca3a4c27a8d73037607047258e0b019e083419988a6841b148c380856519ea16c423088371d6e083441a874a914735cc21288bf00c223742918e3f11ae22b409288a291af236c05f8023036206a472581911fb6235a479c56f0bf1221e44388b523c60ccc44f4887a3d21c348f38887117e22ec47991eb096a23a28f5c4b311e5221e0ae80c3017e169436a80b700c2017c011801b0a9a3d0c71f8dd3110e02640d48e0b1c9600cc06787bca3d322fc8f1870d0a4622f2443c581110d3d8e2b78f62a0eb064483a51e78e1a477a451c16511453e4e3068f9291e715b4032805f23ce225444d88190eee132c47985aea3cf1bdc03180610e960d9419351dfa3be22fa8f2c58d1149478e21288d2a3c30f146c051df8b1a22f28eecef111c9412e825813c9faf162c7eb4d6b8e1a35aa8edc5871121476637086d30659112650d822904ba0a7a14dc4490535475e335875505d21ac28eac70b1cb61b8419851d38e1635aa8e8c2d306f91c76337871d090d23ce1d184830811239e1e28d3e91c713ac47188e70a3a23ca6afc2c90446357a8c0c61f18551d0677782428dff1bfc3a04cf58aca33d2321c2af0c8545ce04a9180a27b19548b94a1b8caa44f20c4c57f0311281e50d8a069a8719546a149558cda25527e0c66f232134e607d8d3899b700b466d444f80b23f02226c44f0e7611323d5c2ad10523ec43d547b78c1a1edc6ad51cf808a3cba691c6e91a4547361f585430819472e37485f8a3930b9c17180caa2ff18cc8bf47a98ad612d408984cd0f5237da670c2c319c141c683886ae97d74724642865d17d54726329865717d922464488d1ca38f0a9415182e304f9471648a833314b5470e06280c70d1547060ab8d8aa37f055c196518fa316463a8dec14d06592d5636a86d70219036e06d809a96a72d4c5aa51bb8b9e0ef427051b982ae2e728dbc6e10da60caa8bbc6f922ed46d630e86e49cc305641984e5b8e1618a2686ce5b1a1a39828c8c5d104621392112c22504f9447e0eb81aea15b014409d4bfda15a2ff462750ed8ba2380a7e3c02f034a43ba7ccc70d223d39b611d91909caf08f4729c2151e7532fe17a8cbe851b09841464795a1da2cba1d6c4151f310d9e1d6879506cd381e3848fc6978b381c606856f1789381e2b6857317b5380e33384e49bff37fc7368e070512395a6ffcdff05020a2c7014dff9bfe0a147294d0d8e8a39721c4c3ad018234341c451b38ada16d28d8c19d0b6144b615e827883bf077c0ad479589721e54142838c9b87085c13d42198dc208648964dbd9b7a05ac0b08dc290bf00a442f51af872200ba8d6c42d0b9e0e442434af386ba0d5c57951ab81e205128d4c2e90549469e294894ca34b1be43824d0d848e34328d1c42f018146863718314a33f08548cec32d065207940ad51278de23514378918f224d459605c91649f3b1bb47ce51778e0245da8cdc4c502020c528ccc1531e762e748b1c2cb04b5423e167868e9a8b0bd46a24e7d9ba639d473e84a31cd10cbe19783269807458c8478c02a3233b3c17d9190a32f1c2c8c586e4a32b0cb48c9c1070dc9464608e8314a31f1c347e34d179a2e13928c6c11d005d0bee17c82fb005d32a637c8d1d06ca32a28c5c2ff2315141628284fd0dc9462e180802e98570b3412d4bfd8b1a30aa5f7cbef17f946260a6832699cb1c3426183010dc931762c08eb3005e047c271474d8e9a) (ReplayFast.packedGroup 6 0x1dc0088def0802379c1c0818301c6116c0c58ddd2472358c6ef8f710632007c61585fd21f60f64531891d10020ccc8884077802237bc2008de70702060c6fa81970d2a378c0c5907a802300441e9851b09061012008c0e300be116c02e8047217a00441c38deb250601dc23c92850c0e0f546ef82cd031e032c6ec81c903ba076c6f88de50b5a373c6f1867f0f3a1c540b4871b0a654a1622d9284a507011c22d8df50c024a0c942c3dd09e213a46ec52838d2a180494150bda17a37d43008cb30d2a4a0e40092818d8a108a85ec0e308b601dc1ec83d70c0e13c42768ddf1bb237c416681d908fe353a03bc0e300be116c3ff88011fda3be47b2881300ee19fc6f190bd21bd19fe071805f05863384065818f1be2075c6ec8cc5041901de3ff867f01c611fc6f884ed0b5a1c5403b8532a4ff0dd46f250df81b21a7424650bd8b5a37c40ee80cb054e0b241668de11bbe082c303824ca17337bc2008de6a05317f403f8deb00fa37840cb8df5059240a283dc601247232cc789d07b0c6d0e7623b839c9b2b01f46ca47ef8fde1f3432147ef8c1a11a47f6903907b21cfe00b8d5a8d03036415c91f08883028c3018d930f721cfc3408645088237aa340c69705561a0422f846b1bda37c43f7800504163784163808921be36b23f7c6970c060aac85c824c85bb1a5c30182dd00fa01ec0078de11bb61fbc1a582c721790b76155805b0f5e0b74102820b04fe3c4c6f04441839249f42418ccd08ea01943018cc71bc2364c7c18775084e11046f3884f07f236b293ecded032e3c346f4527b8b1e123293bcded0bfa0aac411906108b6117c22e8de91bea123c6f848238002003c411448f83ba11ec032848f24ee032a93cc07f08b2418293bc3eb22c907ce0f98dd8891f37cc30f8ddf055617f41648de100fa082c6c987af0f721b240ee847b07d616942d485bb1bda1a7422c848f1bd610c42135275814607446ec850d03be05740bc8f8da1b636b23e8cdd902ce3e320cbc6430c021a6406c845b0f9a1f447f686c919660f740cb848d06fe0e1c2c684311bd644146f848b390021df44598cb2a1bf437c03652738c1a0e0423483de902b117c06b8699102a436a938c8ff120a14a4485526f9e163bbc936c04f026d1d363a486f90e9949ae49a92698cca257a70ac6611255142e296852f1809141e283850b1e7d35ce6b98e14a4cf462c5ce526582b2498e38685129c43388493189c1022a26ea931c11102262b72710c92d11ee045c493443ba4c6388421d8deca4c710fc2198dea8ebf035c3af904aa4c300b41108e0307a1497623e925ca4bf1bc437a8215048549768c0861f005a094a227c07d089d44ae02983d08f33033c3cc48118866412c32288112256107209ec0510279412e219904aa4b71dec0375259829a061292bc5031739495600a83d683c7078c0d552538ada15c44d452518322231a927c4bb212d49361e091fca4971a2c7805249890a16d2923c35d0106045c0dc52458966147c2665243878a43ea920c3c518b625f291fc3c5160d20b62bc85471631157620a8657105a157291ec8a91129113e159844ea4771b5c37086229e831d5462c47298dae3d0231dc63b0e521ee291ccddd0bc2379a3d2c4bb0a6a1452056c7a5015a068291bc66d09c1053e08d814f0a760612850d0a11a8548d6509856d145548ce2b8856d141548c623c84289f4319bc1e78fa0a45f0a8c06f8098a45b17441188954a4570d842b885f8a453170439d86aea43f1bc437a921e9fc3196c7f0522783e228c2912c16b12493b1623e818e992f3b1464b522382d60c34487522187ce1452078c0f1028d42ee85d8abaa43f0a5c11f507d86160c3483e85f2a277195489d496d8b3225b290ecc070a5e25ba4c6c5290a5a263290dca13022a279a538c5290a5a264239cc7390e621cdc538521999c21aba538c4a714e21f62897d14915751bbe16680ca8d971a1489746c78d0a1ac20f3c6f10d961b1c39886ef0de61cdc36688bb152e2a7c31a8631153a2a641f585150c46143c0f3847f0d0a032c25586b901ca10327b5c0d91ed5404e385833086930bcc130834899b332248098d9091d319d44748cd888930b4c22448338de620ca1cec39d085d485e3798329065a07948ca8d4702b50a361ac828c97532ea47bf409f8092027a90ac66f046e363a909c66f09c948462bf83cb0885463e8c7802e99c311fc6704eb9a3163ae2907c54707a1390e0e581cf1c850e26396829f0711483606a869d23d1482e25d870d02a61452904c58b1b0913ee38084fb0e95236639d82a081b7160446c40418082036a903d1a307220302476c4bb11d9481668985790a6a480e02884429e3b35d42598f1ca40319dc32551ff88fe47b28fec66d094947ee7708235104147e62c08434a3ef0b2489751f5987e266c2908c1aa3e70adc1284f2984a23fa4794513f8daa44fa8f8c4691ecd3a8628d87151e662a3a747c2c904f9399e2bf84469ccb03ac2e04e639cc63994746860d1d41398e7478e630c02399a747c6070c063a3a3dbcde71bbe37a4234820707021eda8f7cac515962b5c3178ad0958b47bc5648633158947be3188635159d435e02290d6a3db0b3c34540f581ea05128f5c1e106693c162a38f049ed70abc7b58642a3d30aa416f51e7808a090c11e866f09c13b560f38ed483bf))) (q (ReplayFast.packedGroup 6 0x37d407684731a5508860e887e6830703a40c7416d88b600dc6b1877f0d921dd43b280d702da37d434a8601091a167c7ef8deb08ee16346f8416d818e116c01b8d630efe1b243ba878702da1d9406b847908fe37ac6f883871fbe093c27684f709e618142ff84eb1bde37641108489086e060a110c0c7006e358c3ba878702da1a6c0c1c17b196a056c0ef80ef063e376c0d08de5039a156419e8341033644e420d407780c60c7437287bf020e3acc262403f870e0f62008cdf3007e37bc38a80771bd200446f683ff1bce060c2118de500be08846ee923904ea37642748325003e3c9c56590fb18562b443008df484eb074427882d90a661e746f18803057e13d442a8df0844301dc6f48df3007e37bc0088ded07fe379c1c0818308463794022821509d21d046ec85d903a20b643cd879d0d8a200c13a8cb30bfa30ac6fa4077830637cc071807703b20ec46f382211bc60afc695803f015611d46f7844d08763a82110c2d300ee060c6f9803f09d237bc192801f07f21c5479391811bda1acc6fa869515ad01de6f98dd9044237c403b847b1bde18e40c1805f01c6077406582cd1bea34ac6f180771bde108c6f2878b0f9a1f6c7d481dd03a205a432181491bda13ac789422184420fea31dc7451be908860c1847d0442460231cc1690f650fee6fa818308460f563a28de4876310046f78df307fe0fd46f680111bd109d638a86388307377c6f980e304ea37d41d88de30306062c7b88ddd008e48e46ae86950f6e0fe46f641839be6180c15c815d030637bc1fd8250876337cc30182b90d2e00fc6f787150c76094213acddf1be60f546f1803f1bde0ec46f482751bc218f43dd83f507f2377491c829d1bda0a0433f869d094a199c529463d84160aac6f9815d04960fee3da867d0f650ec66f9803f1bde0aac00886071bda0ffc6f383b102f237642788f28876337cc01f8def002237b41ff8de70702181c15580e31ee21eec0188ddd2472081c1d8403f9be6060c20187bb1bda0fec6ee803f1bd10f566f9863d080637b41fd83d51bd118f616180e306ea0c9c762805f064e07640bc84e9003a33848c2815a8847108c6f9463786ea378a211c63d01c63dc40c18def09d2376416581db00be108c0658de908ae13c40088ded10aa18dc6f887ff03a63be416c403f807e004485c463d9be60b2c00f831f1bb2096c2fe805f01c6076c0658457008e379c0228ddd084637a401f83811bda0f6442a87ff080637c477c8def03a60b62211c05f01c6076c16580cb08de37b423e8df50d2a11ec6f8845706ea378c06c91930e2a16b424688130f1a18f421185fd19e60fd491c461b87ee37b216cc4f102d2052213ac47d01c6017c6a082c91bca032c0c782b7039207740eb8dd91be2331430d879b04223ec47b28d971bba085c92a8de304a20dac2fe833b0d1a09d4348827f05b149560f6818a8c37186c8c9c3fb1bdd1f3e30386031bd21f3c6fa5111859a37d406480c50e8a35be2d38df08027074402c800f1fe640ac81c8012801f00340078d6e8fdf0b2c3f78ddea17b0a9c15f8ddf0416427e1268f911aa942066ec831f1bc941ee0829192a0530fcc6f75027a04e169276ecfa9063e37640b281489b9f14346f84145a17e377a00ac015002e05147c8824c99871ffc4008ef91eca0514009c0130499021602f808485d70f6417590da8fcf01f41598ff28ddf0544030815d08ae05e46d68dcf0fce37a42348cc31bea1bbc6ef47e780c2054c0bc8dcf1b5a029c22b815102ba1f9c8f287eb1bd6379c232909f019637d43ba82cd05923e0c6ef853f1bc11f9e030815302f2123c6f68dad014e05440ae87e71bea119476e8dea8fcf17f48fb861f1bc2377c3f38d92891f029c058845b08b2117422f8de91bd637c46fa91e519c2123c6f14edd82ba054c76e8df108ae0544789c5bb0b493b7605380b308d6119c6fa8de923ca0fe42fe861f07e236b46ef8de7213e3e241284dcf82a6029c0588ccd01d2116c22c845d08be378c6f48deb1be237d424791e49987029c059845708d237d406582c91bc2082c3f3824a91631efc66147e580c632e465b8069215637740188215007200bc3df8de68c8f05740b890931bdd01de02f80e3080207746f383fb080637a46f6838108b637cc03b847f01960a9c16482cd1bc21f946ef4221842a3774323821d1be608841fa8493247219fc6958215003e377432381ed1ee119fe6f08ddd1bc60a741408a4c8c8f088410e8de1045203946f1829d05020fd46f9849324722932299c5331bbe05a432380630ffe200c77c877f028e052400180a303a2074c8558de51be236b416580e301121ff46f980771bd9191e2998ddf02d2191c6d680d500d21dd47d481470292005405883d68c8f191c0088df28c8f018c6f6863708d2119c6fa8df1059a215231bc80907fe379a299c1690556081c6cb8edd0f6a1ee477c880324aa051a1d7c7451be100fe1c0845b00ee0f542f08de301b21a7429986071bbe0b3401f83d70c6e11e46f5904b11620eba31bc0e300be063c0658dd903ba420201fc5e1007e0e043fd8647075e37ac401877f10021b146b18dad00ee0f5423c8de30d3a19fc31b4d6381ae01b233fc6011bea181c6ef82cd00c6200c3bf8fed08b6017406c884f205236b407180cb0392076c7f982ad1bc914ce78983d887ab) (q (ReplayFast.packedGroup 6 0x9b606a82dd1bc60af415f8de11bbe09b43d8833d0bfa364a19ec26d0f62035416e8de3057e377c15e8de1067a1e9c6f4433d81aa0b746f181030582379408280c90056094c78883ae84db040c6ed80d505ba378c1608de5057a37841a182bf1bbe082c06480ad0056402413686451df50b7606a80c9020e04140158cb9196e0b746ef833d1bd218840ab8252867b040c6ed80d505ba377c1658de5060601ec0088dad00ae11a47b587451bda3b5c6f842dd860603540818ddb00f602b416e8df108d6066c2998d951bc20b1c6fd8de485bb0b7422f842308d22e346f68def1bd217f41f883f91bce36b46f98697109e4a043be42dd8a660c0c16e8de507620c0c0818ddb00f602b406a80c900560cf46f4860d1bf50cf628682530bfa418216ec53305ba37ca181c0d5019202ec0818ddb015a008c05180b1039e07346f88de50ffa00441658df51b5a377c18191f11bd10c0e10f8193867a37ca06ac023043e035406583451bea064c6f580eb0306378c93e8df28337180c6f9419382ae066c6f483451bea1194011821f01aa032c06683031bbe040c6ed80ad0056094c2fe81931add066e1a28df50606377c306819a868b03543ed8de5020e04140158cb9196e423c2fe86151bd23bec0cdc023043e035406580cd0606377c056846100221da46d6419380f6073c3d640d58606377c06a873f1bc2115c02d81031bb601ec056819b1bd211ec23a847d1be237ac6fa81cf0ab221a4322910f0eea064c6ae419b8606377c06a873f1bc2082c22b805b0206376c03d80ad01de32d431b8df508fe11e46f88deb039e15641c380b51fe6443c3d787a31fda064c304860f0342066c127842108360cfc1a284f30c8244e231bc20b08ae040c6ed80ad1ab618343dc8d951006073c7628df1070e11dc6f540d58fb637940088dad01aa18da39fc4570606377c0818ddb015a1cfc0e78df108fe11ec0088df51bd23d9c6d6473f88ae0c0c6ef805b0206376c03d80ad016a20a47f987a31eca3fb43e78df51ac211d46f4860d0e7e3b1622b83d89ac3040c6ed807b015a115c1818ddf00b602d43d187cf1bea3fcc7f680ef005237ac13e833b034237c423d8de90c1a00fa6aec45708420e1c1c18de91bce0fd41f98dad0d1b1a3486d47cf81de00a423f84791be237ac3e781a08fb7040c6ed810501de00a41b287db1ac21e8c6ae847f08f23b146f84d5d8fb6357c0818ddb06ca0c0c6ef8107020a00a465c8cb71dd617f430a8de91aba3c9e0e680ad00563654789c4611df710bc6f54eeb8d1e1f6a762cdeb03420d0c6ae4ea1a21637aa6cbc50d05b135863ed8d5f0206376c0e683031bbe016c03d8107020a02b4011821f197232dc05a8457019635846f88d9708b611646f48deb0a1a18548f24d978fb6040c6ed81cd00f602b41818ddf00b6357c05a8023043e115c15a4d6188ba33326afc023043e033413280cb08e637b23edc023043e37d43ed80cd04ca032c6f68471075d35761928de0998b14341d74805900a09325c6c105020611ac23484651be237a46f58f1123c91f6e6fa81031bb607341b283031bbe016c08280ad005600a41928de104160d0c3ed826d0c8a37ac77583ae8fb701ec0569009211211a42328de91e1a37aa192c34f04f90c0e0818ddb00f6041c08280ad197232dc18f8de5039a0c946f4805d0d8a1e2c6fa83030f8211a46f083430fb61f9e41482110a911f6e3e08de10046087c0668265019637b42368b8d1bd50c9618f8de5020a041c65c8cb7064a1b940ab802b0c320b641298df508f60eba310c6190c421b923e7c33b04f91ede7d882de8f1b087c106814b1be213ac27885a50b7237ba362c02904b50ad666680ca815b1b140568df5056a37843e082bb06da3792159c78d029502b607780ad08fa11fc23c8de91be237ac1598dd909ee08343c6cefb049d0ace3628cb9196e040c0838325063e37946af82b286070c04081831f069d09d64298dd8815b0a9c0118029043e032c056827d04ea3782056c2a700461b14015801d005232e465b8303015a096c3c5c617236902b6015833b0d8a0a9c077821f020e042c2618dd9085e376c6f5868f0bfa187c6f480ad1add1b166ef82ab1bc60adc93f468d82e237ba175c603057209343dc86c905d519fe15c84f70c1a427a321c45f08d237b40558de885670acc6f0463d8586414a31cc7b91f06200c3ba83d9000e01ba27ac1d1217d11067b28d9284cb035c1d8421f8762087c6ef81d903ae076c6ec8ddb1bca110427a82651df2001492d4605844609f22cfc73b0d7114ce06a83b085bf0abc16f44f583b2075c6ec85391bb5087e0088dad0882087a244c01102ca36b21aac45d0f1d087e0ed8de503ba37c410f84890c75087e0ed8de503ae376c10f821d1bc20d541a181ed12211226062825b230237a42fe81c903ba37c423381d91bb213dc24444ed9df60522244c1490f3a200c1fd444183b210de0b28dd8884711a422f861b1bd10fee27b83dc876300446d642df8d2e0b7a1a0c3f11bcd0cf603280cb198e0b2c1608de11bbe378c03e820b0f9e03542208d6085d70ae422b847b08de11d46f88ded1bd6035c93d927885b311f41294275855203a46f140b384ea379405980a5054e03b469580ab08e611b46f48df51bd618041c380111b5a0c7c6ec816505d509d615682bb1bc6) (ReplayFast.packedGroup 6 0x1ffc4018ef90efe02146ce40a98a66378c1328ded043e019c03780ab1bd2029c06683751bca02a46ef80630c7a022c1d78df48153181c31c91f280df36b42998de304ca37b4053800f043e0b0c15f82bd1bea377c6f086031b261ee4401806f1bd232cc6758639070213ac0ae8de702b60ff40b3406f9b5a14cc6f182bf1bbe0b0c6fa8603057a37846c98f830eea0b046f282651bda02a4056815d00de00e41a040ad801e087c662815a815337642998de3057e377c1618df50c060af46f08d931f061dd43da8ef9058237940b2883f010b000c0374023843e03341328ded0a66378c31e8df50156032c6f4846d19660e1c6f5401381da18f2007c02b015237a40428ddb001e115c233846108b637c46f58ded0852126c6c1400f815237a41a28ddf0046004c6fa800f1be233846f180111b5a20d402dc6071be5004e0a5800f1be20a4c6f183b100b637641a28ddf056a02b40548de90c1a004c93f4293815237a41a28ddf001e37c40a58023002221546d686811bd9052e1d883451bbe02a46f4805b1bb202b40a582931bea18340098de505820b1c6f18de10fde364c6f687b9100633b49398deb0b42379a0a5c3b1068a377c0548de900b6376407780a30a66378c16182bd029637d46f0879b0c1a1102149c3b100b6376405680ef059e0b246f28de103a20a4a1a2c41b00b63764064800f1be202a46f4842109d60d12210c41b057e378c299805b1bb20b2c6f281d1058a378403e80ad01de40aa20dc3b1015237a402d8dd901de00446d686c50bfa0f743ff8ef902ca051a1efc16521b50ec60548de900b637642788def09d6003c6f885b90b390d162788cf11bdd0cf623b8ee4856b008c10f80cd04ca032c2388dec801f003c6ef82b50596016c6ec81d3015237a427b80851bb602b4077833d205601f41a1cde106961f0219ec02906790ad60078ddf00520ad42998de3057e0cf61a282d58bfa096a15acde5015237a4077805b1bb2074c27b80ad20560cf431d400f856a378c0548de9068637d430682d500b637640e984f7015a03bc1a2800f20550b560548de900b6376407782bd1bc20b541064343856a378c02d8dd903a602a46f484f7015a03bc1618d5f20560cf6015807f1d410ad61d8853300b6376405681d3217d061e43591d107bd02160428186816b116c6664085867a37d405a8ddf00b637640e580ad043e0b0c6af82b5010a42fc6d642b5867a37d402d8dd9039601ec0548de900b202b422b847908fe443c6f58df110060e1c27b83d6830f378c0c380a91bd2008c10f82b50686378a181cdf11bde11fc67841878a660cf46fa805b030e2d540548de9043e032416782c91bca3784181846708b637c46f685a7209e130c821433d867a378c299841a867b108406480a91bd202d46ef860d00b6376410f82bd1bc2082c85e867f09d613c420d8df11bde099419e4421815237a405a8ddf0c1a0d1420dc0a91bd211a402d8dd9039602b403d8059221e200c4148f65016a377c3068804868b02a46f4805b1bb203bc011821f019a09940658ded08e211b46f888531bd502d601480b5068a14cc6e88de2868b061c1a2841b058a0b2c6f083031bc9106e05a86c4868b02a46f4805b0046087c22b846908ce37d46f882cd01960c0408684c322c90d0e02d8dd9039601ec0568fbd07610cf62d285b71bd90c0e02d8dd900f6072c05680590fcd02d60c380a91bd2016c011821f06060b3405a82b588ae116c15a40b580b602a40c38303059a357c6ec81cb00f637a402c80ad01de02d477c820d1be211fc3c6430396aa48ec31186df02190b762378dec83430424085862081ab3ec48f440a980b6376402c80ad01de02a422b847b08ea11bc23e8df11bd637b46fa81d300fe0994887902b0d9213bc6f783f31bce37cc34a904a8153016c0d08ef90ef600446d680a91bbe03546f1810502ce0fcc4278de6820b14cc86d40d58052087c06a82bf0c860412054c0111b5a068477c877b0f363d9405680f90152378c05380d4815302b405441a180b63764015821f197232dc16e8de50606028c05881d3039637c46ed80110212042c6d681a11bbe0d0c129833d0c2a33340c9c1931be90d0e02d8dd901de13ac27f8167028d0cf606a8de3015a00ac10f8cb9196e094c2fe861504a237d43dc86990d92409a0d0c2cb03410c0e02d8dd901de12240a142dd80b6376405680ef0056008c0e88ccf028613ac12985fd002236b40b383f307ee379c6f68df3091e00e413280d504da378c6ef869d0c3e1e3c35988ce84db208c3d640d580b6376402c80ad01de00ac13682c3057e0b0415e8df51bbe37946f081d100fa03547f982651bda0fdc6f986031b263d941fc879b1b5a059c41f42d59f22364a136c023043e122a0d0c023043e032c02d8dd9005232e465b81d3039637c46ed81f70212188412d41059bea187c12d40d59f7e40e40a587e91b25016e05680ef0056040c6ed807b01aa0c0c1368df505860b3c16482cd1bc637946f08ddf0a660d0c02d810505ba37a46cb8df1221637ac0d0846305a90b7606a826d1bea0b346ef82c91bc214fc06a826d1bea0b346ef805b0206376c1618de30a660c0c064807b015a00ac81c8f131fe5041606a826d1bea0b346ef82c91bc20b0c6f18533059e379406481031bb6041c0828cb9196e17f430a8f271bd1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fcc042c0111b5a004c00181a71bbd00e601c8d6280db01c40188de900ca004c0018ddf055600446d6853300ae087c237808501960b246f0807d01423fcc818806c814302140188de900ca11bc10f80cb059e37941648de10006377c0ea81cd1be2376c29f8f8924e902166fa80130006377c0088dad0a66069c6f987cd05bd01c60188de900ca004c0018ddf055600446d68533043e115c0388085014a059c6f28cc71bc202846f680a71bea0fc46f3803921561dd46f98f830c06364a050c0a11be2004c0018ddf055614cc0088dad00e202140528de5006237a4032845f0ffa37d2053c0a11be2004c0018ddf055614cc0088dad00e202140528de5006237a403287fc8143004c0018ddf055614cc0088dad00e202140528de5006237a4032821f08ba11ac2318ded1bea37ac1678fc2810b00c46f480851be2117430d4085806237a427f861b002236b405880311bd2004c0018ddf08b237ac05391e480e300c46f48065002236b400980031bbe003c10f86ef02b614346f8845d08d6118c6f68df51bd63f0c1648de10a7e3e0c3ba806d909e0d02018c00f043e01c4058806d006213ac377815a80e3000c6ef805b00260aac0088dad0a661da2037c17b02b500c6036806100de11840188dea80df004c0018ddf055614cc02d8186806300c46f6821f1f86004c0018ddf055600446d6853323e237d46f982c90c0e37846c987b91f06200c3ba83db000e2132036c0130006377c00880848063004c0018ddf055600446d6853308b6016c3b4400380060b346fa801300da37b434c845f058a378403e82cb1bca0a9c0318533002236b40378ddd042a01c46f480311be205241f59110806300446d68057001e07541aa87890062203c1c74071832e37ca036c00300260b346fa806d0d2e37ca036c2a7058a37841658de5019214cc03680710f9247a2038c07d0a6600446d68057043e1e240ea8df10b76168a036c2cd1bea0b146f080111b5a14cc2348de907e201b2037c03705020b5a036cde7109e03543be4003800601b46f44003800637b4031821f014101b60018ded00c637cc0098533002236b410f80cb08e637d43db88b28007018c009853305a600446d68057043e37cc34e80cb08ae01b41048de9032e37d423f84791be237ac1c0807f0006376418f87ab1bc9000e27b82b3049e000c054406d9be601b41f48de880db17f40088dad00261a7429981971bea11e46f58fdf10023ec490682e11bc209fc3f9406785520b6a009cde3002637ca00ac48308761d7c1c18d630cea1dd43c3841c802700446d6821f002a17f40338ddf00c60ad467c8ddd00da37a43008df5002605b2036c2bf002236b41a282dc80cf005410f86030c0e37d46f482c300e1008e031806106ea0c9a00ac02306ea00446d680631bbe018400a8dd91bca0adc27a402384ea37d40088dad043e01b40338ddf0c4e0ae401191290196378403782c11b2637947c1877521b605740568dd902ce0744211826c80cf01b413a8df5043e34ac22b83e91bd248ec0558ded08da11c40598deb1be200446d6807f07023fc40338014815700446d6800f197232dc13281cf1bba085438588b11bce0e1c01c80a990061dfc6b1406d802236b410f806d1bbe0ad415f8cf91bba02a40e78de901560d146f640a9802236b4007821f197232dc00a80a902ba056c0b8870d1bde13f4103cf3f04b5073e0088dad006e21746f5846d02db05b46f6406d84ea37d40088dad043e0ae401191290196378403782c11b2637947c1877500da37a4234876880db00446d690db00da057401c80ad1bce0fcc0b34023857200446d6821f0192115c01187691bd202ac23d84751bda37c46f5869524f20bac0e781d50416376c6f28de1069633741038ddc8047008c4008f6504a109d60088dad043e004c1618ded0196099422b847d08f211fc6f48deb1be23f7c03f8fed04ea217401b8ddd19f20ebc6ef4275843e004c6f680111b5a11e46f5847d1bd23f7c401877f1fda01fc23f8df108ae09941d78ddf0c3a01b40088dad001e32e465b8003007200dc6f38ddd042a22c418e8274875f339c93f43979b9e37621c7c02f071e0e5c1d78de685b70a0416d43afa09637aa1c3c45b0fc108266f1869d0a6611f423a8df51bd6096c10a821d1bba08246f0438183a607548404345829237c422e826519f2377401b834508fa11d46fa8deb1be61a54036875f0efe379c364848d0b5a40a21a2c0e9043e35320a4c21f08f63edc1a2847b197232dc6f1838104a613ac28685071bb2059c08287751f52096c165814903a237921c0c265005a0dfc1c783971bce37ac22c8cfb185637846fa869910210d1623d83f309fe379c8f280391bd637cc15a8de30d3a1d7a15ac21f1f6d022e045877b0cfa05c43d9408b819a022a149c0cd00d907ce278831f1bb1069e1559031207203e20a5d0df1be5029e241853324ed02966ec81d10fa1028e6f081a71bb5022e0b890da810b07cc6d64067863e0f5200ac5331bc609946f6821f00ce01bc0558de9014e02946ec8437002a13dc6f8808b00c6377c303863904a1005621b8dd90a66378c1328ded043e019c03780ab1bd2029c05180a5010a37c404580631bbe181c00a8cc307b1021621b8dd90a66378c1328ded043e019c03780ab1bd2029c042802307f6018c3038dde810b) (ReplayFast.packedGroup 6 0x1b0c4654343802a18921a0c6e106020bfc69a8d80867b498c69e815719a90c161b0835b15f90c0e3758bb485d7373421c8dca85c334b471942df803e00a409b42dd825a047475742db81ba027216bc42f08990b563ab8d4a859319dc50d42c584c2028a15cc10120010ad617a8cbf22b5053e1f1870d09761bcc1e383f523160a1c0a78f3b1e7e00ba159c35b11e237da157c0fd03510ab6024903c85570374153c04901310a4e8d186e481a7150c069428b8b1635b2142c5650b1621e42af42818c0213e213ac029003a0902136c88d09250996242869e84a30e7c216424d98a2314a124c15105fa0dca10fc7550cd60ba435c420d89261b8418b420b8dc64462104c5cd221907de8ef882083e70bd47858b9d046a055c01741d58ba60fb431141cf809e01140c241a7805e04643a0419b85ea3cea0c9c5750325065e3f990128327044c46541878056008409a416d82da044c08a89e482db28440888b6482d3044c08a89da81f336cc07c852d0a5e2fc20b3c063059a411a0a5c98d2439052623b8cde800f001c7048e01050238120a2c73306f903e66d980f91869041624d871e81f336cc2958bfa81c30384708816b1b8103860b081651b750356612858d189103368a18c4c816b02d44c989730a3a260205ac0b5228e25aa05ac52912cd02ce4ac895d0a522592058c6d50dc60caa057c0c504b502b60eb82028157196c31785c50d3e34bc2f140a985e619541af822d0692098414781b3061d029e25d9210814b0d8433280830aee3b02051c65316d102861df8e66812f19bc243408b8eaa24e2042c6d30daa238203ec4b7060901ee2c084e307fa47e2038c359168901b625983a70ae6132a034c3ff03161ae2033c23502660c5a02dd2350aea15c46064057a1ee43d4606403981c2025a018c6711a41005e5fe8746802b1b84369832880270c9c7b083510e1a077a008cdbd02d205c46db400f859e338a006c0df0096026c807858311260bba003c0071cde0a2472c400785160a1472a4005857e085467c82ef23c642640298eef0479000e786844c8003000400180e91bc60ab46f282af1bea0aac6ef80af000a37640088dad000e37a400687751dba13ac0f984f70605003600180111b5a00146ec80cd07bd001e00082ad1bca0abc6fa82ab1bbe02bc0028dd90006033405e80111b5a003c65c8cb70c3e0c6c190882702ca13ac3f28edd0ee900060028dd9000603340088dad000202c46668145000e37a40088dad08ba117c6f88df50c3e0522003c0b5000500060028dd9002236b40b28017000e1df47d887750eca00146ec81cb1bb600040068ddf0026378c0018ccd06360c840188de9002a37741a18003019a019c3488699197637d200ac003199a02ec05b800f197232dc10a80151bce0b541c34031800633340028dd903a637c40e58ddb002236b465c8cb7029207dc31040178002005c0028dd9000603340088dad00ae335a00bc00f043e01f403d8de11bb60d2c0d7400d802236b40028dd902ca000400387751f063ea40028dd90006003c0fa853f0a72028a003c003019a00447c640019bca001c6ef80170062379c007807d1bc2087403f8deb000602dc4528ddd001a00040028dd903a203340088dad0072059c02d87751f52333c27583f31bd208346f885b90679016e0088dad0526000a01cc1431f1601a2018c017001a00146ec81d1000633340028dd9002236b40188fa902ca050a018c0111b5a1dd401c4017800a37640e880111b5a004c7de8de2802b08544584007800a09241934005800603a400280071bd214346f885031bde00446d68de3002a377c0d38813002e37b422e85ad0295005e0758002800f378c00a8ddf0556001427580070eea1d947c1805b049a005c1ed4007802236b46f180151bbe00142758003019a001c6f885010d19001e15580111b5a000c2338ccd1ac603e400388250f7100566f1800509d6000c06680111b5a015c007870d063e0c746f282ad006237a400a87750fca191c6f884670702333480880011ac500560188de9002236b46f1800f002a0c7c6f282ad000a13ac00180cd00ae1d946f9808b1bde424c6f8846707023d42018c0111b5a001400185031bde022c6f9401582a60012009c0e900050016007821f02b607ec001c0111b5a003c10f8013006237a40368ded010a000c23d847d1be237d40e98dd9000a00540378def0b5a205200ac085006237a4001847b1be2074c0528dd8800b02140188de9000611ec6f881d31bb200446d6800f043e05740b8815b0a0637ba001c08500da37b40188de900ca000c6ef8013002236b410f80051bb207440e98de51be2331c3fe8de11bea1a642514005814201b46f68071006237a403280130006377c15580111b5a003c10f815b02ba029c3ba8f830a7e092c1288de1000a17f48f287eb019637ac6f382c9002a37d2053c0111b5a041400940a1814237940428071006237a403280111b5a087c0528dd903a637c43fe8192814b01b46f68071006237a40018ddf002600446d685030a1a37bc6f885ad034e204c0a540a1810a00c46f481d103aa0e5a042c0a11bc201c40188de900ca004c0018ddf055600446d6853300ae087c0428ff300fe37ac23a80cb059237d405285fd104502960018ddf03362312050c0710026000c6ef82ab002236b4299805700fa)) (q (ReplayFast.packedGroup 6 0x6cc043407f808a13a202ec3b702920854615861701e2050c1fa805901de011492f805f1a6a017418f81070182465a02ecd351856185c2fe845b00ba340c71d8e311c5e3394277807f007e03641548e2b1fda3fcc0e48e4308fe169a0a4c0f102860164068840107fe011492f821500be1acc4148cfb04b6458c05d80c9240e3dc43a08c9f0bde0f1469a8ce5029a390471d8e311c8a38bc3228699190a310428f8c1c828f07c4425414381a2050c1c880d1042a0114414825b01921d041e0842882871f241e0883281e3034410a804519f21d0441483b7078248c402280d1042a1d041db8cf91052185c92f805f06ea13a40cf80b1232d03be02284e91c6d0166068840107ea0ffc022821500b2388c7528e9102c613c407887410f3a0edc1e08803049e3a6c3e48f011ed2096a02cc0d108020fd410a804500be05246e88cfb04b6458c61580bb01923dc40ae8741076e0f0469a842901de016474c8e791ce23a0422f80d903a2113a02cc059028e050c27881d11d09016622d80590f3a3efc401845909e2093c7398e7b04423a0a22cc0591cfe39dc742822181b208820a4c40100be17f412c845908b615643ce8803107e0fec1ee84f11d4e038c0a445599052185c0688401008a497c10a805f0ab21eec0ae87410b2e03c42788d9f09de39322cbcce909de38622acc53902ba1eea22cc8290c2e034420083f5008a497c10a805f1d2a387c07187410be21162277c3b71a6a042c8cb445987820edc0b18d870e16050491887471a6a465c746832b021611643fe8e491c863a5c27785590b5a165a41fc45b107d20a638580d108020fd40228f011052188c079873b0ce21b7c2e984e307a120fe1ee803f09e23a7a41ac17501f63e540ad4829905220ce10a80450e8120a678085cd07ea1382412c1dd0b81208e1ad835713cd20562b78577135d204e633858d187120466368c70901f3b1c1238328901b147c8bd477b8ef628042b88bd8901306fc0fd800e8c9316445b5443d887a10cc32448058de620323f7c9b90c6226ca1aac9a1149e292c5228a5314820d6c1aa47eb86ae26f23f4c04707a11f9e5998b3b115a2cd23f2c16d1212045c4a447e186c22bc23edc6e5062a040445844518ea615ec25086b908a2037c3e847d58dda2f723c7c66f0f1e3f0469a47d188a2371422547cf8f9e2f843328b328f9f198c3308b088f9b2ce4599865918f51f2623c8d568f7312fc09a47b7a4221b7c4aa40f7860203da3dac54d01411ea629587a88f671ba489d47b19e562eca3bfc77f10e91a8e24286a28f5f14a410747ad9dda090a3d5cc1d0cae2f0a3d1c59b24c91e6e1f586428f1f1e3c270479982ae04323c7c88d047212923c6cfc120751e268c5870d1efa499a3c3c4bb027d1dfe40c820e82271dfc90d811302222d9a3bfc9731216045c4a5477d901641523bdc56f0aee28a23bac67904c91da62b689dc8ecb196c5ac475f9782194c5e147478dc20c0481d4745950e196c546473f89421ae238fc95f0cb6258a2dac5b51e563eba36bc6d70d9e1b7437186048ddf3e141ab835f13e51bae1af835b16811b2637086d70dba1b8c11187c11d1e1892362c9ed0d8a277221cce9d1d46382c6e984390f311b164f6835b16891b0e25b859109f11a7608d8129005d119e0a68eb888c71984231444181d611020dbc35f036d034e38480d287f7119c1fd46978e0241e234ac6f3249d1a363299200851b196414643898e420e22147c35d051d12262a684888d03116c404420b8266082a0eac70903a901be0ec806e8cff15fc8aa4367930e0d9a33ec1751e0d191e17490f88c8714ec90546418e123e9231ec537171518ee33591a88557070415546398976481231bc6d10db21a1c314847d1e1a47b4060461f8e5a1cac839905b0856067c358461b8df645fa307c05f239d165637585948c1b0c048ca46098caa2262147c663051d181e8a990ea8c071bd46a245a98b5245022ddc567165516de17f90ae8b2f165c8d545a58eaa41da14bc0dd198106f606e81bc8397013c79740f5839603d2006c29700190916027802f026a332c12283bd01b5168636a8f308b271a0c1f48f008b1304bc08f8eae8abf15ec336849b221114fe3a990668a6715bc1d38529175104962c081250a1b153458c450789621b7c89884ca89ff15bc92444f58cd620ca279c66d079646ec6c086df0ba247e4447901489470054243448f84b633e42e884e4891b1d5417686670b25122e20787eb0819122609483c7088911ee67d834c84cb197413244778b9a359c31182cd08c911d612b822688e31bac465446d876a110a235c56b0322446a232c47f0d15118e2b9908c83271bac0c9446187d61c2425d850e88bb1bc46bc444188e6003a21dd167112a058440c9244886f194c66941b7822e15d40db4423845a3262210c421190619ec64244218cee19e4640441d8cf2266220dc7090a29049e7ec81271ddd0fb6332922a87bf0f046c043d990c21a7a055c67901550f5690c86b8876315fc22143af85e60d5c18742cb86560cb41658206872f37dc6438588871f0bd4893438786da0bf44a843838a5229121c0c1531eaa073c8c58e5686ab19e42b686eb06a90dce2c38fd086ab17e4683889506a316b47e8434ba30e3d1461543499ca620821a2c6ed0ada14ac08a83450dda15b408a87d4868b) (q (ReplayFast.packedGroup 6 0xae484b48b98e76110a45bc4c110f122d607e81369167176c26f48b18cee0992142c4b503220a1239fc6690e7d22ae29a8786914b0d64691489f8b1635fa224c677089122662bd85969127012c121464f8e86193a27ac4f50345223e0fd80ca8f931f2414e455b90821d0c50d4433897621e20d9c4b70c91018e0d987a080b301640b280630ab610cc21f8db0911b447c0e3483d80a620f206fc2010195027606f809c8037006c7b941498036052202ec01b00b902d600d80b48287006c0a140d980360362404c01b1011072e00d81ca8fb7006c3ed469d80361a723c7c01b0f1d1e2600d878888cf006c233478d80361e323a3c01b0e8d0e0600d83808b13006c2c4444180361102093c01b024d0f5600d83d489e7006c2794245803609120a7c01b029d09b600d826c8683006c1a041a78036069a0f9c01b03e50ae600d82b8910b006c75748798036457216ec01b05b90cf600d833c856b006c15a486b803622c2007c01b001d21a600d926690c3006c8cb48558036223206dc01b01b51b2e00d86ca90a7006c8fb473980361ce2428c01b2391213e00d8fd8909b006c7e34849803646ba41fc01b1cd90e3e00d838e9067006c62e42fb80360bea414c01b2315201600d90849007006c69a47fd803635023fdc01b19b51f2600d91208e83006c42a471980361ff235ec01b1e31187600d8ee88a2f006c28b45df80363b3a065c01b019512a600d84a8805f006c01745db80363aca2dac1df0655165e33889388b2b12cc28f911689df13bc2ed85df0b2914ce31a8727074e13b435d86bd10923d3a278c573074e13c435d86bd10922392276c4631efd11263b7865b08921a8226fc3b907610bde15581c1026a04e40808f4285d7006c096918c81c31d4c82640c384ae45a205fcacb0666298a05bc0fb02b5019683d815a80c70bac6d740618c5e33d200dc4250035008e1998a668037008c00d405f846e19bc68b401b8186006c46980e1117e120c05f80b700ca018402f8063113e14bc17b840b00220e8c101810f026222ec2b685b485ef038445f88d30036018c05f80b707fa0bdc22f820285ef006c07088bf11a6018c6b5855480c7120c0f884ed1156494c45d852909be0ff42a188bd0dfa12cc86886e700ca018c41c883b10ee445c38b86e105ee1ca445b88c3115218c432884e11181137e032806100be102c0c283a3021e368a070c01b11a603846b588bc81c307fc44f8527094e2334032805f01c221d442188190b7e102c1d181f91156113c45d83c5118218d46a188c88037019402f88d30186006c3ab840d081214cc28d85470a7a0e8c46688bb117a038443a8819089e07e445540e19fea474c46140278cda00962bd89468037017c032840d018635ac0618719117e018402f88bd0036227c2aa84db078a0efc26f88b90632038401284851199006e46986fd0e320e8c28d88bf03e2153492988bb0b2e1d8c40c887d10721c5c00d83c111723d04466858d1ec5006e013801b118218741e8471980ca017c20440c3916a234c199889f03fe030a30ec635119a1d543e5445b8cd22012012c7551f2e006c012861d08b60902324c35b08d5187600d80250c3a08f2322c669011518767cb801b004a21446bd45dd8b7a21ba2d6c5850e79165e4718d748ab314846ba453380be019425384090a66009c00d87cb18b2483a299c06500be45c227bc0950ce20a92061c06500c2030c6b88f5689e31984299444f8aea113a277c5dd110513b62a6812b21e513a633085c523b9117e09891a123f1116e335893888b315e4442444f8a3e35d221ec6e91a0910a68518ae506c2277a1fdc9cf06be2baa17cc35906b62742077c54d025643cc64586e305f212247ec83b501dd0be617c8c8a872319b41e5857f1b310b860858cfc85530f142a587190e661cd462f42958b02111a127c43d0d3d088636986d50a9623820e9c5d1042a13920e8d1571636147c58741c9a17629820dec7370e621aba0d0c9430c922dd20b3c1d309ee13b41fd416398d230ec6468c1482931c3428a8d8b0db61b8c05a40f98a8e15e422340b59f32463a03bc0f9016900ee01d87bb00ee05d410a804500be05343a0888d029101de0688077042a458c01d91b702933bbc8f34077842a00ec03b82f501a20c520a3c70b01e1050e34e8444821306ac08640f185ea0caa077ceb31e71036606984c11fed01fe2948a9c80ef011412185cd23cd01761f281a1005d016669682e11bf210fc71c403f8ce2041201dc7bb00760ffc022821500be01fc02c8dd122c630ac3598c9f23de0edc69a918b01a200fc195405980ba0f040a3805d00be085403a807f0e1601141fa8059076e462c093823d0be2185c92f807706560dd41508fdb1d1d021e28f852915450176022821501a21d0202cc70b042a3c0431182430ba6049a01fcb550f76085402f804500ba090c69a8109078217c42f78059007e0fd492f8075037a01dc6e88cfb054101de0eb83c1037a1c2c78084ef0656059c0cf898680bb016410a8045046e1d0202cceef1e5900fe10a804500be00fa01dc3ff008a016401d84e91c7900fe0818d350e8100ee06888330292085461586170bfa1874078814307ea034402c80ef08b6011492f805f078201748378d3519ca13bc03b8e171c7638c4715803f01b21fec80e803b1bfa0a54020403b8076) (ReplayFast.packedGroup 6 0x6246d4905b0db61b8c85245e78282136c2f38537118e1c2c4af86e3097e01bc1954943a14e0ccc4a1495f8df2146c0a08eef0eaa10d439d85630d5e2576339828b92ba0ccc52f828b14c1257648c828b1235185e38780be8bcf1bcc38583b5078e135441486e520e6481a26dc1410eaa1c2c36f861706e21a241df84db04a2179c27146898eaa36a421a82510bcf1cec4af44db828214dc37c851b0c2e0dc41b286e10b861b7c777821f118e1c2c38786e707460efc26d83f31606094435e86b3033219cc7a481df22261d2444a889b10861ddc05f85e70d1207249158571236102fe05f891c8c2f1b8436f81410eaa1c2c4ae84350e761abc30b832892bf1af435c495d82820f1c38583bf04a2050444286e10dbe1c2c194832b04b212040aa82ed1a9d256678284450a6e16724a1c95b0ea1231e3a984589187104c1b3407b8dbe162403d48bb8de6176c4304043878e103c0218446912700ec204481f892e12ac06548098ada16343738d288903066435942518d060fa424082510c45120634184808ff70f9426286208f4b05ec1964087810e1e923d7d16118091e965488523152905460a883268f0f2fbc6c247698cd6165a35bc6b708111d161f581570a0240b44424737881e098c16b47318c32185c206902d1e1e1aca18ec6e3063a14620ccc1990f161cdc39886b88e7300843fd46c3894e1284320c40d205a3dc21eac183064d075617a815b01f60c52072c4a707d614f420684050e7240b41ea87e902be3dc401686410982075405d80e50292412418e88788c2b04cc46345b58afe0f34271844307721a721e6c57f097a176c34e83cd088d166e2ea859a8b3f160436f858909c5166e36f85d30d3a138a2cbc29f11260a8229fc6df0c32146227dc7530cd24192149c70b063a0c7c30c829289df480c27144a18ea603a4256859f1cc90f563a9866909420f5429f43a1839610d21cbc68501950d0e341881c867720a419441e780520bfc8ce41b38aea1da20a0c70f23de050438684fb0c6a06cc29e83eb06762a740f384bb0c721e1c3d283b502ae20a40178879110a095c31b80c2867713ec31a833b03660504387853d07d6166c49184c712850cee0fc81b382821c3427d86350dce2b041f58193124614bc0d98a9d0976202c29b88a30ef62a3428789b70cc2161c79e88391152238c53d41b389f618d456081410e1e064c491852f07d6131c2b681b30666329c17a88211dde49bc16f86f9005609d47da81f30b0e230a0d9c4fb0c6a0504387819312460fac3868333194e208477788bb05ba047472d862323862adc12c803b08ca00267ee8f4b0011064e1f5870d02a6150c0698ffb1b1602c463c862282831c3c8f784fb0c6a050438581ff036613ec31a81410e1e064c54e85790a8e2aac0ff89230a4e1d5c38586e706760ccc65382f503f2208477789b701fa0d6c55b84b70b220d0c0c8846b23c6346433085970e89064e27d8635028207fc3858193036729ec0d6c2fd06da16d47ed419389f618d455584b3028207fc491852703f226dc1ad81930caa2b4a07ec0fd0359050638791ef09f618d4387895d036205043618ac11556248c1998ca71dde043c4718a7b072e2ada0a0c95d09f618d455584fb0c6a2b040a08a9d0a4606c438586e70b1a0e840d988cf14f50e86379870b0252046c44283a105fe095c06187af0c5218dc2588614874304a408d88850a9a176c0178f4307ca0ed43118443080a0e8423c8cef101106ce3da8a8d156e19840d941418a461bf42b884fb0c6a1c2c38786e7096625642598571022e133440b881f09de29ec17e836d065605047e6495d89f618d43878ac1136e2aac0f8892312ba2a741998f37194d2576291870f0ada12cc1998959994e0bd488b883b1f4d13be1ab82f309dd25565bf833313211ebe37c870b1cb618941e9867309f241ac6c246c38d8630cc29389908d8714bc291897e83fb047c0e5400f83fa003a27dc70f23de1ebc27d859b0e1a14f41f586c30af22c1c31c87a5076a055c017888511791b0e27d891d0d8606c438789438666329c37a82f503ee3bbc93782df11cb055c0a446c38f5e07e44d8459b82a6034c1f586df1ff6396c2cd859904b2032c2548075239918062c886fd1d6e207c6c286010d8513ee27d8ac8918f048401744fb89f62b12349c4b3032513ee55288e50dce26c4558856b096e16444718a7503220d6c2358693118d0d0e2c884b706520cb41b2814109f50b0638582c105860d0a484c301237923960fc87af8f5e2aea45dc2f50dea04b416e88bb117b095c72d47af8f5e2b22451c3eb0e16160425d853722a2106c82f858902b245623d7c8bd11ca3cd448e852f1dde3cdc08786f9152e15b4558858b11461eba478c56d0b1a342c451c8191145239638788e5194e0ccc48e48e583e222f234dc58d0dce1a6a469c56f0ada2efa140c7110e2a045c259874f102e3adc40f82811b0922f646988bc91c71c2c467c2fd119d234e17e8ac50e16233e1b68fe51fb51a6e451869b0bf122f656489b1117a2aec56386e714ea0d6c2b885f71d6e19dc9048ab0919b1c2c3128e5b07d21a2a462c5710e221c5437388c4919718348ce48c98b1a3242462c58d114622a434dc69b0d264032461c365192123061b880ca917f48cc2ba8a228a2f0bd477785171e1522f63298ac69177)))) (q (q (ReplayFast.packedGroup 6 0xde0a0804d01ca0dc403d803703d604e201bc0e503d600dc1f58159097614dc20d40378282039409d837100f606640268f950bfa061c76881970e2a216c11f859d098213146e98e5d1c163a741f88037019e2174749419781ca0dc40638141027601ec026818723461be437987550a3613743558943028a2574358407b9ef201ea09dc141043e01340728f9500f6065c1f581dd0812057c09d41978282087c03d804d01ca3e5438782510aaa065c0af840e84a303940f58141043e01ec11f80e5009a09ec28d825084f70dc406381872346087c7ca840f00a2258c09a88290e6203ec80942518282087c03d804d01ca0504385821f16060dc408786e70982076419582f10902250c2f98d291e3607241878a6081cb05040728213892e12ac109866b00a903960a0821f009a01ec07283eb03ba04ec00e815f1f6a10242d180bd1ee104ee856813b081107761f58537114612ec87f867d0835065e856813b081d03962ce81410df2087c03d870b04a21af435986730d0a032c0fa871512860a2a03dc70b104207dc13a91e3048222145dd81e680ab1d5435e86c7019501360a0804d093a050402686690eaa169435c86af05da1a0c06581ef0282087c5f48141009a19a42d287550d720bb4357868301960dc4777821f047e01ec385870f00aa0fac0ac91d503ba0c7419540ad8caa294202ac70b0aaa19041f2925d0e6e0f0c414819706620554017404d8282013402a80ad095a126413d80e4815b01540268eef02822fa4655836d05fa475c33582710d9612ac0f580ac80ab01340a084a700a909ee8eb868504f307bc065405584f201540a0804d1dde0fac0cc821302b23b5c2884279828201347778199042603143a081411dde01340cc8213018a09e411f870f00f601dc02a81eb10b613042628e251cba0ffc91182948427135424b870b103e1af4365825905a218942ea827a8333135425582e923ae19ac36581eb09b61b3c17f86c90b2d0156026807b02821c3c2aa83f70806125c26a83fd0332207c0ac842b23aa03043e08ed723aa095c77787550e16146418e853f0d9a188c05a86a50d521da411f8055038a216a0ccc2590d0a3dda072c1f9014101360cc814100f603940a0819908720e5c026821308090e5e3aa9229094207bc3418396887305040cc85b90e16094421c86b303de1af20ccc04d028201ec777850f229e0504777807b009a087c5f4850f16ae2c0c38586e70a360fac38884810bf222540cc85870a0240646c283650ce646dc31141998e220fac385825112ba1c2c31386230dbe0662287c21f047e1c3c03b8555098b167430b84c11d0e178472e44c192ee0ccc0d0448187260ccc1ae890c8727295c1ac8a3e809b050403d870b009a03941c9848122ca1904109c3e9042512063aa8251245210e60f7868501bd0e4e02685b9028201341f9870b04a20e4c39486270d0a037c1b88328872709640f780de809b050410f8be900990a4e05c80bd0b4501360268ef700f6057c02681410eaa087c05e80c71ffe187439d888d0405013603d870b009a0fac14990ff0a1e13043f4429380f601341f58b571dde146c1c982930c4d0e4e28d807b009a0fac0a0870b04a22d5c77781990dbe188c149c6730e220a2a0ccc70b063a2e8c35e8480809b0504385807b04a2431c5ab815f043e3bbc11f870f0df201dc2aa819907ca0fd41e884c5009a0a4c1c9832707f307640ad439386e21af44ae86b2852749743f981bd052600444bb84391cba382c1448e748333057c385840d205a19043f4888505da0e4c72d86231f560c6c0cc42959b9236d46df8dc705123dea0cbc5d50bcd028617e836d032d01ee03d80a101f2256425d859c814301ec0a080a1094e0ff41f88ed50b3a12ec20d40a1876a0f1c414807b1dde050410f823f01420fe414a84d384020dd438c86b2852b167463c861f05290fe61df9179076a0f1c41480c1052a16744b186df1e090a561f586950e8a362a050c07b0a6e151c2ce407b9dde050405084a7093a12ac26a807b223a03042698445088e0a54371873b09b6216c1fc81979fb632ac7f1819687f33bbc11f8447088a1b8c36f8d5902821c2c2f388bb00aa0fe431186a9037d179e12b80c31d92089a26dc0ad0406076412b901289a7050405084d5093a447406083b5078e0fc42698e5b04ae22ea269c3b5078e20a4050814109aa12ac24b8389110912e62978523122d0e26385838880f7050405084d5093a1bcc3aa870b07ee0ff488e80c100f6188c35286a90972134c39e44b9837e10d203dc141014212741fe840309aa12ac24b84a70dbe01ec21a873b097113561b8836f103d12e62ea86e102821c2c77780ad047e216c02a888507130ca4195825902aa353a056c2e923ae165c34280ad0649028677781410eaa1c2c10f823f09b6179c1b683710712028412882470d7a1ae439d84e300861b8c23a85da8713179c26d8eef0282087c11f86f30eaa1c2c1c4895f0282179c10f8eef047e136c1c4853706de0dc4379870b04a21a2435e80cb0db61b8c3598065065a49747e4438986e21bcc1da83c709aa10044309073085e12e435e83888bcf136c7778141043e08fc3aa870b0bce11840508251085603044b18445080a111c371873b0d5e497419449638e160ed41e388291176095c061822706623b240ef8fda92bf) (q (ReplayFast.packedGroup 6 0x173c36986d90dbe0f0424e924d0de21144207803b1212183a228c3df249a3fac33383f70a860f7c2e885cf093a3fac1e0814d02fa00bc7cf804b0883479422643cf81f604d402783ce88734114150442b90423bbc09085de828746ec27086df0ba2050a1fbc6e107ed106e1f68eca879f129427283cf10a90136194825b18560b9402644038796316c90843ff8cce074c61591d7047908668fe84e104320fde369834a8787177c2e7838e8773055c1a543978466049a1c9d1d7043e11047bc434b865a0cac0e99162863b458c6158cf900990bc60f0810c85db46640e98f3a851b13ec334828d08a101066998041081d0b461688bf50a4e25ba168c52d0a3e25ea14ac03b08150a36339894485030d7c08b847084f716342b68c9084a316341404213896616342b686fb0dce0bcc2d88839107621b43cb85ff19ed079e1da883283bb0bf423d8bbc83af402c55d41bd8a522a620cbc8d31575050601680210481010e0ef8326803711cc255801a806f00dc0a08043195633ec0c4836d042506261b68fdb03e2048e7f1832681cb15dc5df40438312010c0a084a7043e03940918eef03fe065a0c4c14104f6048e021803703fe0622067cc3718ca1d3c607404383ba0d9409180430ce605043aa80370e1e135410f81bd03ee208477791e3048200b40eb86f903ce0b6436880cf1e6e116c1688251154a247455d85271191094638786e70c6209443f782f1247a29da067c21f0eaa155406784050c82211417687ca83af0bd401b870f0dce0a3455d874d112a075c79b880b13622c0c9158a4c83af1c3c3a688971576075c5ff8a9722962ac2146c6e70c6245241288a77149e2acc37c8359113d0a162608e24842709ec0c441dd828209ec0dec0370246062630b863102f32994199891e824707741b8836f06ca048c0778043006e050426a821f111e01ec23e84790c86062437c8b0302f206f40f88bd283bb05040218123006e0d2c7d58f7901de01ec0f886730dce07b435e847903120b4458185f9112a0774552869721c22aba0eed1490d2e084a091c043006e05040ee81f710423bbc17a8123069209ec1b2836f06e2135444780bd08fa11e410f86f9021e08a4339875504820c740168749112a225c3c88aa5050a19a41e880d108110a1635c839705a6165454d8b95051a2c4213dcf7905290776021803702820a141b7837109aa223c05e847d08fe11e47fd821f00f607c410f875507260774334827a87270944563865914990a1602181410eaa00dc7bc81f100f60d2c04381ed07263eac17686bd0d4e11e40ee8251158e425432c8af516222ca41428b2284a318c43318a4e83bb021c0ee8251072f158c3e88bd287271a9424e89f71606094604386e703ba17e41288ecb1575010e021814109aa416218ec6312292084c6468a98861f0f9c32042f1a292418c10941dd8c6245241098809153106f637c86e70bf222540bc90190e9206f484d824c837b402c80c41798dce18c48a4889f1565010e0a091d70eaa00dc0bc86af037a1acc328872d0e7619a414a81dd03e20bc4021830f0c2e18c48a4856f15110c3e03d86e70c2e1c548a4902f0425010e0f882ed0a6e1c3425d8b070c82010c1da83e7106620a435e8f3f1cc10bc601b814123ae05e43aa829503ba07c435786690ca20bc403d86e70c2e18c42fb8a89149e2b3453b864f15650bc65e691c4852b2084777813b23c61c34145cd39064d077614581410eaa05e435786b30ca2475c03d814105da0b9401b870f0dce080c0ec832704b6007c014802d1ee204d443481dd0c2e13048a490070fdd0a2e01b81410eaa05e435786690d660b448eb82e50ca206f40f6888f05160a540fb88211dde03bc8f18ee1064d0a5603d827b0a9a0a52168cbd30c622054544429580f6167437387150bf220e411f8d0d03922ecc8178aa084f727dc13d428b8a860f9c0a98f45205a052213dc6e70e2a0944817912e84a32a94109c631154d075e0a586310333142c48e417982820134172881f03d6050424e91d71606050401b804d05ca207c24e81ed05da120c8eb870f03b20c9c8f1825b104205e400f8029005a01ec0cc8f71026a21a42b181d703bb146c25c80112292262a0ebc6e71992452430b419981620c9c12d801f005204d427183fd086905e6193825b003e00b49308f7110d2448a026c755028a1ac201bc141006e1c2c1b68f79216100de0268141006e07b4109404d828200dc026836f06e2223c341905880f70e4c1ae8357148101360a0804d006e3eac0f686bc809b050401b86830e160fa431191b702f2155a01bc0370282129c0a08037009a01ec10f819783f2033a03dc141006e129c01b81ef028200dc03d80e589a6231a03dc141006e03940fc807a81cb1d5427d873f0d061af203dc70b0282087c09d804d006e061c2bc86f30a8e231c02182011e12441409a88290c82404c06084bf0c4100de0268141006e01ec0cc819723ae03943654199843e065e0d180ce80f700dc7ed81d70282013401b87210eaa13d41578fda806f00dc0a0849d00f504ee17a882123c60ca2072c3711ef101ee0a080370cd201343aa821f0d721abc176868300aa01ec0f580cf82720b7c41081f7048101ee33487550d5e1a0c35c82ed00aa0dc410f857f00f63eec22a407b8de61c2c02884d90772481c414878b0651) (ReplayFast.packedGroup 6 0xfd405d80bd249500d63878037000607a413c81670aaa021c09383c9076e20a42e6870b0de2105c01a88ca80bb1c2c8e191ed00ca404a01ac70b006e1734378812707920edc12b800303d209e438781670aaa021c20b802f01fe3bbc01b800303d209e438781670aaa103438585cd0de2049c1e483b704ae021c20b8861005e041c07f805d0069059e001803703d209e4043812707920edc41483a31fd6173438586f102ce0fd42558f011ace139490988210ce6095c328872d005e21840858b5709620b0a0b3c0370006049c1e483b71052059c3858d670b9a18941f491ed1ff1059e01b812707920edc2e6870b0de2095c017814d08f600dc09383c9076e095c00181e904f21674017814d02ba17f41f9816705b219bc01b85cd0de2049c1e483b7005e21847f5814d016205fc0f8858485b300dc09383c9076e095c16c839704790b6601b812707920edc01786f10b9a000c0f48279105216740ae85fd029a059c430810b09623c043398feb16ae0e8c27288210ca20b0e1a986e700f617e444188950f0d049e01b800303d209e42e6870b0e1e124c0938555081e0ac60228f71007632ec3124127800600dc093829b8b9a124c38580730076359c31283e907ca47b419d4127806e1734270800303d21c2c20483e9024e189446691ed05860512093c1e9081200dc2e684e10cde124c1f28257024e217c39686f1000609e43fd80370b9a1384337825900060c6c10242798b9a1c2c1f58d6704ae035c40184771f69035e4498492806b1674008828512ee392c71f8dd31d4600d406b87bc84971bc4270872d0e760e8210fc509016108160a281fb05dd07f62e6870b03a6030c23e8d6683d300dc0d280031fd603aa0d2c46f08e63c02075c0eb095d0676253821e82fb29bc1ac8a44800700dc333800301c2129c246817d08fe11f40ff86c30de21f6423c819d1ee213142de86ac833b199c3ec84a7003a0f248168501081215440c5417d8cce1d4c83b827880d312ec29a87a280ab00540f283f6809b230c060401b8a6e07a42894003806e199c00d91bb0856000a00dc70f006e006c0018667091a07dc777882104660c7402680550aaa01a40aac80310aa1382034c755005603ec01984d5064d015641081f70cce0e5c04583b71b010136410823303ee12341a086670e1a0d24228804d1ee2177c40184d507c61022001c0370cce1bc40be815500060f148f091bb0dbe1b6436981fd23f1000e0be803700063f6c0d181a50f1d000e3aa8155006e199c378800323ae087c174878f1f8208e474784d5092e00ac15091a30535000e387819d0696155426e815510be370c665800280670b64320400382aa217c01b848d0eaa067400d870f0006199c02a83c900d23ffc40183ff040a167426082851cea39a47058dd30562092c019816b100d0d2e01b801b033a05541a5870d0cce1d5483880370682006c26a866709b601320cec1f102f905560be801b0e1e00dc33384a5078a0f840438667094a0f1428084e50ba21b4c36c83c906821bc43aa848d0a1e022c2aa8f7102aa125c357847d0c8105563aa859d0d2241c426a833102aa1af435881c510a618ec6ff8e7d033a292a1f0c6670a0213940ab83f682fb05f401b83c5003601520bec17d00361c3c01b866709e602f424b853f06961554320875507c20b621a5c497017a0f9c320870d0cce1d5410f8f410d5e217c7aa818b08f20d2c26284fd0a1514fe24b80bd006e0d0433386f10e1e1294272850107920edc36f86d90da63dc42888555081a1d5416cc2d90d5d14460ab82ca89e705f427985110a7e0e4c42f83f88a7f0e4c00d817d0e1e13cc2aa8511006e12347aa82530696190436984d51b020f241ff83268a2300dc33384e50da643b400d83410eaa41c426a804c8a1f096c61590b68a171bc4776860f10061022280c667094a43b440144fb82ae0cc2279c03700361234386817d0696056410144dd883e2a542978914883f14a4892434b8682199c1a54413878a15340a141e983d244ca192c5d104b600520c4c543244105f600d803700aa0f1438a870f006e000c33387550de205f436885ac82a30dc40a8417d803600dc02a83c90cce022c70183ff03120e4c11e8341091a1d5438780030de20d2c194836509aa0dbc40e8f410d5e11e41928eed0826107c0be8d8c864b27dc3338d1f0dce20642838aff00f617e2045c3f7029a215202ac393091a1d541a086670de213846cd86df0db21b4c2e883f721ae013426a836f103a1abc23e8408803700dc3338d3f1e4a0edc00d883f0e1e00dc001801b21b216142c986671a7e1234045805506e2481a00dc0370036199c2c9848d03d6015200dc0370b9a12b43338d3f0b261c3c0018341091a0154660837109ba199c8eb821f05d23f0400d8325054113763338d3f07923c94385823d09b7074c19444d39722148c5c944c58e56104c62c44ad8e161a1412c862489570fd401d8d6685e30bc443044a1829a0cb401d847b882e03fc0c2445b960214a457f4455a04628220b3c38507de059c20c400387be173c369924d1fd60d0433380030bbe114677780fb0695000e22883df0da61b6436f83c1093a49347f583410de20b2c22d8455081e1014131800288ab11542aa445b8cce0e4427983ce88ab0f7c2e786d30db21b7c37881570a06183c7cf445187be))) (q (ReplayFast.packedGroup 6 0x5ec0be8803043e0c9c1b282d9021e3bba16cc6f9042618cc48f8abd153223c4553421384262a7210fc0fb1ddd05f60bd8555081e102c3ef846f0b9e48dc075417b847608cc17a870d065a055c1e1872d02a901660018127006e004c11d8233046e0bd400e817b174e213c2e783b7246e0db4193834d02ee220402c840e82f7004c01b812702f60edc1cb417b806a049c0098e530df200dc11d823705ea000c0bd836500aa194410f831502fa043c1098633157a3274553421395823234555417b806a049c0098e53003a0c9c69c8eee82cf09b4319817880971be43198abd154e09ec34d40138096049c00e803702ce0db4009817b1f8208e41db834a82f70bf401b80130cde3f0411c84e104aa221c36983308027217c17e8013065e03144404167800600d4129804b024e0074161803702f60e8c1e483b7078217bc2f888290f86084c386816706ca08148df878c82cf1c34093801d000600d401b816709f61e32109d1c5042609ec319826d94d20ccc491421385861b9c2fd88830ec612cc1368633154d059e387885f06520cbc38680b9018e12bc0b3417b8096049c001803505861c3c01b817b06ca08143378fc10472138412a815505b20fda102c253040a194c0f4417b8096049c00e8003006e005419384e1246e19bc18e885f018a01640ad840f0a061022025c01d000600d401b817b06ca1c441b6804b07920edc1e088291e76094c3e1821f04f618cc5608a69153a29ec1098aaa84f729941ab8a7684a7094c569421f85861b9c2fc8285112a18cc10f8abd04f62a9a025c17b006a0db4093803700960866337808b8472015604584e08097000c01a812700960c6c2a18380809700d40bd8127003a00dc336923704320154045815300960dbc190c805088210220bdc127003a00dc0bd83c9076e0f042f785f110522ef4190833b1f820d2e44383268677422c6554321806a000c01b831b23121e3218dcb0500f60a143198abd15322024553428595822a744048aaa84e7032402c882e82f7049c00e8035006e00548c3832709c219bc7aa817b0fbd049e410812684db2b045348923153a359455542538c662b32093c003006a00dc00e82c3024e089c1e483b71052094c1b6801d024e000c01a80370586089c1db83c91052094c1b2924d0e1e09b43378fc1242605541fb80fb02ae15542ce82850b3a13046e992231cb909b6582820484a700dc0018035249a1c3c00a832909ca484c3868555063a02ec064805904a61902113c037000600d424984a5002a1944337836506da0816373807b0bf2225438887490c1618cc6448acc824f007401b8003006a0b0c09383a307920edc0c2882909ca484c79d8651040a0d941b686e700f617e42fd88950ec6087c6ba8a4715521f8c553421f952a418c5484205806a000c01b83b7079220a40c284e524260c9c0a68803044e0814139831c840b44b40a24127803a00dc01a84930dc21b4c2e78f3b0f4a1f7a00ec035024e08548b1801d006e1c3c10f83b7040a0e5c01a8127042a458c3878037003a087c10283c90be20f0412d80bb19f233ec11e81f11949087e01a8127042a096c064916319f20074387840f0812087c17a826d24ae059a136c03704760bd401a919904a600ac0a28154843f00d401b86f104aa468c129870d043e140c16581450e8d095601580211eaa19bc0aa413d84b60afc14f41279042049c01b803519f61bc409e916306420c6c00f80290ba23f040e9826d0e5a1b942588cab074600dc0018035249a2c1416191c50902220a09ec127006e000c01a801d0e1e04f410281d304aa3f0418ec14501d20bba102c3c9076e20a412d8803019246e40b3c555091504f620784090926155428191b6824f208401b8003006a493467d86f1024e458c190831b063e007c0148fc103a609b4582872d074604f41658543096232ac37c82c300f6220c54a8a910d362a72093c03702ce1294337812682cf00dc01a83c9030a059a093c037024e129200ec003006a00dc00e83c100b2096c2e88215003a000c01a83fd027a00dc1e483c119f6139490988210e66309c1028dff06fa458c18f8029215a00444864205857e03b4177413d806e00d41e48185104204f40b341858bd6022a0b3c03709ca484c093413da2c60c7c014818503e204f2093c73300060df415f8204803b120c01a8003006e1c3c093821504b602ec06484af0cda48dc2e783f7003a059c16cc1572245059e01b85cf0bbe215411c803519f6000c655816685870b0c3198abd0ada2a62161cac10ada2a720b3d1c500f6059c2b689550c662af20b3c16703d218cc3298acc83d33ac452941678dce17e4664887512aa3fd455e401d806e19b401a923707ee173c3a3808b23321f7c00e806e824f493424985d104b6016605d80c9095d00d600180370e1617340f48035078a124c09382b1081e146c01b800303d200d409388e70e5a17341e2849304f21c2c378840907d20f9402c862500ba1b8c180824a80b300dc2e68035078a07a420483e511ce1cb412b88bb003a000c093827907f200dc2e68035078a124c0f4840907ca239c396825711760074025870b049612c411d800304f23fac21383d3024e02c41b2816700b20a6e1998a5882cf25dc48b86fd09f21d9c44d874a824f0f1414d854d081d00d60018037024e0f240b380351ee2) (q (ReplayFast.packedGroup 6 0x199c20941758b522c342b38b2082cf0eec91b4155a2c6232a09eccfb0279042e14a8d66820f03fc09b40858a36102a03fc107065501be3af865d0f5501760d989d70ae22d8202ac6e1059500de01b8c7f0cae2f92026c30706ba0fea022cae706b20d845a481a313c100de329865d17c500d61ae835706be2bdc0d189ca803b29c4605852f12e1004e5ac8a67082a2de2007c35d06ae0fec0d18afa800700dc009800f003a000c41683c50a8e25f40be80850dc612f43ef803b106a0cb2001c0370006004c007801d006a1734022872d009a0bd465e84bd0416017445d404d806e000c0078013003a00d4022866f0e5a20b41e2897d21f61b8c83f8054808b239c01b40358b9a15e428683c512fa04a437180350bb500762bc923f006d003e026801d006e011400782f51e161cb42f6838e808b013403f801d808a000c085801d00de059c0aa863315662a9c25a85670b2210ec870415595562adc5678c290b2218048b3881702c2083a03fc04d0e1a003c17a803700fe08cc11d83b902a901fe410800e809b003c17a8013000600dc3858175009a1cb465e807f00aa06042f8818507ca466a0c2c2590b9a3c0406b84950d15060637890fb062e1efc70e417b9b4a24645508a830ae61562026c037001e363c2e684e1076e1c2c2558feb242a20fc699842d009a08cc2e6870b05ea1bc43ed4175806e1c2c00782f50026000c4108233047605d439687330e7632f418a884f07323c046b38477059a1a2c0d281810b8105d600780370b9a208411d82330e16004c270855102aa12ac08c925880ff1c2c1f582791e02359c24a90d4801f000c0078227008a01fa0b3c2530cee182a037ca990c662a72032cc890c161d2202ec25700ab173438586f11ace18941f4805c801f015401b800f008a000c38585cd056217c439680130de201bc207840b07d61c2c0f7806502ce12a2037c037001e19bc001870b00aa173402282b110be17c4009853d03de08042df806f08120fa4065816784b20dbc193410b80222a4429389148023147c2968916801f1c543858055006e34fc02986f1076e20a42e68003001e059c40184ab1fd6004c00886db082e10b41f980c103f2359c18f813905e1004601b8d3f076e20a41d18feb0b9a1c2c00986f110c2042c07f860d020e096419581db09521774008840d122a244c48c891707a61be42b985911e39059e69f83b700a620a42e68034801f01540098551006e34fc1db80531052173438586f1001e1e3438a84a0801f34fc1db805310521734385823d03a6030c0fe800f0651042e2e6870b0de20fac05a82571acd040e08090ac80ab011401b90fb0746363c336873b0e5a19442e692130e16004c00186f104120edc4308829096200d440180b51c3a1834085810704b2444c1a980b100aa146c0ed84a9156a3b9c23b405580f647144fc8882809729fc2bb89a8808b07fc00940358e16095c06188cd059e0ca2009c03700960f1401a820d047608cc2ed8f390f76004a01ac013020600ec0258003006a00dc022801d05b2081429785271545011601d8045078a1bc42a68055043202147a6873b21ae14340a1c1750b41040e0018035044e00dc02583c502fa153403f404b8286004c3dd804b1dde00dc00180350096050c009803b02f6043c0ba832706ca084c3198abd15323234553404b800600d4113804b00ff0ccc00e404b806a00dc0098143008a000c0b383b7105217c417685ef078200ec12987c300960db47ed833b064e040c3c6404b844e01fc161804b14f60d5c1424167800600d400981430076011403f8037043201547aa908b0cda20a479d8cab0635050e4108003006a050c01b83c9249a01fc1618167030a06f490986f90636089c0d182370c662af45538a4f06ba1a6a11bcac1153a2b3c5558251136d089e532863314d106f60018035006e050c1db83c91052004c1fa82c302a6466479d895105da3d5c7e0821d06ca19442c38cab0dce01ec3889018828700dc24986e11e1600dc252866f0926174400180350586004c1138cb10639004e0018035006e1bc4009851b00fe0f140428f4d081e102c237817d02860bd4139882682870f140be81430fbe00b412a4143878a2c1c25d863d0e7616044708143079e0fda0bec493094a1b7c45c407f80fe18cc0de8abc80ff01fc560401382fa3bbc0be8037002600d41e2820d046e08cc11d85db1e7209cc1888f37064a000c01a825305160d941b686e7066218cc55e8aa714ee23144d94331959e29ec529877b06b21f8a192c03702fa004c01a83c5041a08cc11d812102aa33e418ed163028909ce29b863d1e9a04841e1420d892608342e785d10c29087e337878c82fb05f401b8003006a004c1e2821f05b20c441398205806e00d400183c505b20c4400e8205063a0db41998b53009629a218ed13f002a10d439d84e0840b000c01a801d006e013c02c84e10cde217c09a81a305160d94102829b066615bc5304273842a0954139825a862348dc02c839085b30f14378870d0a6e2c1c25d863d1e9a1cec2c08311079e0b2a10fc3c50a9a08641c08f550fbd05f601b803500260f1424984a50dbe1cec2218435247e153402c4127818a02e417740598da61b8436c86df0de20b2c07d815b018a0794192401d923e18cc491401380b2000c01a8127006e004c119801d0e1e) (ReplayFast.packedGroup 6 0x1d263a4852f0a4624ba3a4c9330a4e2c6a25cc4b91546149c48d47458aca26b239fc5650ade2a0a2dfc5bf0ad615d45494737810e2b0c556851d153d0c6e42a831a8c2b292c5248a4720ea2902227c97512d2113c48145598c2a2c2432e8b3a88c311842ac47098ae216a2099c13303b51b2636487088e633dd432a8f80856715ac159448ba2fa122a394c6e90f891c7e61d8c150e9e31a2327c64f17d91c6661f8c1b0a3a31ba38ac5251e791856332865f17d9144e01782b901f6144a1a7c13311661852036c71710ea20644218d11193230f45f1806d182d010e021834e8e2322b445786fe88971bf437d8c36807300e4225453f8d3e104624184108a3f14fc22544d389a6147c2948b9e8e13319c32f8b28875b31ec5f08c7718ae40fc1d646cf8cd212741df88da8b4f0fa42d346cd876a1852313c6271676196c59946cb88fa41c2364c6630cb62cb205cc53d1a29026e446809b017206ba342c6c70ada204463686848d8f30647e746c386a61022359d22f053d18d631a84d88d57267c4cd88ad132d1aa633192688d4f15b447f44398bb610e2352c5c50d211a6e637858d187d1a5638f865d0cc22652348c6e9203d1a2e639858d18851a268bb80168d0b19e463546839daa101a33fc0cb09520fa420646759e0615d42b389028caf108475441078bb6041a14ac3e50f7e0a54314464f874e3082319c7791bed189e32f866318f9188e1b0835911f5094e129877b086e415214ec60505390b6616c822f046a0b0a182c9130cca469217cc2f9060a27d2307c60f0e09179e17a86f5020e17ac2f344278ef6109c38240c98e12221431640bd819202f4177461f9c0e22dc017461d8caa194c564461988861cec24342fb85f6248202cc5cd00b1183e23c8d1105e118367ae8cf906f9182e2e68cbd0e5a138217dc91b1226248c657891883a70bec0e944538afe114a300ca471f2629121ffc35b07fd04de0158021026d11ee23d85f2840702ec06282028bff0d6c49445f1852243f21b3c36706f90f6633b83d8819b450c06645ed8dc2174c2ea81d2819b30cc2c880cc8bd73c2c18a804f1dbd179e30c832c8bc721544148d46841b08345e7856517a917862f089db0ace275a2f0c5750ad62d7a2dfc9ad0ace26a2208c84310ae350c208913c8b7328bc0c88c548b5b26bc2b58aae8b3f167c84e45a98dfa148c382446b88d615b42ba8a268b2f15341e284870dbe11122cac5e30d7e133a2b9c529236515a625d83b08abb08a466c42ad855a103a2accc470ad6288a2abc66d0aa23fac1e0855f093604148f28ffd080d0f3691683cd242114fe8f284068a17200c04b45038cb2195c49545018ae215d44b544f98ad6260a27ac9050a46240222fcf6f01810ef6563865b15a504c6098845f077a1202279c6571485047e097811f10a900c66a88849006104c643f8131107a117a278c6fb1c2511be2378a2c82db1f940b6897084cb19d413243f78aea0fda160c2bf0581137639084f489b314a427841a586b20692081c4d90205030e2ea80c282cf173c0b344db897a19fa26ac6ed20f9069e0d38242856b1bd415a44c585ea49ba247c2bf091d12be2bb9246894315a42ae449785a247d224ac65b1a61120641f82d888ab11542948523140911ee23d835b0fc111ee4f58359138111e623c836106b227c223ccaf906b6273223bca0f248a285a239c4730a3e14b44a74473929a149c5c8446f800627fc2768a0e80a31efc02883d0887310e44be446d8dea12ec6898639024221e2235cc090ae2283a230c5650ae22872228cc4b18023022220c67710c6225447786a0887719cc6844253a192094c2bb8bd688730f1c1da86150bb63c12176cb6506ae2e62073c40b080a039c7b84185830a0bb2170c73b0e5a1b9407f82e0886b0d5c19989288867070414e400f8346003a215c7271fad003e0078b4d06b22baa213c42713e60d644e7442786b60d8457d441392f230b2201c58707f50ffe25b859108d50fee29b846087f30f9c20243f78ae623f21fac80d17f214b44bf425584aa26ec1ac89d287c3457c53043d38cda100a1e7c3cf0ada15d451243cf980e15c450643c38786275c2b989d4878715d42bb8b5087230e44507857313fd0e462ba8577178106ce0d983908777440c82882cd06a50ee608b9244874326c42bb8a868733194c3f643979792195c6204391978615dc508435388e61a2a1a5c53717110cee1e28d9a86630f1c0278446864b1534271854d08da1a7216bc5290a462fda142c49d249a0f041ef87cb201e173c16b40e5850a039218ed0570f5d035606a858b185d0c6e4018d8081cb039450543198632272c1ad8af686330d841ac89ee862f0d7c1ae89a08433269c32b89b48427084c10c42f1830a29d2176c9a506c2290216ccf0b063204b417d42c385f60bac18a42b1902a2a142b889a6850b15d42b989fc85033c2c18a827524d909e62968a0884e72e7c293895284ab0d841ad8ad884a74324513425196262c4432c8c10809727e4025423d8cb22a2a11bd233117e3012113c9a30aee296210cc9a106be28fa020c85b0081084e1ae8361134508362b4856f1891082e21c829e840b00d402241fd81ba0a820edc6f30865074e30a8314837b15d4140404d87f601341b089e4836715d42b98a00834b0d841ae89d2830b0d6c1ac89a08303))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c04b86df0db21b4c1018604817b1b9c158826a814301341e2854d02f901360268d8f0b9a484c79280e90289013604e804d01421c3c13c807713ee20840018127003a02f40ec845d02aa0b4c20e835b0c9905560a282031dfa0a9414f80dd031e1b5c5ce40bd8e1e01dc38689f70dce116c3e890b102a9028604e804d0142021c8c38f451ba1028604e804d028a0954043404d813a27dc410804d0b9a363c909865101420694279404d817a02744108003024e347443d876f0ff2201c0c1804d05a615440ecc2fd195633ec7b0870d008501360018821013a02f4093804d0cde1bc4152829f19f60df419381bf0e5603740ec88ea8307299c1af8a39144e28cc3ba89fe809b347443a885713ee2c1406a8807195601343df825d0146081205ec09d13ee208400180bd0b9a363c38592130ca242c414440bd813a049c4fb882100061b9c13b82d3017a1be438b88750ff21cf42fc40bd995633ec00a8327029a02f4138850a817b0af405e818284ef027409389f71042000c373814503f6048c37c871710ea09ac152820b19821f04251426b960a06942fc425582a63d144a891b70602200c24341278cce1d5412a409d9042027428d812706de09ac1e2882d1e9a25f487d86d50dbe1b8c25f81ff026a007c12d921684d7049c1ba812706da09ac337829f1fa617443f1809684d7208404e851b024e07fc23e836d06ca069458286e700961c4c8e285f90a5a22544918c8903673eb45334127813a146c13583c506763d344be86d50dbe1b8c04b81b3017a049c06f82bf03fe485a0d9c1b304d709ac13b85cd24263c94074c0e905820bba13bc82704d709ac0ff82770cde0b9c171812303de140c15186b31982007c375c487027a0052281c7c10dae09f4014832e883b4714296841d12451176037852d1246194c32e896084ef208404e86eb04d607fc13b845c883b1d7c406841c88bb1f4458286e7009605568e285f70a5a1d0c281409d90421bc404e83c50af2151c91f882d1e9a25f487d86d50dbe1b8c25f845d03fe04d400f815488bb02741e2897d0dbe025c19d845d017a049c06f82bf227d117604e81b3878a25f436f8145090d027622e8375013a208422e82e905a6000c0d987f9100e1cf64f18551886e1bba0d9c09d0cde363c091409d8eae2084001809d0aa214f40d986671b361cf41d1856302d106ce04e853d0aa21174410800305a606cc58286f90fd6069438242559c0643b437086d30a1e0ca204ec45d05a62084001809d06da069423e8b050366469204ec45d013a208400181ff04aa2c1440a827785fa32ac13b87f300520c9c0ec832e84ab199c70180e11d9a095222ec6f108ba154440e866f10120a7c8d6882f06de0892417c0c103de16f410088ea904f05146c7445d8eae20743378809053e0a94425841708ba1f8c0df80970ba23f4a40ec7971042000c582826b06da20560d288068f5f440c3d7820919763dc2408c9fb033d203633b875e90131d5c81b4391837e2ad2007ccd1001d06ce1c8843703651fee39082fd06da42c43f586d31a8d1fae17e836d19561fcc02140d581aa0a260d291a481ab1fec06a4255827239dc72f8e0d1c4e0a2471041a584aa06941af87ea900f012c8d2447585fe11d2402c7c124263f047e980148ff72ba432c8fac8fdf12ec29d870d02a644ca39ec6f109ca1b6439e40d595d20ccc06a4035a35a0302007c1a3006a003a3f6c36d1fa51dee3e08fd30651083637386f91a01033637c86e71a0208340669016841b1dec33c820c883f107c8e247e986da048e6558fdb19f6048a227cb6516ba44545b04169a38a347443a88191b4a13440b4844e8fcb01ec8d247e3852e0a923edc07b11e62962132ca6114b601ec709404587920edc4264035808a0d5c1ae8af3006a2be41328aee808b299c03887db04ca011238ec581012e047c38e47e18cde174442a8091238d1f6e56d8359167901c60388ae28fb30e8c6cd46eb8a3611f2279c003234911f679286670eaa129c24690770d5e1a3c253847d03fe19021f6c6eb13b108f64eb88a9167d086610c823d09e6294211ec3ed04791f463e2852d0fa20d7c1ae89c08fa32b741b089d68f8b1f141af835d11ed1f16493836111f11f0e4e3835d13b91ef61b087bc8f7f299c1af90c114cd1ef61af8ae2854f1acc15380bb04f91ebe1dd90fe8a072484486891f12460b1448840d58a0624da066c0d50cf20332274c91309d2247a3d5cbfd203114962928b368f4b07fc4fb461da28a36421dec61d07790ab613182ac881b201420647a38aee1a423cac6f50fe11d263a487948f2f199c3ec418b84c6062c15047918a762e223c7c4b9124a2ab42928ac28f1b2f8462b841518f5156e2ad8d908f17291c9228a448c6b29ec5378a7514e618d4536464d80061d345378a7714e6219429488771fe9158641588570bf219342b047518a5e469a39fc73f0ea1193619f864c8f0f14b44a94769946231a462b8c150f52265a13cd2710a5e09e23b3c9b1135e26a426c89a689e32b3c56084f115391d3e5498e13155d09ce3a782728ebf1b9c43347538cbe196c5264709957626c43848aa48e9b29ec5398a7914ee099453644f589ea14bc3a644e9874e13a2033c0671e1608bc0e9474f8a5e148c4a7474d8a4e28523a5cc31181114766218c730a3a307a18dc2330635) (q (ReplayFast.packedGroup 6 0x43720aac0031556006c27840b38dce46942fc852f10c622540dc892281430ac453089af150a2af40aa8ac08133191c31d8f79058e02cc05081ed03f6207c04c9091003e3a3a0dcc8a1113a06e448f401b82a61c3432184bb07c612243c4801b230e3d1412d4037806e004c00386e71042000c15881dd1606469412385290a463bc4132827b148e108c55342659532108c52242478dce3bc413541dd8562000c12382770e2609e42918a5d04ca0db40ee4265800609dc291800304ca297413dc6430976054c1f184890fde0dc44344265848e099213cc1c90d4a2df213bc247234900de00980070dce208400182b1006e46942f9879304d614bc487890d0846247a135c1c919322af212ac3330d29094e02081e4837319e486e8f9b1fa2235c3af41558dce17e443185fb0ec2437421e8155087e06e2127ceb5064908f61168f6c813b0ccc04e410380061be468e80e910f60db40a2844914cd004e0ff801281d30f0c373871710ea08f423180e88027001c12780030eae1b9c37c801306662f7c48988f512460d7c2bb85f908823eb2009c8210df2093c003861700061d5c37380dd04a609544a4893f11f215dc533844110ae17e4009810284ab037437c827114d2296468e887510f6299c42b876f0b8e019485042539042001c30b824f01ba000c034890f238a14b45348a590a66201a127c2551042001c12782530fd60692129c0030c2e00dc12782530af21d5c2538547104a080413b826b0666247c486891311ea171411687a284ef151c7ea84a70b4e1902135c26b121e09c62938a5c84d7089c8d242538df247140088253100d004600891c4849f000c034824e84ab191c31d8f7904020db404c801f1fa5093e8e286f90c2e00dc12787d104a71f14276829a849f4714403852d0a360fdc253824f07d60804320424f8dce13a2034c5470af21c3445580690c72287c1da8135005203ec28987890b32037a123c6630cc22b6a110c7fd0f91079611680831c0101c6579807083ab07940ea42098baa11d2103c6672481076625e84de831f0884154418387960c420bec3010711006e25d801a80f3197403c417b86be1f520a7c14f0c85055631884d480c3196c03041278a421a4a08fc04905ed046e17f8746801b487c0064037806e198433190ca820723e41ad893c80df01bc5ac40e993aa22a459e40dd8cc21d92066c35f06ae269205ec4b7094102ce7bc8efd01ba1ff2050c36d1ef102761af835711f5026e5548f931535025e55f8a8b09b22a6a00ac015238d01be5bf84d916c9019633b824e8027299c655825d0592004c438404d8de612ec38681530c86122416583e31051011659489351392149458e403d94c60d745264037a4d61aa470a40358de212ec29d8153078a015430c401580920a9a007c8050d65001e4108007001e173487d82091b1e484c0d1873b0e5a0edc38585cd0de207c4430882902060b8404d9112801f001c00a83c50e3a001c0fc8015078a3d6c09284b9002a001c0fc833b1042000c39f800e80471b7c08f91f8802b00541ba803d002a0db41b7866f044a0a7a00ac007007a19bc01a8045002a0ba416980231042000c38786e716ae00dc0a5801d0cf247141cc852d0a521a8405989531306263c2b08862806f00f400a82e9000e19bc01a8b57008a0b4c41080031a3a21d443d88190ede12941d18065006e1be4382804d09a235d41858a67086e2dc2032c015007a19bc0018821000e008c01a84a5076e0f241d18d1d10ea20645ab82e30de21c348d680c1238a132c2588829040e0ca201ac6f1006a15f2022c02303b10056003803d0cde0a7c41082a501221c3c0fc8cfb0046000c02286f900ee1c5c43a8819238a005404b83a302f50116022866f09ca1c3437084fb0fc10116138884d008a173c04b403d80ca0dd401e4065807a0b4c01180071042000c0938b0503f2068c5ab800f00f6107201ec00703f2008c0d8882100061c3c032855500ee00f45ab800e807b199c3aa848d1b3643b42878e7f1cd6397c7ff803d1c19019600381f900462084001806516ae107c007cb050dce34740078fc480cb199c3aa8e031b361ae41fe83f11dae3fba026c6c70d420bb201bc72500de00dc6ba83970c36194c5e3402383e2001e410870f013a01341b680070b9a3c9487d8d8f078a484c32889f7034a13cc28d80230f5e01da011c09d000e43ec1e289f71b1e1944026836d1042173490981a509e63c94043815322060fac8ff8f56800f001c1e28d691042001c026836d01420cec1b2809d017a225441086f905f6019401140a1800e0cec026837106da0d9404e88210fde02843378b05034a0ac406640a1878a165c243812902362152003c04d06ea03a40268007013a052c1b783710142007433c86f913ee0db41b288210dce11748e285290d8a3402003c007013a03a437880870e1a054c24980558dbe1b6402a4007800e19bc3f14007809a0274074836f06e202841b6800308b6091c699800706a903a6026809d06de0dc405089f706da208400186e71a3a21d442b826b0cde0a7c12e87f9100e1bbc4f180a304f502863338755103e1ae2026c04d078a028428d817c81ab05cc05840a180062084050804d078a0cec04e870f1a3a21d407482d304a635a43fd80d481d301341e290fb03b2013419d83c5013a208437880bd0cde) (ReplayFast.packedGroup 6 0xf0c1b7837504420a7c0c48cfb0b41006e0f8801a80cb26dc5348aab07722a7200dc0030df2006c043871710fa1ddc43a88190726281c0328361136e29a41dc8aaa80cb281c00186f9010e1c5c43a881900ea01ac3f4865b00061c5c4398eb700ca13ca03ac9b3154e29941dc8a9880e73264566406b80060af40f340658612019488a83ec8037006c039807507320b9c2a686f30ce21ed42bf8f43077e076436d87df06ee01ac05840758a9a07c400986710afe0efc2da81d9053e1f7c10e814280e70e4c2ec822905821be403a8073052232ac0f880a10d8a033412a852307d901ce2ec82c100ea0e4c0f681f1014201cc377836d19563f6c0df8217049d01ce2ec82c100ea0e4c0f880a10df208a40018073057a09541af89b280eb15342bf83bf0b6a1f7c10a814280e7176437c82c10a9a0e4c05080ab0bb208a4001807300ea090c10b8cab0416278c0a2836519b102ae3ef83a302aa0194291848501562a9a0f3c65b0df2000c38b8875079e079c12a431190521c42167c3bf0622103c12b8142834f166c38582c10662069c41480c304ae0cb41948e5b059e2ec20a1c3b10286111a1e1c951230e0bfc09e433d8196214446f40e9854606ca04ec65b0df203a404e880684f3196c37c8757036607e42e38441108636447a78229074609e400942938e1a0bd4785822f1dde04dc2f581f31eba0cb20a4c53709760bd4785804f0dea074c366833d07c60a4c0a48f710d050ed60a982c1039e21a44148f5d1e75062e410822f046a3bbc15c835105ea1bd411483eb09d61c2c2fe80030df20a3c08e82c3056a0dfc819872d0ef6062c1c683ef07b620047b28d9307160e7428d80979a22025a1cec2b902920cf418f845e851f208411782351dde0ae417a83eb0006131409b85eb1f6a07cc68a858706ca0a3a1a8c3eb0e1614dc25d83fb0242145414981591daa3dc42d18407076a3bd21a5cd1d10f60d44124c41f0491076e1a59151078e1cbc41481da86a319c416bc4490365092668e88751032210c8e2826d0df213b432d8b5704920b5c52c42cb859606ca124d1c50bb22f7c5ab8a851c26179435f84cd06162962081c70b119e000c1248a07010e1ba408191a506120fb40d086fd06a1040e0438102873307c400942d786124692154c6550cb631047c98c1c84ef281c03786f91a3a344443a88431032179423b86bf099a09da14dc5d91ea608a438580030352092650380870ce217641de829a8207196c37c871710fa1ddc154406f89a611541ad902105ad01064fb8229000617645ef8041195617c40438f6d0492040c037424986be1d9a020c5d917be27dc04380411ed906a67ed824903510e5e09a84da85373db414d89e287130314063868e80bb017419985010d4e24121aac67506661782051c6f900061c3c03b871710fa1ddc4398eb710ea215c40c91a5071209541aa8229053e097422780a302da25246858b708147028c53343898612079a1b0cbf91f4e302a1aacb7d1f4e2dba12ac0031a22299a0f3c819108632642f291cb0d7e0d7c18584cd141903762ec825501b9036e0f380da86a31c5c43b8f170d8a17ca188c5db06490bee843913716c10b5e16b874a85ef2f7c03642ed8be61b0434842e98cee32241ec841111290b8668e887b0ede1d6c43a88430df2171464c8d8921ba3f9c33c86130c223b647f4868085973474151867710ea21ec399876f0a7d0b1e3688888858300b480242bf8ea21e1c5c942bd992e3522154cab717662b02153c1910b75091e3ab8899048d0a8e68e88731d6e1be464488dd086d0a6e37c8d1d0e0a21ec22486ee851f146c44842898dd2198c1168ec281f3126c1df845912fa03e41ce8fbb089909e63ab8ebf12f909de13b835b172d09de374846b0f8e3072135c5ad0ae21d12132c2650aca15ac4e34265964215c44e2425384a62bbc1b089e884a70d641ad89be848f07fc14041e587461e420eec23f0025053e0a788aa817b164405e40b3822e02663bf8d1c806f020c1474013800e00dc410801314c60d7c4d84013806e001c4108617002602645ef80b28133001c01b88210c2e004c04c8b030167000c3848abb00061be4709827b152d00de01b88210166055652c835f134d02ce0598003104200dc009806502aa0d7c18489b7090a12544da4155904201944d18a6906b6295c655825d14ce0b247c388b08167208401b80130132084a032cfcb14c101063b3835b0c6900de059801310420ac40018037008207745424041802600dc41082b101660104032800309b2055419986e70bf216a443182fb03ca091c458879b1551091e3cd8aaa83cb000c54e88b11535055600191a50b5214bc123890e80cb004c02080b30562000c3738ac10bf217dc4318743157e171c03287b28083004c04c80370166004c41082b10006001c0aa804103bb296419991a5122614a42918a7f0f362a02020c003000e004c01b88210562055426c80b3234a16a428d852f03ba091c129879b0082291c0f289aa84a7004c01b88210006001c158815509b202cc8d285a90a5e0774123851b148a094c3b3424794b61e6c52e41dd921a243c5988fac82ab07248108abe816719543308a8a806f004c003803710420264050cbdf0562000c13f80a10166000c2d486e70bf21be48d28e1302aa06e4553801b153106e644a886306a2))) (q (ReplayFast.packedGroup 6 0x7c400e8a070036000c06e8087070e06941f0807b061a408477984c9153500a652281171341007600d805d003a198c06a81f10036176411f8013003a02ac31586630e4601740018d1d01a621d44158614803b176400d805d03e208fc009800301ba1c4c1358029003a03565258523148d00a628d85b5005206843da8f430daa06a40d2901706ca035200ec317045a007407dc10f013503b6116809a81bb006c0f8800304d6036610991a481a7271c04289c2819b03b4065849905dd02ae331865b14a502760a980d301b2095c2d0407b8bb201ec04d81c9045a0e0a04dc6e905d9025e393874f0aca159c54a40858df201d62c68f1680e741b407d919c80db198c86640618cc60d7411e405d8006053c13d404184d63db200ec7051de6146c1d18e668037007400d8821000601740208671004a1eec143404180ba010400e801b10423bbc17a86f5000617643dd828700c21c3402881f922da0a4a030c00310421eec1438eef009e0bd437a85d900c21c2c02881f90bd6179c836832b081209641b884a880c33bbc1c980610006208411485d90df20bda030c00310421d5c3dd828704520bd438786f50bb20fd40fc8061098a17ac24b815f020241b4310808480bb07fc00e4041803a006c018c821045e3bbc0278438803b006c02e8821045e3bbc02782f50dea000c387801d008201b408e82c30b0600c404a83b3093e211c7b8839f1e1a0a1c2058f990aa901b600d805d008201b4147829280db0174020801b05ea17ac00e8393104208a4777804f021e1c3c00180770aaa367c036870b20da179c195825900760dc4206406d8e1e155403b86870df23aac68886850135010600e801b07260174410822f04523bbc02782f50dea000c2ec8f3703a604844058041077a01ca00ec01b07260174410822f04523bbc02782f50dea000c2ec80750df2027408e82c317be01b4386818b012e052c388801c80db08a4001870f00ee15540368d9f0e16221414a409d8006006c02e80750df20e4c41082291dde013c2ec84c5116a057c5ef809d03160a4a04ec9f70e1e176403b85551a2211bc38282ad1c9a06d4706407580360e4c02e8821045e08a4777804f05ea1bd400185d91e6e074c090814900822f7c03940418e161ce4020919c80e71be425c8d110e2e21d4421807280bb000c00d8eef104208bc02e839302563cd411481ed021e000c50382a9021e000c1578fdb04ed01ae8fd832680bb046402782f50dea394c0cd82b910f2010601d8286803701040fc8393003609b402087570006017403a8671019a0df40f7820106da0dbc03580ca80eb006c02e839304da01043ab800300ea0b9c17181b30546146c00881ef10a212a41874075803601741c9826d0cb601043ab800306fa07bc100836506da0dbc06586f900d615ec17481b280d71764009809d0582146c008912b09520fe202ec01b0082000c1c9827904d90106035801b00ea0104055809100b90106035801b008201d620f839304da0b4c0018074819b19c414c801280830e4c00d806b04da01742ec80ab0082202c009404185a61c2c001879f0082146c03a40ab8726006c035826d05a6000c25c8075886e06ca035c01b0726000c03a826d0cb601ac20f82490b060b2a035c01b0df20e4c136807503d6017438580030de61604035872d0e6605140d9836506da0dbc1518cd90a3612e41148a1f0976099c14e406b80ea017403580918b021c2c8a883eb0a6e04bc2c4862904ae036a03ac01b0726000c03a826d083e0d2a03ac01b0726000c13686f900ea19c40a2801303660d942ae407580360174379800300d612ec0488013053e0a940498263050e16dc05585d3110a1fb403a40ab89761bcc672839710c102462ec8f5305821e7c0ed406b80361be41c9826d000612e438b82d710f5017600d8393000601ac169826d02f21bec02e841f0e2e21ec3b786791fc1017600d806b02f217141c9826d05a6017400186791fc2218c432884310ee3d3c68e83a31eb612e2035c05d00d6006c1c9800309ee09b40bc86fb049219e42c08091028a06cc1b28fa30c12146c25c825d0866287a048c00300d6017427b839300360924379817904da037414f82a50122098c14380ab09d61c3425d82e10446146c06d405d80d6006c1c9800300260174169826d02f2171433c8fe110c6219442188771e9e34741d1851b097215a420f405d80d6004c338801b0726000c13681790cb6033420f805d09d60b82066c393003609b4035801302f2000c40580ab8cf212e4051c4c11c6901ae00d839300d608a400185d904da0b040bc82bd0a3612e420f870d09761604277831080d7006c1c9806a8143130c3cc407582ae21a202ec01b027201741c980030e1e028c03b85550cb605b4713406b8452000c2ec826d0f3e05e415e851b09721c3420f80418de6287c5c484bb0e5e014c3d6401b83fe07c400d819300360e4c03580410206004a020c06b00360e4c14d804080d7006c1c9854d00d6004c3da857f03b204a434e82cf01860824137835280d7006c2a685d9058201d403582e7034e1cbc2a686f303da0dd442883e901423b8c20583c709ae119a050c1cf016246dc43040758a9a15fc2da81a7042e023a035c1fb0e163d4c0d4854d034e411446c8985037d006e2ec801b0a860ed40f881530e1a004c0f681fb0ce2) (q (ReplayFast.packedGroup 6 0x3dc402380010106026c547916b23dd01b600d8425037a05bc0fc8069155a07e44dc857914aa176456b865b0dd201b48f7870b1572233c1ff8a7c80db2b5c1ae865b00da15ac55c416f884a006c52a835d045a06f40e784bb084a006c56b8ac30cb61ba42ec816f23de024482f8f4303b741542c390e7151d05be56b8ac30cb624943748f43151e15bc67f809b0eee05bc27f41cf884a1e3c0e7417581aa05d20dec1db0a36109400d8a6b15ae196c1048a9f0a7a2ab425981bd03f226e2104c54703b7146c212801b03b62a7c535892515ae2b0c0f3c1e714fa32ac12e8ad50b8e1a3442c8ab9103644020f3c65b0ada04541ab847103bb12d455c41db8a3614dc0e7c425003629ac56b8aad1586076453e81d30cb61ba40e741d985fa06b4655836d0e1633ec02141d38aca2ae20e8c6770ab5058625985b1193620ec0b08d26839f0d5c81741c9a30632420adca4714a6445452740c5a33a3d74679832b018a056a096c2f510423bbc096811d01e6467206dc6e305fe0c0427784e301b604d20dac2df015f02bc8b18fb9233902be1958329015e02da0d4c54b1e6505661b88159064d069e101825a83431c943178c990cf222b437f884110860adc75b88631fa21a7c350858f0eb1066e79181f92166279a0c5d0690e1a1faa0bac94b13ce049c5b9415f96ce0ebc5cd41558b3a052a0a7c301237d052e5fe8e24828b0ce47c78538827f31cc7d98f3d147504c6639899d18861a2c38a8a3a825f0a8415282170fd904a63438656820716745fe8ea681f707e403440dd8dd23bcc2f9830d0f26206c2ca40d986ba0c2c59a8b2f163e2cec33c8ca281ab208c5a7835f13e9034e0698aed06b22d3a069c35d06ae2bf2055ceb7002d018633c8d0680832e045a58b66807315fc01c8452803b2f2c5ed8b8f140641d45e8401b8036176400e804100c21944331807b05ea3bbc0fc82811f762c0c1df810480c301043ab801d0036000c2ec806105ea3bbc41087bb045209d48f180ab0a361c4c0fc82811f76034c8ce8d390daa0c9c09f836506de0dc41d184a90bd2116442085870ee5034e41081f70482086c0a082f50e1a12ec6a3813b0193229c46140ab8036176403082f50082007405585d9003600740208061104207dc120821b23c61d5c3dd8eef05ea000c2a384171a8e34e4193836506de0dc425491db08b102ae0fc828080c301043ab801d0036000c37485d9019202ac28d871303f21f4411f807b238a0044009852d0af6126c03085c1104a08042c3859901960d5434891070b861714339817904b243ba03ec2fd00f90326020801d0036000c2ec80ab03f208fc009880b01920ccc13840c983f201ec3e2806100de40840d940ab8082006c00181f901560362056c633106102ae02081f901560ccc4d1856b14bd02ae020801d0036000c05591a503f21f12055c1f900df23d42b5891880c308b448740418036010433180ac8083018441085d9003607dc7698cab23c609d4114801d00061c3c020806f1ae601dc15f870d06b204ec1b280ab0d2208342e2867302960fac06440ab8e26025a037c01b003a01840fb8821045217647698cab0482086c0208eef021e0bd4374813100de02ac29789af14e60acc55740ab8dd2034c055890512a60acc4c140d38c4617fc47b40ab80061ba43488ef30d7e0e8c05580b39a8e1cbc58340ab89ea454c13989770c9101be030801b0262007402084b910160ac2020c0611042176400d81f71da632ac1148eef021e000c37c8d1d10ea210c40c85e50d7e010403784cd148a2294537406f8006025a020c003003604c40378727008101be00185d90c1d018600d801d00c2198c03d406180de007420f806114c201bc03082fb003a006c03ac0031a3a469443e877701560d6403a82fd14be10ac8e240ab97662b8203acbb316850186037801d0036000c199807500c224b449891a50616026203ac175045a1be4688845080db08b4036905d013501be00e801b00de01d405589410bb2202c0ee40ab80ea01bc00e801b06661f14055807b0a36000c116806d01360e8c0878b89097102ae05984f9135d01d6037801d0036000c03a90a701b101d619987c5015601d413291a4815726bc4c1856b234901d603085650ae2240a037c01d00361c3c2c080ab0a36034c3a484bb088601d41d1801d0036000c1998931126615943fd806e81a702ac28d8581003a006c00180d306660d741168919123612e42b280fb143d034e28d85810006250425d84430746202c5a987fb14ce1ecc1ac80710a5e24f2059c70f0aca256c40586068157007400d800300f6068c0558a5f14c215943f240ab86660d748d289190aca246a03dca3f0666243203ac9270a5e2b8a037c333086a1ecc49b40298fb6298200ec1ff0036176400e882123c6066c777810f01de000c01486550cc607445898099164900a600e801b0bb220848f1819b01de07dc7698cab1e6a281c114800300de08a400185d90df23444235860e803b07fc0f8801b0bb208fc009801d00f619440558029010e1c340a9849d03da07ec03a83e703123fec058904f06ea1ad203ac6bd01961ad41b782cd230d00a6331801b0006347443a882b00520e1c03a8ae115ba26ec57182a715b101d65228a4901662682014cd1d10ea206437c8663140e00a456f807515c500a6014878a80f7) (ReplayFast.packedGroup 6 0xfc0778bfd0b3a0f9413f870b1e6a016c41082291dde1ba434890210d76172488390190ce60d9415d862d028e09a43e0851d02ee39d201bc70b1e6a03bc02d8821045207dc37485d901e604ec871836505f21a4481086bb0d16406200cc425002e002479a801b01de016c777810f104208a40fb8037003200fc655836d19f601aa00cc6e9003100de02d82290dd217647698cab05f2006634885f30d7e171440d8c1b0e321332004c0171dde07dc41082f5084a1bd400d85d90032047400e803723de0b74046903507d6396c55c82570076096405a846523860022046ceef05ba1c2c08e8f3710420bd437a855500ee4674096803b05b2105c14a4037802e3bbc00c811d0036109479b81b103ee208417a86f5060e0244275870d006e026c05285fd05ba0fac054827f045e0b6415c80b520661cb4395877b011a07ac3dd838d067a3d2c1f7833508ae0f7419f8363100102a6048801700323bbc212801b1e6e176401b809b014a0b741f5882103ee03cc72d40a58e1a005c777811d1e6e208411482f5084a1bd400d80a5045e0b6434384211b5621ac6a98e8b22e6193c3888be6814b005c410822903ee109400d85d901e604ec87183650fce0d6453e409b9dde043c41082290dd240842f9881b18e6307c4ce8d0f18c1024600b8019084a006c79b80770aaa040a01bcf3700ad00662128017104208a477781f705ea006c2ec8019137247bc01b805b098a17ac45a906d1fb600ec12c8ad50e6229f42e3835b0e520e8c04883eb1f6a1d04204409190420bd42f5906d00761c2c77781f70aaa01dc20584170bcd00de2ec91ef0e1626e477781f705ea048446780fd157229f40c88037233a16745fe82571a36176c15a40378bda3bbc0a483eb1179006600b8eef03ee109400d8019116a3f6c04880370cb6267c63a8bb9147a30843d48c628123005c77781f7003222d47ed84c502020bd42f585d90502109441082290036011c1498b9d1a2a0fac1b2851b1f6a161c0488a3d147619dc8b78d9081230d6c5d68bb70c3a3cf2023c07701220d6c515890b1426011c50c409180ee2eb44ab8b9b008e2e8201bc5d905ea0a0477784c5020217ac02d810f104208a481091cb0d2220e435f80370526345428d813e806f016c03b847112e63034509852517f5006621280171dde208400d8019045e05240ec803f003a42a401b403f884a006c4dc835b14f900de410822f1dde05241149021239620e40984019802e3bbc0908425104208a40fb82f50036176412080f31da6189c10d8cab05f242a48e586911de620e42e283a301664674385899b18de28dc2928c3e802f00dc0ff8425022200640368017006e10942ec809101360e4c00d8425006e02442ec80d50dd21f3413d805b0c7e1e043c18785007e26e204dc19323dd024600d8425012100fe52a8a7d01522b5200bc425003629ac01b81f1002e00dc212801b072600fa048c6e9137229f45568ad5157219541ff403f8dd245d4071803f165e28ac04d8091195618ac12e80a517b5026e3318a2b00b6303408b80ec81232cbc33180e322ea02443be80dc81232cbc5158bad0cc61ba461a83ff189d00fe01f806d00b6038c8ba809b0cc6274457e8b1701220ebc3e98f1f054e2c9a04dd021013628ec08b8c1e807f01b426391750bb208fc0ae803f09d6054c476853b1c5a397c0f18e4701ea1e7438d853081bb026c779810f03c900fe85480e322ea40842ec86e90f9a2edc51d8c4307fe318200bc01b084a29ac00b801983e200da00bc4250036007403684250036005c01b89b9084a006c02d86e901aa18fc3bc815d0672234446a8a9f14fa1f7406e811707520e9404d822b003206340db40178036109401b801d2152005a00ec65b15ad005e212801b0246005c1af80d5147a32ac12e81d11475005e37490212396026c3488ef310c6225408786bb0d7e0e8c51d806d0f222ff401f879117fa17ec3b58161002e1a8c3da801c82c32eb43248c4e802f005c34c85b28247109400d86e906122b5c4dc85f50eba048c53e8cab04ba0b2456a41238dd217ec3b581ed15862ae43f790751559044600d8a6a81c73c8c8594091962e045c4e84081a16a42a2036c36d11c6048a01fcbb9147a19246314037884a006c535803f084a006c03681f9124a0e4c0c58ad514fa295413085c7045a198c4dc8111075e1f5c141875d006e0a34547406d884a01b400d892515862a7c2958ab90f624402036c425007e006c1c98755124a2b0c52a806d1372137453e8ad503a60984179835d0dd20d1c46e828880db08b433186e9022215c41ae863f02f61e0c04183af151e18ac53e403f884a006c01f8a6a808f15b4380858d02c100fe212801b0dd2249456b865b008e01b40fc89b902220d7c0488a9f0aea18fc2f98779103600fc0ee84ce807f15d41d183a7151e020401f409183f201a44dc8aad03b229f41ff8ab880db109400d8ad7124a2b0c0368a9f0a56079a036c42500362b0c0238ad704fe196c0de86e90bb2073c03680e323de02441fd880b03b5038e212801b15862b5c32d86e910162a3c2b7848500c22b4420185b280db109400d88d511a20d7c18483571372068453e859f15a1011e212801b15ae196c49281bd0bb208fc52a822d06ba01b454f8115068a2b0c0fc81391372386c2ba81710a4236e4556826301c6)))) (q (q (ReplayFast.packedGroup 6 0x30c0a98543070204c437880cb00aa380a069c117244d030e059807300821c3421280091596295406180e3020e2d6c08a818b01a504563328b671d7a3e745bd858b1af9041e52a8a9f020e1994547410786ba1bb42fd876b020e25944c48d3b082a2672083c6ed0bf61d8c1a2852b1aee08a43ec40e38cce1d5424e83c1249a1db489a83e70509030e378833b097618f429b8f4d10be3bb412240b3884a2b0c2b18041084a00242b68acb247e2a7a039c425158610940398a6a806b1e6c01a4073884a010437680730ab2038c061815d016617ec3b08a55151e07c454f84af1371030e2128a5506ba038c54f80730ab201040858ad7124a14ac1a28115060608a41d190fb15a2062c56a80c314f9038e21280730ab21bb4020810b078a48fc7ad873b01c6239c2fb8eb715ae2b448618ab880e7109486784250082042c02b8a5506ba202c54f8925068a08a4926405787823fac33686f10e1a054c2a180550702121a01cc54d024a0f1433687b70f6a15fc7f5833120fe00e40a1901b0a3d0106212804100ae0104039842500122b2c1a0800d00f22f12020c073084a041c098800d019604cc339804117b631bc6398c350b9602f4627404183e200340c08f9d0cce1d540a08aed16e601045ad841b13cd05060c0800d019643a47ce80e30281032e24685931e4a42642e6885f095a200c065825702a105060998673027f17e444a86888267199c3aa86b10d5e0b942478151103d003633386f10eaa12747f583c1249a0f7c3e586af0b4a1b7c36c86d3001a0e2486b832082631094085c0091595041e0398755084a00245658aad15860d04333807900ee3b2c040c819027d01e686c833b23c2217c36980c480e701cc098842500af020402b4073884a2b0c21290cf084a00245658073084a3fac09880a91f3a2b5c5568a6b14aa1cdc547858d06ba01e2054cfeb0b9a1c2c1e281250a9a490c4738f1502161cec37183e90a1a03ac83f840f0cfa41b2039c009084a04c4565810714d602a40394107824a01b40698107170e2dcc5c28b7b13ce2d3c33c92508263109456190cf03a604c40998f9d0bf61d8c09fcaad124a29ac7af8a9e826704c40048acb078a01cc38585cd11ce490c396873b1eaa217c12586e3242e41fc58c851b155a29ac376902e82631fac069407395ae2ab4568807314d504b603887bd03461f0a093c6e7234a17e40dc41238896048c32f88131872148c78b412388961b9c38285f90b5230e40dc8c368187172c33c835d0cbe1bb4162826110b2222c78d80c2824318dc4654111884204442b68c21162e2fec60d8b9b183e1a5c7a382c48223108486785f90bea22543ae9177220e1a5c34d868b188a2c7c1628ba0820f433c37685f9112a040e210868882032984199891a81eb000c68e88751056002407a8b4713be0a9c5bb40f594ea26c406f8ab081e301ec32c81b2806b00d429d838081db044c09c814a81bf045c1538f21041d037663c8fb480bb002402e861681b31cfc1358a5f21ca0ccc48c40c98856297a01ec753007a4692061c56f0aca015c5108bd1174a0f2c011866d021e121c84e8229075e2eaa059c0d306ba0e1c49d40a986ba036458b40a58b1a16bc6478fd080e71bb4862405389c2139402980b4803704e41b4800b02da19dc0ca401783d2197c3298a508013005c0ff8008802f00240fc801b00e6002400b82f5014a3bbc4108235045e0ae401885eb0171029600d80730012005c17a85d905021c2c17a8d1308da12ec31c853501a220840a080f3114e0ca47dd88c2803700240fc80730e16002400b82f5084a006c2ec882103ee3bbc3ab80d10032096412b91e3087207642f580f106e212a405291eb13722ae40c88a7c814b04dc38588990bce44ac204409f8dea0bd437281f7020e3bba039c009002e01cc04ec70d05ea20843ab860d02b20cb419481f90bd60dbc2bc896d01bd02460938a9e80e7002400b807303f2005c17a875710421834777828b03aa0d9411480d1084a006c2ec8281033a47bc35586870842375c0b28e4480e71d5c410860d1dde0a2c1b8836f095203442a3848b08b10076090813280331c2c0394009802e0bd42ec882103ee3bbc004875501360064386803702b200b419683290f760e4c1b78241103e086c0e08141003a211421688c3012100761ba87ca8033176400b88210012026c77782f5084a006c145839306ca0db413a801d003234e483640198dd2176400c401d802e3bbc2ec882101360a2c1b8836d084a006c79a8f370f7607542aa8077003900668bb839305f20064077805b15aa1f3480c8d010cf61a6a00cc01921521eaa04dc39323c501ae3868eef05ea1bd4194802d00d619ac0e081c31dfe05fa035c15905ea1c34194836f103e0cb441080370f763bbc0fb82410282086c0358845085a02440e088c281230bd437a86030a0a1424203406b8eaa160c3348287127100b617a870d065a0ca441080370f763bbc0fb85eb0a6e12ec405814907261e5404f802d019100fe061906d03f60d0a00ec59d17fa06bc6e98e3f1c9605940a2401985023eec36787ce8013005c212801b0dd217640048f3501de00dc00e8019137247bc38588cf15722ff4601864914f900de0fb809d0691006600d8017060e00240ae83370fba402477781191e6a10940fb80190e16221401b8517119e) (q (ReplayFast.packedGroup 6 0xbc401823900f5020e67d825b01760b8c105407f800e00e4000866f078201d403f836d22c6007c017814d23b2138203fc00100720f04003866f011601ea03ecbfd025101ee03a866f0dd50136306813c803f19bc00f82390126471a024c0770aaa1674076800302d1001e212801500ee001c001826d02f219e40514015800200e400a81bb09761bc429b863d078a3d340368075009201340c38078809301d433782390092471a03cc70d10521444017407382ae00d43c4825a807b0de41bd832719f601ba00ac001007206ec000806d007a00e403983c5002a01d633785d10462121a00ac3c5079a19bc03a8325088a1cd415580150c1a0a2c1ba812e80eb1b7c7d085da80e7153401e4065878a2c64221805916c61ee201ec03d00e2000401c81bb00c901c60808ac280cb080c77e800103b200e433780651f820f4c12d822500de0dd41ea406f83fa082a032c03d04d6015c28d85b1106e3adc03280030205019602b805d0b623c5c41b84210155017637c87011559015e2608bfc807b063c01cc009007a2aec02b806d001200e405f8a9700ba14a462b8baf170628c406980ad054d01760048a9701ea2e0c62b8baf01be28c201cc0090a8a3ccc4838a970a3600e45584057807a0024273827b017d00f6004803d00062aec552852308c2019201ec10b00123ccc28d854b0aa608dc4838a971576075c8128c9480732ecc795820e806b1c340a7401380fe1b92006c4850149001e03b81390aaa044c0aa400598d230ec518899718fa31dc2928c8f2229000600081ff000d000600381f90012000430b8035000e0034009821300f6000c01c803d00ae146c03484a70f2e123409c80050c8205641f386bc80af1be438280570cca296201ec03904261be400486170006081c00880f10e09003600480010c2e00d4071800c806b000401a801310be01ec136865f0df2002430b80030dce001c03681a500721c1428d803d00c205e402e83eb08763c02030c6f90e0a146c37385f9112a19e40308fd11f361d7c241858706ca0b4c1c8403d8a36004c0088579105a0cc409a4039844e0ccc0374035800e15ec00480010c2e1bc433682d5034a01ec136865f0df2000c3738039006a16fc2fc8705112a146c24d8feb156a0dcc0bc4039800e15ec00480010c2e1bc433682d5034a01ec136865f000600e400885bf234900e63ab80f88003001c0fc800703fe000401c8007007a14f402e84a707750176828825707d61bc48a7902d11ca200a01ec0010e1600e401e8f252132217c1a0919f100500f60008007007a066c01c805d0af220b42a380db248641fc00c40418db605fc0584021955a2a3c55c80bd15a9000600381ff007a001c02080fb0272044c52a803900420b6c00089b901062a3a010c57b0cda14f424d855f0782041455a90830b320084217405586020282020c039007a001c0cd804100ba199c3ab81ef040200343cb82e500aa03342de86410d96038202ed0cf124a2ab404889b880ab199c37888110d59010600381ef00721d5c020836f078a20b42a384a912fa034422c8ee7080d01060f783c5105a25f405b80b0807b153c0034039800e00242a78aca806b14d405340299f3a17ec3b1863f0f06044c0af904102e9001e0208029007a01542948035070e001c0f880f4806b00a401e80550ada00e40208529006a000c004861700f6038c02b80f100e9015e199835d0609015601a8041001247140038a96807b01040048abb000e040201cc029006a010401c803d000f150c02b8381000d00f6001807b083e09b432f8d1d234a0d74061403980122b2454b8529007900d6020880b00ba48fc31e8007006a1cbc2c08187009e217c2f140298082000c014803900aa01c439186f9012d01c60208029007201540438003001201c455d800d025a2c048d24071808200a401c8055010e000c00480711a3a21d442b8073001a032c37c813315d2299c3398705040a172c325825d195607c40d24073810a2db2038c041005200e402a808700061b9c00480a900f201940068d1d10ea07c410c4065810a2a9202ac1f10a9a060411f8013093a0efc3678ffd081d00e60148055007202cc092826a807301040328ac10072021c001807315c62dac68e865f234a01c403e8b7480e702a4525865f234900e6020806500aa00a43738039024a2c140368aa314e62abc1ff89ae80cb01942b2802900e602ce0f88a0680e703640204065808201cc04380550052000c0598b050df21c5c43a887310323adc7f5815b0cbe07c403240b3808201cc043800300f202a468e80b301870d6452b8a5b05fa0322059c08515bd02a61ae830b0c0101e604384f280e7010402a8029000600e409280a900da2c140d285a91556049c553405580122b240048041149a197c02a8028807b0024001803c80ab002400181f108521c22014c041000610940048617020212e468e887510fa20643bb802904da1d541a08667091a003403c8007238a15547aa856d1b3e141c65e8033090615ca014c4b9000634744398eb710f61dbc37c810100f6002430b865f0052384c38291c5078a0154039817880ab43742d58fd0805301ec32f84b9000634744398eb710ea040400486170dce0d7402a81790e163fac0d6802880e734fc39980e880ab445452e40358e1a00d2020c425158602cc03980410e1a) (ReplayFast.packedGroup 6 0x2c148d2871710f61dbc43a8857103221dc3738045084e0c64129847911d2134200bc6f9000608cc02f803d160a012c00b82d108e60fd403b8b0b06b20182020c0210006009400f80010072001411d82330052017c0958439007a1be43c782b1002d008602080250052008200ac36d002a05cc193402188420082020c025003e00e400280290cce1d54306828b06de0dc440f86af0ce600865688ad50b96008201ec2f506da0054021400d951e2b5c5688aad001a2b0a012c01f000200e4002823b0052017c01e8041004a04642ab831b000601b439b8a070df2005a022cb1508f50096336823b00be0bd40da8059116a1b441ef86f9000600947ed8077140e005a020c03d000a007c0008039047600a402f80410232155c18d805b0b3a2ff403682f90d0e433c2108da7027d010611d82f5036a016445a86d107be19b402f80251fb6155403b80470d0e10846d08111158500f6002801f000204ac0c140178e2e21dc3738185002e17ca01cc821000100a60028001003e1c1c0c782f5193e06d200fceef0001001e5658003154a26c45658a970aea3e4a002c00503fe001a00dcc770f1a398a003c001000a03bc64f8eef021e00242308007072647bc009844b063a1c5c43a887310323adc067881900364914552401b980a2fcc88a8c12802731a463b871f187631f46508816800f002464f84611dde03bc087882103ee478c7698cab05e20a2c1b281630006112c18e87170e0a21d440c8251248a083c611400580023bbc08781f710420bd400480050eae153c306828b0f76075419686d10dee001c1408137048e03941e883930fbe47bc28d8acb152e004638b90250ee1003e7ac80990499001e0008821000a1d5c30682f51dde0a2c0ea832d0da20dbc1b884a90b420db41b2854f03ee00242bc84390a8e11644a3822f1e86161c32882f10742405c565400580023bbc0878009000e109400780051ef20d945528abb191a2a5a002d1ef046e001454b8f931549003e00080070726002400088211dde001c0ec822f084a0bd405786d100ce003c36686f700122f4c1018d3901a23bf412d80eb064e103c1b2851b03922aea007c37f045e1b342638431069e15fc28d86450b3a03f434391ef000a075c7448ead1ca222441d5824d039a0aec3fb821106d616e40c890f11459001e4108eef03ee0bd4004828104ea478c76981a9018a32ac36a86d10dee0bc40038bd305160d9458183ad0006104c382400785e215fc7a186450a3647bc0028d1d10fa1ddc02280070e46048c3644007a3de1c22000c00703fe001c00080090a9e003c05f86f10cde07e403481391f8200e469f85cd079200f2007c00703f2000400480070a9e02fc378866f03b2007c7e083930236003c3858d3f1fd6363c2e688030f76004414b801302421892009c2590f820a84173867f018e0dc40be401180020024003854f017e3f043378d3f10061734385811b02721bc41f98f011ace09640088371063e06ac08686db0bb900463ab837d00260b9c0f78a35033d003e00083930012001c2a780bf1f8219bc00f86f10eae013400784a509c21eec2e7801b0b7a1f7a007c001000e1d5c004854f017e3f04337804d02360e4c00f81390de207641d183c90782200c00785ef00821eec14b801b0e5e158c46586d500220dc4191810880231eec114813903b209fc19381df0d0e01d4029801101aa2fac014404188020102007c66f001d014e7148dd51c9e383c0b58062808316f400dc75710de0b1c36e801b0651007e2bc854700c9001e0038001003e19bc3788fc1023600e42e683eb220634fc10f80531f6a31e423f83b7234500e67e0866f0046129427082390091008e1e483b700e6200a003c00703e21094000801f0cde1bc403880230e1617346c78d3f03763fac10f823104720edc255811b0aaa01dc20b8013010a0d9402b8b5719262ab2011c00103b2109400f866f000e01047e0802300aa00e413187bb238d00e603b855500ba19bc378803880ab01dc0388003155a2f142c685b1010220e2011c3c50046138201cc417007205fc0e180548073155403b84170cde1bc40d8827f00720dec0e28cad00ae16746e98e251c1605ac3d040398aaa07ac02e81bf0072047c02ac0770aaa01c402b859d16ae374c7128f17244900e601c82a0808307d40f5866f0de2400c248833d0e56160c04a81eb06f21ab469b803999f60c9c0ef80b7038d007e0038009084a07c405f401599f6458c1a6400780020e4c00080390cde007c020801f000e064c01c801f0b9a001c00a80010cde1bc409c8d8f1a7e08e401ec3b700a9007e00080390cde464400f80070e1a000401c866f0106056403781530b4200f40fd8189067901be00080390cde007c003808302b21c3487182031db609f40374075884209b433c8178803f001c01c80010cde0f047f58075003e01242704055905200bc05a81e100a9012637886df0db2173c03c401f8472007c1b6807a808308c46c7400780fe005401c8007084a281c2e6870b000219bc3788d8f1a7e046c10f84ab074601b42ce85850092053419583710356010407f82870832000c5fe4041829a010407b4085800620a4017801300ae32a203fc0391fd6001e00080390cde001c1db85cf09c1001e0008039000e01fc7e080850cde1fb41ba806e810b19bc0418327029a))) (q (ReplayFast.packedGroup 5 0x1da45d7400d84be1d0404786b680170004003800507d607dc410870d0f2a478c36f8628800f00040028007001a208411982f50e1a017c390880f0db21cac77784eb0c1a0344011803506520e2c1c68d810bbe002c1bf83e307de11a41eb8fe90f4d00360008007000a20840fb823300920e3a003c005000200344108e5305ea0c540048541013a001c068800f00d6000c565400fa3de0a1a006c005000200dc00780050002007c38682f50dea20840fb809b013a00340ac832d065200b41c9836f00221e52007c0050e1a000417a86f5001220840fb8eef0a8200dc08791ef013a001c0ac8035065a0ca41b2836f001a131400886031dda1fc40e583950bae0e6c3439173001e3fbc20280890815003e28d801b001e2a5a008c50909fa004402880e6802307d47b8840c801b1c3437a84bb1dda0522003ccfb0c1a33e410a91e30e66069c0e082a0800b0014385800105ea20840fb8eef001a04644428007072612b418d824101e600fc09d4007800207dc0028eef001a046444288210e16001c11988030bbe0f946b38f0104b20d4c06b40078012000400287031dde043c00680ef1e6a001a006c0011dde07dc410800505ea006412c800d01360c6c2468593118205f2006c00500020bd4777801904ae208401d8259001a047417583e50022200c3618f0080230014000800d0e0607e4046400d800a000417a8eef0032095c410803b0e16003490a80591fd6027c86986db0e56182c1b390c7033d00360008eef021e00143818009000e000441082f5000a3bbc00c8257007607dc38580090bda10e404f859d03ae1062002c015001a000c00080051e6a208417a8eef023a031438386f70da2043c0278f3700120c6c00b8a97002607e40cb8010802f160c32240158002001479a882105ea3bbc08e80c5001a000c38386f7021e3cdc00980150902017c119803d02ce07e45ab8b050e2e21ec3b7887510321c143a683590f150056000800510423bbc087800d1e6a0bd408e80c50dee000c79b870700261c5c43a881900122a5c1078ab0801b00140008f351e6e208417a8eef023a03143838013021e013c004800d0eaa0c6c30681eb065e0d940fc8162802707e403b400d8002001479a8f371dde208417a811d018a1b443838013002a07e45e2800c802b009c2aa80770b3a01f2009cf3510420bd4777811d018a1c1c0878f37001207e400940058042000c00f80010072001411d80150cce12343aa831b0c1a00ac08c828b06ca0dbc1b8881f0d5e00cc339851b1eb1005602080010052008437c8003004a007c01c80050466043c02f80170f4a07fc00a87370085005617a80148087) (q (ReplayFast.packedGroup 3 0xbd4002870d0016208436d8315009e1fd439080070bfa13ac1f583ef001a08bc3bd838d002200242f580b90005002608e81eb05d63d2c1bf833507b61ffc4008ef91a4a3d946aa8549070a0c4c18f8d930715000e0008005000e002c36d870d05ea0c54410804f0e060034117801107d61c8400485eb001e2e7428c819906ca161c001401180620d42006c3eb05ea1c3441086d9062a013c07986288017001c0028001001617341c7882080170014000803700160004003800505ea3bbc00e83eb03ee208437a914d0e1a08bc16c81f30c3e1fb401782b90bd60dbc75d8035238200ec00640038012003c0018890801f) (ReplayFast.packedGroup 1 0x10dea0bd4002800700160c54410804f006e000c119872d1fd60fac82891031a7e431c1ce8803018214f406e40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41048 : (runProg 6 (evenMask 217) (s41048,get4 s41048 0) p41048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h69 h80 h84 h91 h94 h96 h100 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u80 Z804 80) 96),Z5009,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u100 Z1859 100),(R (R Z5764 u109 109) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2619,(R Z6957 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1077,(R (R Z5139 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2024,(R Z5864 u117 117),Z2024,Z2024⟩,⟨Z2848,(R Z7780 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),Z4742,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5261,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2222,Z6224,Z2222,Z2222⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u80 Z585 80),Z4874,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u1 Z1663 1),Z5401,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),Z6632,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z5034 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5786,Z1897,Z1897⟩,⟨Z2659,Z7158,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z3979 u20 20) u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z5157 u20 20) u84 84) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2070,Z5984,Z2070,Z2070⟩,⟨(R Z2900 u64 64),(R Z7842 u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z476,(R (R (R Z4764 u20 20) u84 84) u117 117),Z476,Z476⟩,⟨(R u91 Z1385 91),(R Z5285 u109 109),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2246,Z6352,Z2246,Z2246⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z625,(R (R Z4904 u20 20) u84 84),Z625,Z625⟩,⟨Z1706,Z5557,Z1706,Z1706⟩,⟨(R (R Z2450 u109 109) u127 127),Z6697,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z913 u84 84),(R (R Z5059 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1951,(R Z5811 u117 117),Z1951,Z1951⟩,⟨Z2729,(R Z7288 u116 116),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4166 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R Z5175 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z6052,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2946 57)⟩,⟨⟨Z493,Z4790,Z493,Z493⟩,⟨Z1459,Z5331,Z1459,Z1459⟩,⟨(R u100 Z2276 100),Z6440,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u80 Z689 80),Z4927,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1750 100),(R Z5713 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2501,Z6759,Z2501,Z2501⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R Z5081 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2789 62),Z7563,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4390 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5200 u109 109),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2183,Z6144,Z2183,Z2183⟩,(R u121 Z2962 121)⟩,⟨⟨(R u28 Z549 28),(R Z4855 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1520 62),Z5375,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2320 u61 61),Z6520,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3321⟩,⟨⟨(R u71 Z745 71),Z4947,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1792 100),Z5741,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2576,Z6889,Z2576,Z2576⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3665,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),Z5014,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5770 u117 117),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2629,(R Z6990 u116 116),Z2629,Z2629⟩⟩,⟨⟨Z270,Z3876,Z270,Z270⟩,⟨Z1082,(R (R Z5143 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z2053 u36 36),Z5898,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7815 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4748,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1299 28),Z5266,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2230,Z6244,Z2230,Z2230⟩,(R u121 Z3058 121)⟩,⟨⟨Z602,(R Z4881 u109 109),Z602,Z602⟩,⟨(R u1 Z1674 1),(R Z5534 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2402,Z6652,Z2402,Z2402⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z5039,Z864,Z864⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5793 u109 109),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2663 u116 116),Z7169,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4042,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2074 100),Z6008,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2914,Z7850,Z2914,Z2914⟩⟩,⟨⟨Z481,Z4770,Z481,Z481⟩,⟨(R (R u91 Z1389 91) u92 92),Z5292,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2254,Z6376,Z2254,Z2254⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z4911 u20 20) u84 84),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1732,(R Z5563 u109 109),Z1732,Z1732⟩,⟨Z2454,Z6708,Z2454,Z2454⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R (R (R Z5065 u20 20) u84 84) u109 109),Z917,Z917⟩,⟨Z1965,(R Z5818 u109 109),Z1965,Z1965⟩,⟨(R Z2740 u61 61),(R Z7381 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5180 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6076,Z2151,Z2151⟩,(R u121 Z2950 121)⟩,⟨⟨(R Z518 u27 27),Z4796,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1472 u61 61),Z5335,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2280,Z6464,Z2280,Z2280⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z705,Z4931,Z705,Z705⟩,⟨(R u100 Z1754 100),Z5722,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2516 57),Z6826,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3545⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3830,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1046,(R (R Z5085 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z5841,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2812 126),Z7627,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4590 u109 109),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u96 Z1223 96),(R Z5204 u117 117),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2188,(R Z6164 u116 116),Z2188,Z2188⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u28 Z556 28),(R Z4860 u109 109),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u63 Z1569 63),(R Z5382 u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2356 62),Z6572,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3326⟩,⟨⟨(R u71 Z751 71),Z4968,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1797 100),(R Z5747 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2586,Z6894,Z2586,Z2586⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z828 1),Z5018,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,(R Z5775 u117 117),Z1871,Z1871⟩,⟨Z2634,Z7048,Z2634,Z2634⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨Z1103,(R (R Z5148 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u100 Z2057 100),Z5934,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2878,(R Z7825 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z452,(R (R Z4754 u20 20) u84 84),Z452,Z452⟩,⟨Z1322,Z5271,Z1322,Z1322⟩,⟨Z2237,Z6264,Z2237,Z2237⟩,(R u28 Z3080 28)⟩,⟨⟨Z609,Z4886,Z609,Z609⟩,⟨(R u65 Z1692 65),Z5542,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2413 63),(R Z6668 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z897,Z5045,Z897,Z897⟩,⟨Z1924,(R Z5798 u117 117),Z1924,Z1924⟩,⟨Z2668,(R Z7246 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4121 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z6024 u116 116),Z2083,Z2083⟩,(R Z2926 u116 116)⟩,⟨⟨Z485,(R Z4776 u109 109),Z485,Z485⟩,⟨(R u91 Z1393 91),(R Z5299 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2266 u36 36),Z6404,(R Z2266 u36 36),(R Z2266 u36 36)⟩,(R u126 Z3200 126)⟩,⟨⟨Z652,(R (R Z4915 u20 20) u84 84),Z652,Z652⟩,⟨(R Z1736 u36 36),(R Z5577 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6725,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1974,(R Z5823 u109 109),Z1974,Z1974⟩,⟨Z2772,(R Z7395 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4181 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,(R (R Z5185 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2162,Z6100,Z2162,Z2162⟩,(R u121 Z2954 121)⟩,⟨⟨(R u91 Z525 91),(R Z4818 u109 109),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1497 u94 94),Z5363,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2286 100),Z6480,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u7 Z722 7),Z4935,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z5730 u109 109),Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z6869,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3551⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3854,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1054,(R (R (R Z5107 u20 20) u84 84) u109 109),Z1054,Z1054⟩,⟨(R u71 Z2012 71),(R Z5847 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2818 126),(R Z7671 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4630 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5225,Z1235,Z1235⟩,⟨Z2198,Z6184,Z2198,Z2198⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u28 Z566 28),Z4865,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5387,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u62 Z2364 62),Z6588,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3337⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R Z4975 u117 117),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u100 Z1845 100),Z5754,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2605,Z6898,Z2605,Z2605⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z5027,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z5780,Z1888,Z1888⟩,⟨Z2655,(R Z7066 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R Z295 u69 69),Z3884,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1115,(R (R Z5152 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2064,Z5964,Z2064,Z2064⟩,⟨Z2888,(R Z7832 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z469,(R (R (R Z4760 u20 20) u84 84) u109 109),Z469,Z469⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5277 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2241,Z6280,Z2241,Z2241⟩,(R Z3118 u116 116)⟩,⟨⟨Z620,(R Z4894 u117 117),Z620,Z620⟩,⟨(R u65 Z1700 65),Z5548,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2432,(R Z6684 u116 116),Z2432,Z2432⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,(R Z5051 u117 117),Z909,Z909⟩,⟨Z1928,Z5804,Z1928,Z1928⟩,⟨(R (R Z2690 u20 20) u36 36),Z7278,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4146 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),Z6032,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z2930 u116 116)⟩,⟨⟨Z489,Z4781,Z489,Z489⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R Z5308 u117 117),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨Z2271,Z6424,Z2271,Z2271⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z678 u16 16),(R (R Z4919 u20 20) u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1743,Z5584,Z1743,Z1743⟩,⟨(R u80 Z2487 80),Z6734,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z961 91),(R (R Z5077 u20 20) u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1981 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2781 62),(R Z7520 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4278,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5194,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2171,Z6120,Z2171,Z2171⟩,(R u121 Z2958 121)⟩,⟨⟨(R u91 Z538 91),Z4849,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u62 Z1509 62),Z5370,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2310,Z6500,Z2310,Z2310⟩,Z3317⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4943,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1788 u36 36),Z5735,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2560,Z6884,Z2560,Z2560⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z5111 u20 20) u84 84) u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5857 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2830 63),(R Z7716 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4735,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1270 121),(R Z5231 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6208,Z2210,Z2210⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u80 Z577 80),Z4870,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5394 u109 109),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u126 Z2386 126),Z6608,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3353⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z5004 u109 109),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u100 Z1851 100),Z5758,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2611,Z6911,Z2611,Z2611⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z806 80),Z5010,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u100 Z1862 100),(R Z5766 u109 109),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2620,Z6978,Z2620,Z2620⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1078,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1078,Z1078⟩,⟨Z2030,Z5866,Z2030,Z2030⟩,⟨Z2857,(R Z7785 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),(R Z4743 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5262,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z6228 u116 116),Z2224,Z2224⟩,(R u121 Z3046 121)⟩,⟨⟨(R u80 Z590 80),(R Z4876 u109 109),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u1 Z1666 1),Z5406,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),Z6636,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z5036,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R Z5790 u109 109),Z1898,Z1898⟩,⟨(R Z2660 u116 116),(R Z7165 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3986,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),(R (R Z5158 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2071,Z5988,Z2071,Z2071⟩,⟨(R Z2904 u64 64),Z7843,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z478,(R (R Z4765 u20 20) u84 84),Z478,Z478⟩,⟨(R u91 Z1386 91),(R Z5286 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2248,Z6356,Z2248,Z2248⟩,(R u62 Z3191 62)⟩,⟨⟨Z628,(R (R Z4905 u20 20) u84 84),Z628,Z628⟩,⟨Z1712,(R Z5559 u109 109),Z1712,Z1712⟩,⟨(R (R Z2451 u109 109) u127 127),Z6700,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z914 u84 84),(R (R Z5062 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1954,(R Z5812 u117 117),Z1954,Z1954⟩,⟨Z2732,(R Z7290 u116 116),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4170 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z6056,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z514 u27 27),Z4792,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1461,(R Z5332 u109 109),Z1461,Z1461⟩,⟨(R u100 Z2277 100),Z6448,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u80 Z691 80),Z4928,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1751 100),Z5714,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2507,Z6760,Z2507,Z2507⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1034,(R (R Z5082 u20 20) u84 84),Z1034,Z1034⟩,⟨(R u7 Z1992 7),(R Z5835 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2790 62),Z7612,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4554,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u96 Z1210 96),Z5201,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2185,Z6148,Z2185,Z2185⟩,(R u121 Z2963 121)⟩,⟨⟨Z550,Z4856,Z550,Z550⟩,⟨(R Z1521 u32 32),Z5376,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2348,Z6524,Z2348,Z2348⟩,Z3322⟩,⟨⟨(R u71 Z746 71),(R Z4948 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1793 100),(R Z5743 u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2581,Z6890,Z2581,Z2581⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3666,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),Z5015,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5771,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2630,Z7031,Z2630,Z2630⟩⟩,⟨⟨Z271,Z3877,Z271,Z271⟩,⟨Z1088,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1088,Z1088⟩,⟨Z2054,Z5910,Z2054,Z2054⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7817 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4749,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1300 28),Z5268,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2232,Z6248,Z2232,Z2232⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z603,Z4883,Z603,Z603⟩,⟨(R u1 Z1677 1),Z5537,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2404 63),Z6656,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z5040,Z873,Z873⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z5794 u109 109),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R Z2664 u116 116),(R Z7186 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4050 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R (R Z5162 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2075 100),Z6012,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2920,(R Z7851 u116 116),Z2920,Z2920⟩⟩,⟨⟨Z482,Z4773,Z482,Z482⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5294 u117 117),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2255,Z6380,Z2255,Z2255⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z4912 u20 20) u84 84),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R Z1733 u36 36),(R Z5564 u109 109),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2456,(R Z6712 u116 116),Z2456,Z2456⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5066 u20 20) u84 84),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1971,(R (R Z5819 u109 109) u117 117),Z1971,Z1971⟩,⟨(R Z2741 u61 61),Z7392,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5181 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,Z6080,Z2157,Z2157⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z519 u27 27),Z4797,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1487,(R Z5336 u117 117),Z1487,Z1487⟩,⟨(R u100 Z2282 100),Z6468,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z716 7),Z4932,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z5723,Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6857,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3833,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1047,(R (R Z5086 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R Z5843 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2813 126),(R Z7628 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4594,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1224,Z5205,Z1224,Z1224⟩,⟨Z2189,Z6168,Z2189,Z2189⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u28 Z560 28),Z4861,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5383,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u62 Z2358 62),Z6576,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3328⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z4969,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R u100 Z1799 100),(R Z5748 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2592,Z6895,Z2592,Z2592⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z830 1),Z5019,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1876,Z5776,Z1876,Z1876⟩,⟨Z2635,Z7049,Z2635,Z2635⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1105,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1105,Z1105⟩,⟨Z2059,Z5942,Z2059,Z2059⟩,⟨Z2879,Z7827,Z2879,Z2879⟩⟩,⟨⟨Z453,(R (R Z4757 u20 20) u84 84),Z453,Z453⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5273 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2238,Z6268,Z2238,Z2238⟩,(R u28 Z3081 28)⟩,⟨⟨Z612,Z4887,Z612,Z612⟩,⟨(R u65 Z1694 65),Z5544,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2415 63),Z6672,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,(R Z5047 u117 117),Z899,Z899⟩,⟨Z1925,Z5799,Z1925,Z1925⟩,⟨Z2671,Z7266,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4123 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z6028,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2927 u116 116)⟩,⟨⟨Z486,Z4777,Z486,Z486⟩,⟨(R u28 Z1410 28),Z5301,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2267 u36 36),Z6408,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u126 Z3201 126)⟩,⟨⟨Z657,(R (R Z4916 u20 20) u84 84),Z657,Z657⟩,⟨(R u100 Z1739 100),Z5578,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6726,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z943 u27 27),(R (R Z5070 u20 20) u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1975,(R (R Z5824 u109 109) u117 117),Z1975,Z1975⟩,⟨(R u62 Z2774 62),Z7508,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4182 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R (R Z5187 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨Z2163,Z6104,Z2163,Z2163⟩,(R u121 Z2955 121)⟩,⟨⟨(R u91 Z529 91),Z4819,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1498 u94 94),(R Z5365 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u100 Z2288 100),Z6484,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z723 7),Z4938,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z6878,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3858,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1060,(R (R Z5108 u20 20) u84 84),Z1060,Z1060⟩,⟨(R u71 Z2013 71),(R Z5848 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2825,(R Z7676 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),Z4666,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5228,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,Z6188,Z2200,Z2200⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u80 Z573 80),Z4866,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u91 Z1591 91),Z5388,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u62 Z2365 62),Z6592,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3341⟩,⟨⟨(R u80 Z797 80),Z4976,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u100 Z1846 100),Z5755,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2607 u116 116),(R Z6899 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5029 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5781,Z1893,Z1893⟩,⟨Z2656,Z7091,Z2656,Z2656⟩⟩,⟨⟨(R Z296 u69 69),Z3885,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1121,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1121,Z1121⟩,⟨(R u100 Z2067 100),Z5968,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2890,(R Z7835 u116 116),Z2890,Z2890⟩⟩,⟨⟨Z470,(R (R Z4761 u20 20) u84 84),Z470,Z470⟩,⟨(R u91 Z1378 91),Z5278,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2242,Z6284,Z2242,Z2242⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z621,Z4896,Z621,Z621⟩,⟨(R u65 Z1701 65),Z5549,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2434,Z6688,Z2434,Z2434⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z910,(R Z5052 u117 117),Z910,Z910⟩,⟨Z1931,Z5805,Z1931,Z1931⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7281 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4150 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5172 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z6036,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2939 57)⟩,⟨⟨Z490,Z4782,Z490,Z490⟩,⟨Z1447,Z5310,Z1447,Z1447⟩,⟨Z2272,Z6428,Z2272,Z2272⟩,(R u126 Z3207 126)⟩,⟨⟨(R u80 Z679 80),Z4921,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1744,(R Z5709 u109 109),Z1744,Z1744⟩,⟨(R u80 Z2489 80),Z6743,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5078 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5829 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2783 62),Z7535,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4282 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),Z5197,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2173,Z6124,Z2173,Z2173⟩,(R u121 Z2959 121)⟩,⟨⟨Z541,(R Z4851 u109 109),Z541,Z541⟩,⟨(R u62 Z1510 62),Z5371,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2313,Z6508,Z2313,Z2313⟩,Z3318⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4944 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1789 u36 36),Z5736,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2561,Z6885,Z2561,Z2561⟩,Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5112 u20 20) u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2021 71),(R Z5858 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2836 63),(R Z7721 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4737,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5232,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6212,Z2212,Z2212⟩,(R u57 Z3020 57)⟩,⟨⟨(R u80 Z579 80),Z4871,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z5395 u109 109),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u126 Z2388 126),Z6612,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3355⟩,⟨⟨(R u96 (R u80 Z801 80) 96),Z5005,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨(R u100 Z1853 100),Z5759,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2612 u116 116),Z6912,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,Z5012,Z811,Z811⟩,⟨(R (R u100 Z1865 100) u116 116),Z5768,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2621,(R Z6980 u116 116),Z2621,Z2621⟩⟩,⟨⟨Z268,Z3874,Z268,Z268⟩,⟨Z1079,(R (R Z5141 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2044,(R Z5869 u117 117),Z2044,Z2044⟩,⟨Z2858,(R Z7792 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z427 65),Z4744,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5264 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6232,Z2225,Z2225⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z596 u92 92),(R (R Z4879 u109 109) u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1668 1),Z5410,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2396 u109 109),Z6644,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z5037,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5791 u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R Z2661 u116 116),Z7167,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4014,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),(R (R Z5159 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2072,Z5996,Z2072,Z2072⟩,⟨Z2907,(R Z7844 u116 116),Z2907,Z2907⟩⟩,⟨⟨Z479,(R (R Z4766 u20 20) u84 84),Z479,Z479⟩,⟨(R u91 Z1387 91),(R (R Z5288 u109 109) u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2249,Z6360,Z2249,Z2249⟩,(R u62 Z3192 62)⟩,⟨⟨Z631,(R (R Z4907 u20 20) u84 84),Z631,Z631⟩,⟨Z1720,(R Z5561 u109 109),Z1720,Z1720⟩,⟨(R Z2452 u127 127),(R Z6704 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z915,(R (R Z5063 u20 20) u84 84),Z915,Z915⟩,⟨Z1957,Z5814,Z1957,Z1957⟩,⟨Z2735,(R Z7292 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4171 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z5178 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u109 109),Z6060,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z515,Z4793,Z515,Z515⟩,⟨Z1464,Z5333,Z1464,Z1464⟩,⟨Z2278,Z6452,Z2278,Z2278⟩,(R u63 Z3231 63)⟩,⟨⟨(R u80 Z693 80),(R Z4929 u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1752 100),Z5715,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2509 57),Z6761,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,(R (R Z5083 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z5838,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2792 62),(R Z7621 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4562,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1217 96),Z5202,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2186,Z6152,Z2186,Z2186⟩,(R u121 Z2964 121)⟩,⟨⟨(R u28 Z554 28),Z4857,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,Z5379,Z1553,Z1553⟩,⟨(R u62 Z2351 62),(R Z6528 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3324⟩,⟨⟨(R u71 Z748 71),Z4949,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1794 100),Z5744,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2582,Z6892,Z2582,Z2582⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z5016,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5772,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2632,(R Z7032 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z287,Z3878,Z287,Z287⟩,⟨Z1098,(R (R Z5145 u20 20) u84 84),Z1098,Z1098⟩,⟨(R Z2055 u36 36),Z5918,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2876 u127 127),(R Z7821 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z436,(R (R Z4751 u20 20) u84 84),Z436,Z436⟩,⟨(R u28 Z1302 28),(R Z5269 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,Z6252,Z2233,Z2233⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨Z605,Z4884,Z605,Z605⟩,⟨(R u1 Z1678 1),(R Z5538 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2407 63),Z6660,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z5043 u117 117),Z882,Z882⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5796,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z2665,(R Z7213 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z311 7),Z4058,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1137 7),(R (R Z5163 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,Z6016,Z2076,Z2076⟩,⟨Z2924,(R Z7852 u116 116),Z2924,Z2924⟩⟩,⟨⟨Z483,Z4774,Z483,Z483⟩,⟨(R (R u91 Z1391 91) u92 92),Z5295,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2258,Z6392,Z2258,Z2258⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R Z4913 u20 20) u84 84) u109 109),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1734 u36 36),Z5570,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2459,Z6713,Z2459,Z2459⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R (R Z5067 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1972,(R Z5820 u109 109),Z1972,Z1972⟩,⟨(R Z2743 u61 61),(R Z7393 u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z334,(R (R Z4178 u20 20) u84 84),Z334,Z334⟩,⟨(R u71 Z1174 71),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,Z6084,Z2159,Z2159⟩,(R u121 Z2952 121)⟩,⟨⟨(R u91 Z522 91),Z4816,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1495 u94 94),Z5337,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2283 100),Z6472,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z719 7),(R Z4933 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z5725 u109 109),Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z6858,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3835,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1049,(R (R Z5104 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z5844,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2815 126),Z7639,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4603,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1228 96),Z5206,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2194,Z6172,Z2194,Z2194⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z561,Z4862,Z561,Z561⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5384,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u62 Z2360 62),Z6580,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3333⟩,⟨⟨(R u96 (R u80 Z790 80) 96),Z4972,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1805,Z5750,Z1805,Z1805⟩,⟨Z2593,Z6896,Z2593,Z2593⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z5022,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5777,Z1879,Z1879⟩,⟨Z2651,Z7050,Z2651,Z2651⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨Z1108,(R (R Z5150 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u100 Z2061 100),Z5956,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2884,(R Z7828 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z456,(R (R Z4758 u20 20) u84 84),Z456,Z456⟩,⟨(R (R Z1337 u92 92) u94 94),Z5274,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2239,Z6272,Z2239,Z2239⟩,(R u28 Z3091 28)⟩,⟨⟨Z615,Z4891,Z615,Z615⟩,⟨(R u65 Z1695 65),Z5545,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2417 63),Z6676,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,Z5048,Z907,Z907⟩,⟨Z1926,Z5800,Z1926,Z1926⟩,⟨Z2677,Z7267,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4126 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6029,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2928⟩,⟨⟨Z487,Z4778,Z487,Z487⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z5305,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨Z2269,Z6416,Z2269,Z2269⟩,(R u126 Z3202 126)⟩,⟨⟨Z660,(R (R (R Z4917 u20 20) u84 84) u117 117),Z660,Z660⟩,⟨(R u100 Z1740 100),(R Z5581 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6728,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3801,Z87,Z87⟩,⟨(R u91 Z954 91),(R (R Z5071 u20 20) u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1976,(R Z5825 u109 109),Z1976,Z1976⟩,⟨(R u62 Z2777 62),(R Z7510 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4183 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1198,Z1198⟩,⟨Z2164,Z6108,Z2164,Z2164⟩,(R u121 Z2956 121)⟩,⟨⟨(R u91 Z531 91),(R Z4822 u117 117),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1499,Z5366,Z1499,Z1499⟩,⟨Z2291,(R Z6488 u116 116),Z2291,Z2291⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u7 Z725 7),Z4941,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1779,Z5733,Z1779,Z1779⟩,⟨(R u121 Z2548 121),Z6880,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3859,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1070 u69 69),(R (R Z5109 u20 20) u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2016 71),Z5850,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2826,Z7682,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4733 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5229,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2204,Z6192,Z2204,Z2204⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z574,(R Z4868 u109 109),Z574,Z574⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5390 u109 109),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u62 Z2367 62),Z6600,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3351⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4977,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u100 Z1848 100),Z5756,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2608 u116 116),Z6900,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5030 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5783 u117 117),Z1894,Z1894⟩,⟨Z2657,Z7155,Z2657,Z2657⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z3977 u20 20) u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1123 u94 94),(R (R Z5154 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2068 100),Z5976,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2897,Z7837,Z2897,Z2897⟩⟩,⟨⟨Z472,(R (R Z4762 u20 20) u84 84),Z472,Z472⟩,⟨(R u91 Z1381 91),Z5279,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2243,(R Z6288 u116 116),Z2243,Z2243⟩,(R Z3120 u92 92)⟩,⟨⟨Z623,(R Z4899 u117 117),Z623,Z623⟩,⟨(R u65 Z1703 65),(R Z5551 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6692,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z911 u84 84),Z5054,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1936,(R Z5807 u117 117),Z1936,Z1936⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7285 u116 116),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4154 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z5173 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z6040,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2940 57)⟩,⟨⟨Z491,Z4785,Z491,Z491⟩,⟨Z1450,Z5329,Z1450,Z1450⟩,⟨(R u100 Z2273 100),Z6432,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u80 Z680 80),Z4923,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1746,Z5710,Z1746,Z1746⟩,⟨(R u80 Z2493 80),Z6744,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5079 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z5830 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2786 62),Z7561,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4306,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1206 u32 32),Z5198,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2175,Z6128,Z2175,Z2175⟩,(R u121 Z2960 121)⟩,⟨⟨Z546,Z4852,Z546,Z546⟩,⟨(R u62 Z1518 62),Z5373,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2316 u61 61),Z6512,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3319⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4945,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1790 u36 36),(R Z5739 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2563,Z6887,Z2563,Z2563⟩,Z3582⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5113 u20 20) u84 84),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2022 71),Z5860,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2839 63),Z7727,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4740,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5233,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,Z6216,Z2219,Z2219⟩,(R u57 Z3021 57)⟩,⟨⟨Z581,(R Z4872 u117 117),Z581,Z581⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5398,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u126 Z2390 126),Z6620,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3357⟩,⟨⟨(R u80 Z802 80),Z5006,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u100 Z1855 100),(R Z5761 u109 109),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2613,(R Z6915 u116 116),Z2613,Z2613⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5013 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1866 100),Z5769,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2623,Z6988,Z2623,Z2623⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z1080,(R (R Z5142 u20 20) u84 84),Z1080,Z1080⟩,⟨(R Z2052 u36 36),Z5878,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7812,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4745,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5265,Z1288,Z1288⟩,⟨Z2226,Z6240,Z2226,Z2226⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z599,(R Z4880 u109 109),Z599,Z599⟩,⟨(R u1 Z1672 1),Z5415,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,(R Z6648 u116 116),Z2401,Z2401⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R Z5038 u117 117),Z859,Z859⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R Z5792 u109 109) u117 117),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R Z2662 u116 116),(R Z7168 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4018 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R (R Z5160 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u100 Z2073 100),Z6004,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2908,(R Z7849 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z480,Z4768,Z480,Z480⟩,⟨(R (R u91 Z1388 91) u92 92),(R Z5290 u109 109),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2252,Z6368,Z2252,Z2252⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z646 u69 69),(R (R Z4910 u20 20) u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1729,(R (R Z5562 u109 109) u117 117),Z1729,Z1729⟩,⟨(R (R Z2453 u109 109) u127 127),Z6705,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z916 u84 84),(R (R Z5064 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1963,(R Z5817 u109 109),Z1963,Z1963⟩,⟨Z2738,(R Z7318 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4173 u20 20) u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z517 u27 27),(R Z4795 u117 117),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1469 u61 61),Z5334,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u100 Z2279 100),Z6460,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z703 u94 94),Z4930,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1753 100),(R Z5721 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2512 57),Z6803,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3534⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨Z1044,(R (R (R Z5084 u20 20) u84 84) u117 117),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z5840,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2809 126),Z7622,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4582,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1222 96),Z5203,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2187,Z6160,Z2187,Z2187⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z555,Z4859,Z555,Z555⟩,⟨(R u63 Z1568 63),Z5380,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u62 Z2354 62),Z6532,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3325⟩,⟨⟨(R u71 Z749 71),Z4950,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1796 100),Z5745,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2585,Z6893,Z2585,Z2585⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R Z5017 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5774,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2633,Z7033,Z2633,Z2633⟩⟩,⟨⟨Z289,Z3879,Z289,Z289⟩,⟨Z1101,(R (R Z5146 u20 20) u84 84),Z1101,Z1101⟩,⟨(R Z2056 u36 36),Z5926,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7822,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z440,(R (R Z4752 u20 20) u84 84),Z440,Z440⟩,⟨Z1313,Z5270,Z1313,Z1313⟩,⟨Z2236,Z6260,Z2236,Z2236⟩,Z3071⟩,⟨⟨Z606,(R Z4885 u117 117),Z606,Z606⟩,⟨(R u65 Z1689 65),Z5540,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2411 63),Z6664,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3388⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3739,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z5044,Z895,Z895⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5797,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨Z2667,(R Z7236 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z314 7),Z4086,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2080,Z6020,Z2080,Z2080⟩,(R Z2925 u116 116)⟩,⟨⟨Z484,Z4775,Z484,Z484⟩,⟨(R (R u91 Z1392 91) u92 92),Z5296,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2261,Z6400,Z2261,Z2261⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z4914 u20 20) u84 84),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R Z1735 u36 36),Z5575,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2475 u64 64),Z6723,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5068 u20 20) u84 84),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1973,(R Z5821 u109 109),Z1973,Z1973⟩,⟨(R Z2744 u61 61),Z7394,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4179 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z5184 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2161,Z6092,Z2161,Z2161⟩,(R u121 Z2953 121)⟩,⟨⟨Z523,Z4817,Z523,Z523⟩,⟨(R Z1496 u94 94),Z5338,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2285 100),Z6476,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z720 7),Z4934,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z5727 u109 109),Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3840,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1050,(R (R Z5105 u20 20) u84 84),Z1050,Z1050⟩,⟨(R u71 Z2010 71),Z5845,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2816 126),(R Z7641 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z387,Z4614,Z387,Z387⟩,⟨(R Z1231 u84 84),Z5224,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2196,Z6180,Z2196,Z2196⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u28 Z562 28),Z4863,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5385,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u62 Z2362 62),Z6584,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3335⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4974,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1817,(R Z5753 u109 109),Z1817,Z1817⟩,⟨Z2596,Z6897,Z2596,Z2596⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5025 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z5779 u117 117),Z1885,Z1885⟩,⟨Z2652,(R Z7051 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R Z294 u69 69),Z3883,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1114,(R (R Z5151 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u100 Z2062 100),Z5960,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2885,(R Z7830 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z459,(R (R Z4759 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1339 u94 94),Z5275,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2240,Z6276,Z2240,Z2240⟩,(R Z3092 u64 64)⟩,⟨⟨Z618,Z4892,Z618,Z618⟩,⟨(R u65 Z1698 65),(R Z5547 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2423,Z6680,Z2423,Z2423⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,Z5049,Z908,Z908⟩,⟨Z1927,Z5802,Z1927,Z1927⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7276 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4134 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z6030,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2929 u116 116)⟩,⟨⟨Z488,(R Z4780 u117 117),Z488,Z488⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),(R Z5307 u117 117),(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,⟨(R u100 Z2270 100),Z6420,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z675 u16 16),(R (R Z4918 u20 20) u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u100 Z1741 100),(R Z5582 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2485,Z6731,Z2485,Z2485⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z958 91),(R (R Z5074 u20 20) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1977,(R Z5826 u109 109),Z1977,Z1977⟩,⟨(R u62 Z2780 62),Z7518,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4258,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5190 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2167,Z6116,Z2167,Z2167⟩,(R u121 Z2957 121)⟩,⟨⟨(R u91 Z535 91),Z4824,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u62 Z1507 62),(R Z5369 u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2304,Z6492,Z2304,Z2304⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4942,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1787 u36 36),(R Z5734 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2556 u117 117),(R Z6883 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3568⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3860,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5110 u20 20) u84 84),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),Z5855,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2827 63),(R Z7683 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u1 Z404 1),Z4734,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1268 121),Z5230,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6200,Z2207,Z2207⟩,Z3018⟩,⟨⟨Z576,Z4869,Z576,Z576⟩,⟨(R u96 Z1641 96),(R Z5391 u109 109),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u62 Z2368 62),Z6604,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3352⟩,⟨⟨(R u80 Z799 80),Z5002,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1849 100),(R Z5757 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2610 u116 116),Z6909,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R (R Z5032 u109 109) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R Z5784 u117 117),Z1895,Z1895⟩,⟨Z2658,(R Z7156 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z3978 u20 20) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1124 u94 94),(R (R Z5155 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2069 100),Z5980,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2899 u64 64),(R Z7838 u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z473,(R (R Z4763 u20 20) u84 84),Z473,Z473⟩,⟨(R u91 Z1384 91),Z5283,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2245,Z6292,Z2245,Z2245⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z624,Z4901,Z624,Z624⟩,⟨(R u65 Z1704 65),Z5552,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2449 u109 109),(R Z6696 u116 116),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z912 u84 84),(R (R Z5057 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1937,Z5809,Z1937,Z1937⟩,⟨Z2723,Z7287,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4162 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z6048,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2945 57)⟩,⟨⟨Z492,Z4788,Z492,Z492⟩,⟨Z1455,Z5330,Z1455,Z1455⟩,⟨Z2275,Z6436,Z2275,Z2275⟩,(R u63 Z3228 63)⟩,⟨⟨Z683,Z4926,Z683,Z683⟩,⟨(R u100 Z1749 100),Z5711,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u80 Z2498 80),Z6745,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,(R (R (R Z5080 u20 20) u84 84) u109 109),Z1027,Z1027⟩,⟨(R u7 Z1987 7),(R (R Z5832 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2787 62),(R Z7562 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4386,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5199,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2177,Z6136,Z2177,Z2177⟩,(R u121 Z2961 121)⟩,⟨⟨Z548,Z4853,Z548,Z548⟩,⟨(R u62 Z1519 62),(R Z5374 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2318 u61 61),Z6516,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3320⟩,⟨⟨(R u71 Z742 71),Z4946,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,Z5740,Z1791,Z1791⟩,⟨Z2572,Z6888,Z2572,Z2572⟩,Z3583⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z5138 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5863 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2842 63),(R Z7728 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4741,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5258,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2220,Z6220,Z2220,Z2220⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u80 Z583 80),Z4873,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1659,Z5400,Z1659,Z1659⟩,⟨(R u126 Z2391 126),Z6628,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3359⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z5008 u117 117),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u100 Z1857 100),(R Z5762 u109 109),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2616,Z6955,Z2616,Z2616⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41048 ok41048)
