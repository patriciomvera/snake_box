import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s21509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117010363385823272) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 7453151215494289850380) (lf 26940786663433) (lf 26940786663433)) (node (lf 118761551708308) (lf 108859033780294) (lf 118761551708308) (lf 118761551708308)) (lf 3211601)) (node (node (lf 109960827576452) (lf 8486457137089800208438) (lf 109960827576452) (lf 109960827576452)) (node (lf 1499191) (lf 7010438369321756573716) (lf 1499191) (lf 1499191)) (lf 1576312102153994270) (lf 117656804573195)) (node (node (lf 1220629) (lf 1117009263874310228) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 882806692101259286) (lf 1597507) (lf 1597507)) (lf 1859795) (lf 1035937874518523976)) (node (node (lf 1302559) (lf 7305631303900850290696) (lf 1302559) (lf 1302559)) (node (lf 119310502125705) (lf 7305793448880598712356) (lf 119310502125705) (lf 119310502125705)) (lf 3326223) (lf 8486403079600620503068))) (node (node (node (lf 1204359) (lf 963872580610506796) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 6125012663782550487052) (lf 26941055082509) (lf 26941055082509)) (lf 122610110881991) (lf 3424613)) (node (node (lf 85771571798154) (lf 102261292892218) (lf 85771571798154) (lf 85771571798154)) (node (lf 105015642742935) (lf 7969714097152671875092) (lf 105015642742935) (lf 105015642742935)) (lf 6913024067) (lf 5100601355)) (node (node (lf 118209782145171) (lf 5534653800828964536328) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505150531) (lf 7010483408616565243930) (lf 55530505150531) (lf 55530505150531)) (lf 7986798647) (lf 116555346771979)) (node (node (lf 12819095707) (lf 747672310303211528) (lf 12819095707) (lf 12819095707)) (node (lf 44535388872717) (lf 101166210727974) (lf 44535388872717) (lf 44535388872717)) (lf 3211559) (lf 963856089278496796))) (node (node (node (lf 2483134469) (lf 963886874261880876) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 7969732107153134878732) (lf 11745452199) (lf 11745452199)) (lf 9076798001593970114710) (lf 3285391)) (node (node (lf 1695903) (lf 1117002666804346952) (lf 1695903) (lf 1695903)) (node (lf 11584834534455803985946) (lf 7305793440084505690132) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 15504007367) (lf 116557292929068)) (node (node (lf 1261056275651919880) (lf 666607514862911496) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1630279) (lf 7969732118148251156512) (lf 1630279) (lf 1630279)) (lf 761917) (lf 900805692213231644)) (node (node (lf 2886000675) (lf 101164197216264) (lf 2886000675) (lf 2886000675)) (node (lf 13893198023) (lf 118759604551728) (lf 13893198023) (lf 13893198023)) (lf 3178801) (lf 900819985864507432))) (node (node (node (lf 188423) (lf 8486340043499488362550) (lf 188423) (lf 188423)) (node (lf 1466531) (lf 972854491231944716) (lf 1466531) (lf 1466531)) (lf 16711885013) (lf 3187075)) (node (node (lf 10805715081) (lf 116555346772044) (lf 10805715081) (lf 10805715081)) (node (lf 516155) (lf 7010501420816051503126) (lf 516155) (lf 516155)) (lf 13355938164155175485482) (lf 900822189115768890)) (node (node (lf 15944730714125) (lf 7231799291609604079624) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 828753601907441700) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3383707) (lf 1116978477548273692)) (node (node (lf 11074289796) (lf 891787500392595464) (lf 11074289796) (lf 11074289796)) (node (lf 14430134467) (lf 7305793463174249873470) (lf 14430134467) (lf 14430134467)) (lf 3506497) (lf 963880277192015912)))) (node (node (node (node (lf 155659) (lf 1117019159478976552) (lf 155659) (lf 155659)) (node (lf 1333091880732491784) (lf 666609718046916620) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1761367) (lf 3424597)) (node (node (lf 614411) (lf 9150548930943806783542) (lf 614411) (lf 614411)) (node (lf 11437260579116744491030) (lf 7969669061156398088212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14967038111) (lf 900805696441352220)) (node (node (lf 14295408787) (lf 1117010363385938006) (lf 14295408787) (lf 14295408787)) (node (lf 5570617411) (lf 7231979443291280621590) (lf 5570617411) (lf 5570617411)) (lf 991349) (lf 1117002666804314123)) (node (node (lf 6375612447) (lf 6272631650169745866760) (lf 6375612447) (lf 6375612447)) (node (lf 13490495625) (lf 101166210220070) (lf 13490495625) (lf 13490495625)) (lf 3490073) (lf 963856087936237596))) (node (node (node (lf 1335435) (lf 109956263641132) (lf 1335435) (lf 1335435)) (node (lf 11068316684945203691532) (lf 7231817308207136849932) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 135804250415255) (lf 3359079)) (node (node (lf 81605370723245044590002182) (lf 954865382698156090) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 828753600833699860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1603345245797105700) (lf 9060515880)) (node (node (lf 963870386419851398) (lf 6272523563778688778248) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55531042086981) (lf 828753601236353050) (lf 55531042086981) (lf 55531042086981)) (lf 16577781975) (lf 126450683117579)) (node (node (lf 14966841503) (lf 7231889363602151653384) (lf 14966841503) (lf 14966841503)) (node (lf 12249052440094493409292) (lf 7969849215037097885734) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 3326247) (lf 1116978477548732444))) (node (node (node (lf 9463472261) (lf 117654455762988) (lf 9463472261) (lf 9463472261)) (node (lf 3288719405) (lf 7453232280287582666764) (lf 3288719405) (lf 3288719405)) (lf 5973401685) (lf 3359091)) (node (node (lf 1140957193) (lf 954873079279550536) (lf 1140957193) (lf 1140957193)) (node (lf 104466155454634) (lf 7969885233938512265236) (lf 104466155454634) (lf 104466155454634)) (lf 15503777959) (lf 9060515884)) (node (node (lf 85231410240267290920763402) (lf 7305577260705321746440) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98530627489893313900199942) (lf 7305658338692754096160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 210014640652350) (lf 1035913683047612444)) (node (node (lf 11476967587) (lf 855758701360300040) (lf 11476967587) (lf 11476967587)) (node (lf 12396576851988690042896) (lf 972881979022753840) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3408183) (lf 1035927976698888232))) (node (node (node (lf 1237127) (lf 7822320307239519846454) (lf 1237127) (lf 1237127)) (node (lf 12282388627) (lf 855760900383555596) (lf 12282388627) (lf 12282388627)) (lf 14967005387) (lf 3416479)) (node (node (lf 1812127763) (lf 126450683117644) (lf 1812127763) (lf 1812127763)) (node (lf 105015911309471) (lf 747680004737122326) (lf 105015911309471) (lf 105015911309471)) (lf 7449927759) (lf 102261695397899)) (node (node (lf 85837127663781805736280084) (lf 675614718278418440) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 40136939708425) (lf 7969741127546529169444) (lf 40136939708425) (lf 40136939708425)) (lf 3293449) (lf 819740900799725596)) (node (node (lf 88858040197222780681601030) (lf 74774173319176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132995625029) (lf 7969885257028256448574) (lf 51132995625029) (lf 51132995625029)) (lf 3227973) (lf 1117002666804314152)))) (node (node (node (node (lf 548883) (lf 100060658843692) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 675616913140924428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 52232641470535) (lf 3359063)) (node (node (lf 1663115) (lf 1035927976967716918) (lf 1663115) (lf 1663115)) (node (lf 101717107957927) (lf 7453178241490100633620) (lf 101717107957927) (lf 101717107957927)) (lf 1818784) (lf 85769020735499)) (node (node (lf 954848892909928580) (lf 1117019159478976612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161584323) (lf 7305793441184017317910) (lf 14161584323) (lf 14161584323)) (lf 991351) (lf 6711509003)) (node (node (lf 4228112407) (lf 7305649318299359805448) (lf 4228112407) (lf 4228112407)) (node (lf 12175202411205714526218) (lf 972868784883105830) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3277083) (lf 1116978477548535836))) (node (node (node (lf 1597603) (lf 1035937872303685676) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 7969687071156861091852) (lf 3288719399) (lf 3288719399)) (lf 122609976533143) (lf 3539303)) (node (node (lf 1433745) (lf 1116994970223149114) (lf 1433745) (lf 1433745)) (node (lf 9076653868811560468630) (lf 765693303735009300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61029808365607) (lf 136347495235591)) (node (node (lf 2214780937) (lf 7453115184498247565320) (lf 2214780937) (lf 2214780937)) (node (lf 117111478853827) (lf 7231889373497756303386) (lf 117111478853827) (lf 117111478853827)) (lf 1693419988264583256) (lf 126450951569419)) (node (node (lf 270365) (lf 855758700152225800) (lf 270365) (lf 270365)) (node (lf 6376005711) (lf 891803991053746214) (lf 6376005711) (lf 6376005711)) (lf 3260715) (lf 100059182366760))) (node (node (node (lf 10000375941) (lf 136347495727148) (lf 10000375941) (lf 10000375941)) (node (lf 3288702993) (lf 7453250294686092181516) (lf 3288702993) (lf 3288702993)) (lf 8120901717) (lf 3252619)) (node (node (lf 2214731785) (lf 963880278534307912) (lf 2214731785) (lf 2214731785)) (node (lf 499771) (lf 999880487445594132) (lf 499771) (lf 499771)) (lf 2040039) (lf 136348502523948)) (node (node (lf 10537361555) (lf 8191020976244990836744) (lf 10537361555) (lf 10537361555)) (node (lf 118211393167559) (lf 855785095008075808) (lf 118211393167559) (lf 118211393167559)) (lf 3219847) (lf 837755296490553372)) (node (node (lf 12013854883) (lf 882780299124572168) (lf 12013854883) (lf 12013854883)) (node (lf 1728595) (lf 882809992917844030) (lf 1728595) (lf 1728595)) (lf 3359035) (lf 102259682132008))) (node (node (node (lf 4899020805) (lf 900819988146356278) (lf 4899020805) (lf 4899020805)) (node (lf 12416606357) (lf 882782498147827724) (lf 12416606357) (lf 12416606357)) (lf 14899888282) (lf 3539325)) (node (node (lf 10403094675) (lf 1117019159478976588) (lf 10403094675) (lf 10403094675)) (node (lf 105015844126878) (lf 7305658333195195957270) (lf 105015844126878) (lf 105015844126878)) (lf 974899) (lf 954873077803057159)) (node (node (lf 88521223397525) (lf 693629112627183624) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933703852101) (lf 855774093315014692) (lf 48933703852101) (lf 48933703852101)) (lf 3244301) (lf 837755297698627612)) (node (node (lf 127005875298467) (lf 6051198665889813790732) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726248130400632852) (lf 7969885260326791331908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293511) (lf 7114162216)))) (node (node (node (node (lf 1138821) (lf 1116992771199516716) (lf 1138821) (lf 1138821)) (node (lf 102266058326154) (lf 7305586270103599759372) (lf 102266058326154) (lf 102266058326154)) (lf 103367511432038939215151174) (lf 3342687)) (node (node (lf 81000833945388945089052676) (lf 7822320309438543102010) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802505339063) (lf 7010483405318030360596) (lf 135802505339063) (lf 135802505339063)) (lf 6913040483) (lf 100059182333963)) (node (node (lf 3691241495) (lf 891787500862357512) (lf 3691241495) (lf 3691241495)) (node (lf 15235342531) (lf 891795194960723990) (lf 15235342531) (lf 15235342531)) (lf 974951) (lf 963886877550231636)) (node (node (lf 10805829783) (lf 828753600028393480) (lf 10805829783) (lf 10805829783)) (node (lf 44535388921925) (lf 909828290939273254) (lf 44535388921925) (lf 44535388921925)) (lf 3522845) (lf 954848890023739420))) (node (node (node (lf 1409359877) (lf 6711509036) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 7453205258689818394636) (lf 4228243499) (lf 4228243499)) (lf 8191327264458147414166) (lf 3457387)) (node (node (lf 1302663) (lf 963880277192048712) (lf 1302663) (lf 1302663)) (node (lf 34638576115755) (lf 7231979442191768993812) (lf 34638576115755) (lf 34638576115755)) (lf 13208400242012121219142) (lf 109960223064108)) (node (node (lf 5972959253) (lf 5682263782215928414216) (lf 5972959253) (lf 5972959253)) (node (lf 109964384813188) (lf 882790194729222170) (lf 109964384813188) (lf 109964384813188)) (lf 16712130777) (lf 136347495776267)) (node (node (lf 10805813393) (lf 972852292208689160) (lf 10805813393) (lf 10805813393)) (node (lf 7449731147) (lf 972870983906361386) (lf 7449731147) (lf 7449731147)) (lf 3391789) (lf 117653515894824))) (node (node (node (lf 13221666949) (lf 7379535399074901999670) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 882782497342357516) (lf 3959873587) (lf 3959873587)) (lf 136903762043093) (lf 3449251)) (node (node (lf 5436088337) (lf 1117002666804592712) (lf 5436088337) (lf 5436088337)) (node (lf 499741) (lf 7969714098252183502870) (lf 499741) (lf 499741)) (lf 61030076604459) (lf 100064618446902)) (node (node (lf 1286173) (lf 6124994647185017716744) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 7969849211738563002400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 3350935) (lf 963856087935975452)) (node (node (lf 1351717) (lf 7453376393276635529224) (lf 1351717) (lf 1351717)) (node (lf 1745107) (lf 891820490707484740) (lf 1745107) (lf 1745107)) (lf 3375425) (lf 102261695397928))) (node (node (node (lf 900799099506311300) (lf 100062269636662) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12349489300) (lf 6051207677487115059220) (lf 12349489300) (lf 12349489300)) (lf 6241820749) (lf 3441023)) (node (node (lf 12013723795) (lf 963886875604074580) (lf 12013723795) (lf 12013723795)) (node (lf 175926021685296) (lf 855766396733620246) (lf 175926021685296) (lf 175926021685296)) (lf 13651122103079349665842) (lf 963880280480464968)) (node (node (lf 87971467575444) (lf 6125039683181291503624) (lf 87971467575444) (lf 87971467575444)) (node (lf 119310502125765) (lf 7231979450987862016036) (lf 119310502125765) (lf 119310502125765)) (lf 3211535) (lf 900805692481929244)) (node (node (lf 1035927981531652230) (lf 828743704692031500) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307530389) (lf 999906875724660804) (lf 119311307530389) (lf 119311307530389)) (lf 3391821) (lf 1035944469373550632))))) (node (node (node (node (node (lf 90117) (lf 126450683117608) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 666609716033650700) (lf 26940786647049) (lf 26940786647049)) (node (lf 972894631594852500) (lf 111058057035850) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244369)) (node (node (lf 106507) (lf 954863183674900534) (lf 106507) (lf 106507)) (node (lf 30239992635415) (lf 7231799298206673846292) (lf 30239992635415) (lf 30239992635415)) (lf 1827031) (lf 85770966990876)) (node (node (lf 5704491029) (lf 9150621005030519259220) (lf 5704491029) (lf 5704491029)) (node (lf 4765294659) (lf 891813891356016662) (lf 4765294659) (lf 4765294659)) (lf 1859763) (lf 109958276907019)) (node (node (lf 2214846491) (lf 720650712538939400) (lf 2214846491) (lf 2214846491)) (node (lf 13490512009) (lf 882795692287361060) (lf 13490512009) (lf 13490512009)) (lf 3227927) (lf 900805694495195164))) (node (node (node (lf 1335431) (lf 102261292744748) (lf 1335431) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 6272586616372495335436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 122610110881943) (lf 3457381)) (node (node (lf 85771370446980) (lf 102261695545402) (lf 85771370446980) (lf 85771370446980)) (node (lf 135802505322647) (lf 6272631656766815633428) (lf 135802505322647) (lf 135802505322647)) (lf 15504007363) (lf 116557292929064)) (node (node (lf 819742003734659206) (lf 5682227753418909384712) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734412161093) (lf 7231844337501482516506) (lf 46734412161093) (lf 46734412161093)) (lf 7986667575) (lf 1117009264881107028)) (node (node (lf 14966579355) (lf 7969741112153366380552) (lf 14966579355) (lf 14966579355)) (node (lf 51132727140365) (lf 7231979452087373643814) (lf 51132727140365) (lf 51132727140365)) (lf 3227943) (lf 9150548916650155622428))) (node (node (node (lf 4630618117) (lf 116554944118828) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 828753600296828940) (lf 12819226795) (lf 12819226795)) (lf 1777753) (lf 3309935)) (node (node (lf 1695919) (lf 7896161336625625464904) (lf 1695919) (lf 1695919)) (node (lf 11584825526706189451290) (lf 7453367392674450538516) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15504007335) (lf 116553870049291)) (node (node (lf 1261056276323024904) (lf 828743704423596040) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 56630687899719) (lf 747685502295261216) (lf 56630687899719) (lf 56630687899719)) (lf 208914994659388) (lf 85767007567900)) (node (node (lf 3422871587) (lf 972878683709308936) (lf 3422871587) (lf 3422871587)) (node (lf 14966972619) (lf 882809985133166640) (lf 14966972619) (lf 14966972619)) (lf 3309873) (lf 100060658843688))) (node (node (node (lf 319495) (lf 837769593363054646) (lf 319495) (lf 319495)) (node (lf 1466515) (lf 855785093665898508) (lf 1466515) (lf 1466515)) (lf 136903762026697) (lf 3219847)) (node (node (lf 87970662154376) (lf 1117009263874179148) (lf 87970662154376) (lf 87970662154376)) (node (lf 516151) (lf 7305649325995941199894) (lf 516151) (lf 516151)) (lf 7449960551) (lf 900822189384204346)) (node (node (lf 18143888187405) (lf 7305586267904576503816) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 7231871364596804927524) (lf 1646665) (lf 1646665)) (lf 3178761) (lf 6863008536317934354460)) (node (node (lf 1368103) (lf 909801896888844296) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 882809985938522174) (lf 14430134419) (lf 14430134419)) (lf 3522881) (lf 109957874253864)))) (node (node (node (node (lf 286731) (lf 136347495776296) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 5682272791614206427148) (lf 1400875) (lf 1400875)) (lf 52232775721031) (lf 3473749)) (node (node (lf 1155211) (lf 1035927976699265078) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 7010456383720266088468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14967054497) (lf 900805692213133323)) (node (node (lf 10537312389) (lf 1035945569153761366) (lf 10537312389) (lf 10537312389)) (node (lf 6644359235) (lf 7305766419586253045782) (lf 6644359235) (lf 6644359235)) (lf 958565) (lf 116557292929100)) (node (node (lf 2080595991) (lf 738665108900970504) (lf 2080595991) (lf 2080595991)) (node (lf 14564270217) (lf 855775192826642470) (lf 14564270217) (lf 14564270217)) (lf 3162395) (lf 85768618475548))) (node (node (node (lf 1597579) (lf 954873077803057196) (lf 1597579) (lf 1597579)) (node (lf 11068316686594672459788) (lf 7305604284502109274124) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 122609976631495) (lf 3408231)) (node (node (lf 1187979) (lf 9150539925943575281722) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925142) (lf 7010510426915794632724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13134604253569890156580) (lf 6711214091)) (node (node (lf 2214780949) (lf 630578717843881992) (lf 2214780949) (lf 2214780949)) (node (lf 55530505150469) (lf 7305658335394219212826) (lf 55530505150469) (lf 55530505150469)) (lf 16577781943) (lf 7114358795)) (node (node (lf 1318945) (lf 7305676339897124077576) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 7305793449980110340134) (lf 1695823) (lf 1695823)) (lf 3424553) (lf 1035913683316555804))) (node (node (node (lf 10000343173) (lf 1117010363385823276) (lf 10000343173) (lf 10000343173)) (node (lf 3288719401) (lf 8191102043237306908684) (lf 3288719401) (lf 3288719401)) (lf 5973401673) (lf 3391859)) (node (node (lf 2214731789) (lf 9150539933640156676168) (lf 2214731789) (lf 2214731789)) (node (lf 104466155454618) (lf 8191246162823429537812) (lf 104466155454618) (lf 104466155454618)) (lf 127008828350631) (lf 6711246859)) (node (node (lf 10404098780955983101962) (lf 7453151213295266594824) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 98531217785703672605851654) (lf 747685504442744864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 210014640521278) (lf 85769020833820)) (node (node (lf 12013838499) (lf 7969849198544423469064) (lf 12013838499) (lf 12013838499)) (node (lf 1513254010252525584) (lf 891820483057057840) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3424567) (lf 100062672109608))) (node (node (node (lf 1368199) (lf 7896107283534492270646) (lf 1368199) (lf 1368199)) (node (lf 12550824099) (lf 7969849200743446724620) (lf 12550824099) (lf 12550824099)) (lf 14966939803) (lf 3441021)) (node (node (lf 3422740499) (lf 7114358860) (lf 3422740499) (lf 3422740499)) (node (lf 860289795624386718) (lf 828753600967917590) (lf 860289795624386718) (lf 860289795624386718)) (lf 7449927727) (lf 1116994971229945914)) (node (node (lf 85837127663781805736280076) (lf 6051225685288554807304) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933703852103) (lf 7010528450110397169700) (lf 48933703852103) (lf 48933703852103)) (lf 3326217) (lf 819740901202378780)) (node (node (lf 88859811084653856798556166) (lf 5534689831825006821388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51133264076869) (lf 972881979022901310) (lf 51133264076869) (lf 51133264076869)) (lf 3162439) (lf 116553870311464)))) (node (node (node (node (lf 548899) (lf 954863182198259756) (lf 548899) (lf 548899)) (node (lf 102816082649251) (lf 828744804203675660) (lf 102816082649251) (lf 102816082649251)) (lf 47834326425623) (lf 3211615)) (node (node (lf 1155085) (lf 9150620988537844842550) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 693635711844433940) (lf 101717107957911) (lf 101717107957911)) (lf 14899937440) (lf 1116978478555529244)) (node (node (lf 1237015) (lf 136347495776356) (lf 1237015) (lf 1237015)) (node (lf 15235326147) (lf 7453367393773962166294) (lf 15235326147) (lf 15235326147)) (lf 8121147495) (lf 126450682920971)) (node (node (lf 6375596055) (lf 738665111048454152) (lf 6375596055) (lf 6375596055)) (node (lf 99740291179273090748661770) (lf 855785095410728998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3391773) (lf 7896161312436369653788))) (node (node (node (lf 7158066364012550996100) (lf 109958276907052) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 7010483400919983849484) (lf 4228259887) (lf 4228259887)) (lf 135804653068439) (lf 3359083)) (node (node (lf 1695889) (lf 9150620990736868098106) (lf 1695889) (lf 1695889)) (node (lf 16711622839) (lf 855765297221992468) (lf 16711622839) (lf 16711622839)) (lf 56631493189671) (lf 136348502523944)) (node (node (lf 5972959255) (lf 630578719991365640) (lf 5972959255) (lf 5972959255)) (node (lf 117111478853765) (lf 7969759136447480545306) (lf 117111478853765) (lf 117111478853765)) (lf 206716307161204) (lf 1117019160485757030)) (node (node (lf 2214830097) (lf 882780298319101960) (lf 2214830097) (lf 2214830097)) (node (lf 7449747535) (lf 8191246172719034187814) (lf 7449747535) (lf 7449747535)) (lf 3309867) (lf 102258474057768))) (node (node (node (lf 11074117765) (lf 126450951569452) (lf 11074117765) (lf 11074117765)) (node (lf 3288670225) (lf 765688907835981836) (lf 3288670225) (lf 3288670225)) (lf 8120901705) (lf 3375481)) (node (node (lf 3288473609) (lf 9150548940839411433544) (lf 3288473609) (lf 3288473609)) (node (lf 4094124077) (lf 7305604289999667413014) (lf 4094124077) (lf 4094124077)) (lf 1892553) (lf 136347495268363)) (node (node (lf 12550643867) (lf 666607519023661064) (lf 12550643867) (lf 12550643867)) (node (lf 127007486189767) (lf 882806692772347936) (lf 127007486189767) (lf 127007486189767)) (lf 3227907) (lf 900805692213264412)) (node (node (lf 15235080355) (lf 7969876220142187741192) (lf 15235080355) (lf 15235080355)) (node (lf 5839167571) (lf 891817192172601406) (lf 5839167571) (lf 5839167571)) (lf 3391803) (lf 954865381221548072))) (node (node (node (lf 4899282953) (lf 9150485880549023481910) (lf 4899282953) (lf 4899282953)) (node (lf 12013838485) (lf 891789697402585100) (lf 12013838485) (lf 12013838485)) (lf 14899822746) (lf 3359103)) (node (node (lf 12013707411) (lf 136347495776332) (lf 12013707411) (lf 12013707411)) (node (lf 105015575691422) (lf 747680006884605974) (lf 105015575691422) (lf 105015575691422)) (lf 811091) (lf 954873081225707592)) (node (node (lf 88521223397517) (lf 7305604282303086018568) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120437257) (lf 891802890870849572) (lf 44535120437257) (lf 44535120437257)) (lf 3293453) (lf 837755299309240348)) (node (node (lf 819750800901554310) (lf 6124985642184786214924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974708232082422267924) (lf 8191246189211708604484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3342663) (lf 136347495530536)))) (node (node (node (node (lf 1204357) (lf 900822184887795756) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 7453160222693544607756) (lf 26941055131685) (lf 26941055131685)) (lf 122610110882003) (lf 3514795)) (node (node (lf 81000834017446539126980612) (lf 900822186766958650) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 7231844334202947633172) (lf 101717107859607) (lf 101717107859607)) (lf 7181475939) (lf 109960223064104)) (node (node (lf 5838725143) (lf 909801899371872264) (lf 5838725143) (lf 5838725143)) (node (lf 14161633475) (lf 8191246163922941165590) (lf 14161633475) (lf 14161633475)) (lf 974935) (lf 116557293060180)) (node (node (lf 12819112095) (lf 7231871349203642138632) (lf 12819112095) (lf 12819112095)) (node (lf 44535388921869) (lf 101166210482214) (lf 44535388921869) (lf 44535388921869)) (lf 3195173) (lf 9150539909450900865052))) (node (node (node (lf 2483101701) (lf 126450682921004) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 720652911562194956) (lf 4228243495) (lf 4228243495)) (lf 9076798002144061571222) (lf 3506539)) (node (node (lf 1433735) (lf 109957874286664) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 7305766418486741418004) (lf 34638576050203) (lf 34638576050203)) (lf 13208400242012121219110) (lf 109955994976267)) (node (node (lf 5972860937) (lf 5903624711100845686792) (lf 5972860937) (lf 5972860937)) (node (lf 954873085387358340) (lf 7969903251635556663322) (lf 954873085387358340) (lf 954873085387358340)) (lf 16712130745) (lf 85764860084252)) (node (node (lf 88521290514576) (lf 855785093397463048) (lf 88521290514576) (lf 88521290514576)) (node (lf 6375989319) (lf 7305793452179133595690) (lf 6375989319) (lf 6375989319)) (lf 3440941) (lf 6711246888))) (node (node (node (lf 13221798021) (lf 7822257256844736544822) (lf 13221798021) (lf 13221798021)) (node (lf 11289668611578869858322) (lf 891789696731316236) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 14564384969) (lf 3473785)) (node (node (lf 5436219409) (lf 963886874261880908) (lf 5436219409) (lf 5436219409)) (node (lf 4094009373) (lf 6125057705276382412822) (lf 4094009373) (lf 4094009373)) (lf 1630363545429098570) (lf 954863185621057590)) (node (node (lf 18143888236565) (lf 675614714117668872) (lf 18143888236565) (lf 18143888236565)) (node (lf 8486430125394151096454) (lf 7305793446681575456800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3449251) (lf 85768618213404)) (node (node (lf 55528088969251) (lf 891787498379329544) (lf 55528088969251) (lf 55528088969251)) (node (lf 14295916739) (lf 107764488208452) (lf 14295916739) (lf 14295916739)) (lf 3408193) (lf 1116994970222805032))) (node (node (node (lf 900799099506311300) (lf 1116992771199696950) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101167016476820) (lf 6124994653782087483412) (lf 101167016476820) (lf 101167016476820)) (lf 6241820701) (lf 3473791)) (node (node (lf 14161207443) (lf 9150548947436481200212) (lf 14161207443) (lf 14161207443)) (node (lf 175926021685280) (lf 891795194289455126) (lf 175926021685280) (lf 175926021685280)) (lf 2023651) (lf 109957874253831)) (node (node (lf 87971467575436) (lf 720650710391455752) (lf 87971467575436) (lf 87971467575436)) (node (lf 13490512069) (lf 7305766427282834440228) (lf 13490512069) (lf 13490512069)) (lf 3244303) (lf 7822320292945868685340)) (node (node (lf 8486322024707295297670) (lf 7010429357724455305228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117112149942421) (lf 909835981749305414) (lf 117112149942421) (lf 117112149942421)) (lf 3457357) (lf 116555346772008))))) (node (node (node (node (node (lf 286725) (lf 7114358824) (lf 286725) (lf 286725)) (node (lf 1333091880732508196) (lf 7969660049559096819724) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 117112082825364) (lf 118754638495824) (lf 117112082825364) (lf 117112082825364)) (lf 3342673)) (node (node (lf 221195) (lf 9150539923744552026166) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 7305586274501646270484) (lf 34638307581975) (lf 34638307581975)) (lf 1827023) (lf 85764591550475)) (node (node (lf 5704425477) (lf 1117009263874359380) (lf 5704425477) (lf 5704425477)) (node (lf 5033730115) (lf 101165136740374) (lf 5033730115) (lf 5033730115)) (lf 1728691) (lf 1117002666804314119)) (node (node (lf 2214846487) (lf 7969714090555602108424) (lf 2214846487) (lf 2214846487)) (node (lf 14564270277) (lf 891802891542118436) (lf 14564270277) (lf 14564270277)) (lf 3277079) (lf 9150485866255372320796))) (node (node (node (lf 1597575) (lf 102261695397932) (lf 1597575) (lf 1597575)) (node (lf 11068316686594672508964) (lf 693631311650439180) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 135804250415303) (lf 3506533)) (node (node (lf 253969) (lf 1116994970222952506) (lf 253969) (lf 253969)) (node (lf 135801968320663) (lf 738671705970737172) (lf 135801968320663) (lf 135801968320663)) (lf 15504007331) (lf 116553870016523)) (node (node (lf 963857191810515078) (lf 6051162634893771505672) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55530505183301) (lf 7305631313796454940698) (lf 55530505183301) (lf 55530505183301)) (lf 16712130775) (lf 1035945571099918422)) (node (node (lf 12819095703) (lf 8191102041038283653128) (lf 12819095703) (lf 12819095703)) (node (lf 51132458639373) (lf 7305766428382346068006) (lf 51132458639373) (lf 51132458639373)) (lf 3260711) (lf 1035913683048103964))) (node (node (node (lf 4630683653) (lf 116555346772012) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 7010510422517748121612) (lf 12819226791) (lf 12819226791)) (lf 48934106603593) (lf 3342703)) (node (node (lf 7600842271574581133446) (lf 954873078876897352) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911276715) (lf 882786896194338836) (lf 105015911276715) (lf 105015911276715)) (lf 16577781959) (lf 117656804573228)) (node (node (lf 1261056276323008520) (lf 7010429355525432049672) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 56630687883331) (lf 828753601639006240) (lf 56630687883331) (lf 56630687883331)) (lf 7449862207) (lf 954848888546983964)) (node (node (lf 6644097059) (lf 7231979435594699227144) (lf 6644097059) (lf 6644097059)) (node (lf 14966972615) (lf 891817184522125360) (lf 14966972615) (lf 14966972615)) (lf 3195187) (lf 954863182198259752))) (node (node (node (lf 581639) (lf 9150422830154240180278) (lf 581639) (lf 581639)) (node (lf 12550856883) (lf 7231979437793722482700) (lf 12550856883) (lf 12550856883)) (lf 16711885001) (lf 3375485)) (node (node (lf 1204243) (lf 117654455763020) (lf 1204243) (lf 1204243)) (node (lf 4228341815) (lf 738672807629848598) (lf 4228341815) (lf 4228341815)) (lf 7449960527) (lf 963872583899070522)) (node (node (lf 51129505521677) (lf 675614716265152520) (lf 51129505521677) (lf 51129505521677)) (node (lf 44535120453701) (lf 7305658340891777351716) (lf 44535120453701) (lf 44535120453701)) (lf 3211529) (lf 7379517370382741323804)) (node (node (lf 56628540153895) (lf 972852292208951304) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728659) (lf 7969876249829001691198) (lf 1728659) (lf 1728659)) (lf 3547567) (lf 1035937872303685672)))) (node (node (node (node (lf 548875) (lf 837769590141796396) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 6051207673089068548108) (lf 58827831877675) (lf 58827831877675)) (lf 52232775720983) (lf 3490133)) (node (node (lf 1269899) (lf 100062672486454) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578646) (lf 7231817312605183361044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1818840) (lf 85768618082315)) (node (node (lf 14295474325) (lf 9150621006130030886998) (lf 14295474325) (lf 14295474325)) (node (lf 13356277955) (lf 855766397941694486) (lf 13356277955) (lf 13356277955)) (lf 958549) (lf 117656804573260)) (node (node (lf 4228112411) (lf 828752500516749320) (lf 4228112411) (lf 4228112411)) (node (lf 972888033719779464) (lf 891803990382477350) (lf 972888033719779464) (lf 972888033719779464)) (lf 3195163) (lf 1035913683047907356))) (node (node (node (lf 1335443) (lf 963880277192015916) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 7453178237092054122508) (lf 1433647) (lf 1433647)) (lf 122609976631447) (lf 3424615)) (node (node (lf 1187975) (lf 9150548933142830039098) (lf 1187975) (lf 1187975)) (node (lf 9076626847213796245654) (lf 7305658332095684329492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1603345245796859940) (lf 126452897726504)) (node (node (lf 1543675913) (lf 7231754255613330292744) (lf 1543675913) (lf 1543675913)) (node (lf 97926090784102505085681668) (lf 8191102050933888303130) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577650871) (lf 136348502524004)) (node (node (lf 2214846493) (lf 765686710825992200) (lf 2214846493) (lf 2214846493)) (node (lf 5436465227) (lf 882796791798988838) (lf 5436465227) (lf 5436465227)) (lf 3457321) (lf 9150620974244193681436))) (node (node (node (lf 11074084997) (lf 126450683117612) (lf 11074084997) (lf 11074084997)) (node (lf 3288703017) (lf 7010528436916257636364) (lf 3288703017) (lf 3288703017)) (lf 8120901719) (lf 3424627)) (node (node (lf 3288473613) (lf 963880278131654728) (lf 3288473613) (lf 3288473613)) (node (lf 104466155389082) (lf 909808493958610964) (lf 104466155389082) (lf 104466155389082)) (lf 135805189808295) (lf 126452897726508)) (node (node (lf 10404224882845061103626) (lf 666607517010395144) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 98531217821735768226848774) (lf 101165807566880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3187075) (lf 1116978477548240924)) (node (node (lf 15235063971) (lf 7305793433487435923464) (lf 15235063971) (lf 15235063971)) (node (lf 1513254010252492816) (lf 107757508788272) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3473719) (lf 1116992771199516712))) (node (node (node (lf 1630343) (lf 900819987743703094) (lf 1630343) (lf 1630343)) (node (lf 12550824083) (lf 8191210129628363997196) (lf 12550824083) (lf 12550824083)) (lf 14161633435) (lf 3473789)) (node (node (lf 5570224147) (lf 136347495727180) (lf 5570224147) (lf 5570224147)) (node (lf 105015844192430) (lf 7010510428015306260502) (lf 105015844192430) (lf 105015844192430)) (lf 13503516619794991923246) (lf 109960223096904)) (node (node (lf 85837127663780156267462668) (lf 6125012661583527231496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535120453641) (lf 7969759141945038684196) (lf 44535120453641) (lf 44535120453641)) (lf 3178765) (lf 9150404801462079504412)) (node (node (lf 88859811120685952419553286) (lf 5682263784414951669772) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933972254741) (lf 7453376426261984362564) (lf 48933972254741) (lf 48933972254741)) (lf 3211591) (lf 6711509032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100062269456428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 7010438364923710062604) (lf 837765199679471754) (lf 837765199679471754)) (lf 52232641372183) (lf 3277151)) (node (node (lf 42334217805837) (lf 1116992771199942710) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091751) (lf 6125039689778361270292) (lf 105015777091751) (lf 105015777091751)) (lf 1769632) (lf 1116978477548142603)) (node (node (lf 3691175955) (lf 1117019159479009382) (lf 3691175955) (lf 3691175955)) (node (lf 13624729795) (lf 882787995705966614) (lf 13624729795) (lf 13624729795)) (lf 8121147479) (lf 7114162187)) (node (node (lf 6375858207) (lf 7969732104954111623176) (lf 6375858207) (lf 6375858207)) (node (lf 12175328513094792527882) (lf 882806693175001126) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3440925) (lf 954848889621086236))) (node (node (node (lf 1089541) (lf 1117002666804314156) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 7231844329804901122060) (lf 7449485359) (lf 7449485359)) (lf 135804116066455) (lf 3391851)) (node (node (lf 1302667) (lf 1116994970223198266) (lf 1302667) (lf 1302667)) (node (lf 16644513974) (lf 855785094202769428) (lf 16644513974) (lf 16644513974)) (lf 61029808136231) (lf 136347495235595)) (node (node (lf 5972877321) (lf 7969624018563054534664) (lf 5972877321) (lf 5972877321)) (node (lf 116561655931074) (lf 909828290133966874) (lf 116561655931074) (lf 116561655931074)) (lf 1693419988264583256) (lf 1117019159478976523)) (node (node (lf 270353) (lf 891787497708060680) (lf 270353) (lf 270353)) (node (lf 5302214727) (lf 999890383050244134) (lf 5302214727) (lf 5302214727)) (lf 3326251) (lf 109955994976296))) (node (node (node (lf 13221601413) (lf 1117019159478976556) (lf 13221601413) (lf 13221601413)) (node (lf 11215841098488869093392) (lf 7969759128750899150860) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14564384981) (lf 3408249)) (node (node (lf 5435957257) (lf 109958277136456) (lf 5435957257) (lf 5435957257)) (node (lf 4094124061) (lf 828750302432985110) (lf 4094124061) (lf 4094124061)) (lf 2040009) (lf 837769595309211702)) (node (node (lf 12550627475) (lf 5903633718300100444168) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 972878685319921696) (lf 127008023060679) (lf 127008023060679)) (lf 3318163) (lf 85767007600668)) (node (node (lf 12013887651) (lf 8191237149027105013768) (lf 12013887651) (lf 12013887651)) (node (lf 5839151171) (lf 104465953325118) (lf 5839151171) (lf 5839151171)) (lf 3522875) (lf 102261292744744))) (node (node (node (lf 79791760605864921497911300) (lf 954863182198439990) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416491669) (lf 7969903243938975268876) (lf 12416491669) (lf 12416491669)) (lf 14094516378) (lf 3383707)) (node (node (lf 14161191059) (lf 963886875201421396) (lf 14161191059) (lf 14161191059)) (node (lf 860289795624386718) (lf 765694403246637078) (lf 860289795624386718) (lf 860289795624386718)) (lf 811059) (lf 954873077803057163)) (node (node (lf 86322065875085) (lf 7453178234893030866952) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166948361) (lf 972867685371478052) (lf 48933166948361) (lf 48933166948361)) (lf 3326221) (lf 837755299711893532)) (node (node (lf 1035923583015338118) (lf 6272559594774731063308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726246480931749908) (lf 891820485741428804) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3195211) (lf 963886874261880872)))) (node (node (node (node (lf 1335429) (lf 102259682132012) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 675616915288408076) (lf 26941055131661) (lf 26941055131661)) (lf 119311441748167) (lf 3375461)) (node (node (lf 702640716170477700) (lf 900822187169611834) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669479) (lf 7305631310497920057364) (lf 135802102669479) (lf 135802102669479)) (lf 6778806307) (lf 109955994943499)) (node (node (lf 5838921751) (lf 101164465954828) (lf 5838921751) (lf 5838921751)) (node (lf 15235375299) (lf 909809593470238742) (lf 15235375299) (lf 15235375299)) (lf 974903) (lf 116554944118795)) (node (node (lf 14966595743) (lf 7305658325498614562824) (lf 14966595743) (lf 14966595743)) (node (lf 51132458688581) (lf 972878685722574886) (lf 51132458688581) (lf 51132458688581)) (lf 3227941) (lf 963856088875843612))) (node (node (node (lf 4630585349) (lf 7114162220) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 7969714092754625363980) (lf 7449468967) (lf 7449468967)) (lf 9076770979996205891734) (lf 3539307)) (node (node (lf 1695879) (lf 1035937872303718472) (lf 1695879) (lf 1695879)) (node (lf 11584834534455804051498) (lf 855765298430066708) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 13208400238163494748198) (lf 109960491499564)) (node (node (lf 5972959241) (lf 6051198663690790535176) (lf 5972959241) (lf 5972959241)) (node (lf 116561454579844) (lf 6125057710773940551712) (lf 116561454579844) (lf 116561454579844)) (lf 16711884985) (lf 819740897712603164)) (node (node (lf 1335331) (lf 882806691161735176) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 891806190077001770) (lf 7449731143) (lf 7449731143)) (lf 3457325) (lf 136347495268392))) (node (node (node (lf 1105927) (lf 7896044233139708969014) (lf 1105927) (lf 1105927)) (node (lf 1499315) (lf 909804095509233676) (lf 1499315) (lf 1499315)) (lf 16711885015) (lf 3506553)) (node (node (lf 9731940489) (lf 116554944118860) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 6272631657866327261206) (lf 1564735) (lf 1564735)) (lf 1630363545429098538) (lf 963870384875814966)) (node (node (lf 18143888236557) (lf 828744803935240200) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466154191170060422) (lf 882793493264105504) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3514795) (lf 1035913683047645212)) (node (node (lf 55528357437477) (lf 7969885227341442498568) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295916691) (lf 972885284000301124) (lf 14295916691) (lf 14295916691)) (lf 3440961) (lf 109956263641128))) (node (node (node (lf 109960357789828) (lf 7896161326730020814902) (lf 109960357789828) (lf 109960357789828)) (node (lf 11946721428) (lf 675621311187435540) (lf 11946721428) (lf 11946721428)) (lf 6241755165) (lf 3539327)) (node (node (lf 12013756563) (lf 1035944469373681748) (lf 12013756563) (lf 12013756563)) (node (lf 175926021586976) (lf 972859988790083606) (lf 175926021586976) (lf 175926021586976)) (lf 2023635) (lf 109960223293512)) (node (node (lf 86321998758028) (lf 828750301493461000) (lf 86321998758028) (lf 86321998758028)) (node (lf 110514274869385) (lf 855774094523088932) (lf 110514274869385) (lf 110514274869385)) (lf 3260687) (lf 7896107269240841109532)) (node (node (lf 26940786663461) (lf 7231790286609372577804) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307415701) (lf 972886377069412422) (lf 119311307415701) (lf 119311307415701)) (lf 3490125) (lf 1117009263874179112))))) (node (node (node (node (node (lf 548869) (lf 136347495727144) (lf 548869) (lf 548869)) (node (lf 1333091880732508168) (lf 8191020978444014092300) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 118761551593620) (lf 3391829)) (node (node (lf 352267) (lf 963870382929657910) (lf 352267) (lf 352267)) (node (lf 65424633159703) (lf 675621313334919188) (lf 65424633159703) (lf 65424633159703)) (lf 1826975) (lf 85764859985931)) (node (node (lf 10537312403) (lf 117654858530902) (lf 10537312403) (lf 10537312403)) (node (lf 5033746499) (lf 972878684648833046) (lf 5033746499) (lf 5033746499)) (lf 135255098540210) (lf 1117002667811340360)) (node (node (lf 4228128799) (lf 6125057697579801018376) (lf 4228128799) (lf 4228128799)) (node (lf 119310502109321) (lf 828755801064947750) (lf 119310502109321) (lf 119310502109321)) (lf 3408153) (lf 954848888547278876))) (node (node (node (lf 1204363) (lf 1116994970222805036) (lf 1204363) (lf 1204363)) (node (lf 11068316686594672508940) (lf 7010456379322219577356) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 119311441649815) (lf 3539301)) (node (node (lf 385035) (lf 954865382295502906) (lf 385035) (lf 385035)) (node (lf 7010591510958326464662) (lf 7010501419716539875348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1603345245797105732) (lf 117656804573224)) (node (node (lf 963870385950048390) (lf 6124949611188743929864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042054213) (lf 720660608143589402) (lf 55531042054213) (lf 55531042054213)) (lf 16712130743) (lf 1117010364392734806)) (node (node (lf 14966579351) (lf 765686706665242632) (lf 14966579351) (lf 14966579351)) (node (lf 12249052438445024641036) (lf 855775194034716710) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3309863) (lf 85769021325340))) (node (node (node (lf 4630814725) (lf 1117009263874179116) (lf 4630814725) (lf 4630814725)) (node (lf 104465350082726) (lf 7305658327697637818380) (lf 104465350082726) (lf 104465350082726)) (lf 66526426882133) (lf 3482023)) (node (node (lf 1187857) (lf 8486457146985404858440) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 891794095449096212) (lf 105015911211163) (lf 105015911211163)) (lf 16577781927) (lf 117653515894795)) (node (node (lf 1269787) (lf 7231790284410349322248) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 7231871362397781671968) (lf 56630687948871) (lf 56630687948871)) (lf 210014640652382) (lf 85768618180636)) (node (node (lf 11208532131) (lf 7305766411889671651336) (lf 11208532131) (lf 11208532131)) (node (lf 12396576851988690042896) (lf 104458973855792) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3359031) (lf 100062269456424))) (node (node (node (lf 1122439) (lf 900819986133090358) (lf 1122439) (lf 1122439)) (node (lf 12282388643) (lf 7305766414088694906892) (lf 12282388643) (lf 12282388643)) (lf 1117012018962530504) (lf 3391869)) (node (node (lf 1543675923) (lf 1117010363385823308) (lf 1543675923) (lf 1543675923)) (node (lf 105015911309487) (lf 7969732112650693017622) (lf 105015911309487) (lf 105015911309487)) (lf 7449960495) (lf 102261292744715)) (node (node (lf 85835946946058649289785356) (lf 7969669054559328321544) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 48933166964805) (lf 747687703466000420) (lf 48933166964805) (lf 48933166964805)) (lf 3227913) (lf 7896026204447548293148)) (node (node (lf 56628003266595) (lf 999873890375827464) (lf 56628003266595) (lf 56628003266595)) (node (lf 1744981) (lf 891817185193279550) (lf 1744981) (lf 1744981)) (lf 3195205) (lf 109958276907048)))) (node (node (node (node (lf 286739) (lf 900819985864507436) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 6272568601973985820684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48934106488855) (lf 3539285)) (node (node (lf 1400971) (lf 1116992771199893558) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503480342) (lf 7305604288900155785236) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 14899937440) (lf 1035913683047514123)) (node (node (lf 14295408773) (lf 1117010363385987158) (lf 14295408773) (lf 14295408773)) (node (lf 13624713411) (lf 7969849206241004863510) (lf 13624713411) (lf 13624713411)) (lf 2023543) (lf 9060515916)) (node (node (lf 6375596059) (lf 7231862342004387381256) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 91264834207782) (lf 1663051) (lf 1663051)) (lf 3244315) (lf 85769021128732))) (node (node (node (lf 1597587) (lf 109957874253868) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 693631313797922828) (lf 3288719403) (lf 3288719403)) (lf 118211661586583) (lf 3457383)) (node (node (lf 1302673) (lf 102261695742010) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651826838) (lf 8191102047635353419796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892455) (lf 7113867275)) (node (node (lf 5972877333) (lf 7305541231908302716936) (lf 5972877333) (lf 5972877333)) (node (lf 97926681079912863791333380) (lf 828755800259641370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2039929) (lf 136347495727115)) (node (node (lf 270367) (lf 101164196954120) (lf 270367) (lf 270367)) (node (lf 5436465223) (lf 7969876236634862157862) (lf 5436465223) (lf 5436465223)) (lf 3522857) (lf 1116978477548781596))) (node (node (node (lf 13221568645) (lf 7114358828) (lf 13221568645) (lf 13221568645)) (node (lf 26941055115281) (lf 7305676342096147333132) (lf 26941055115281) (lf 26941055115281)) (lf 5973385289) (lf 3473779)) (node (node (lf 5435957261) (lf 8486466154184659615816) (lf 5435957261) (lf 5435957261)) (node (lf 102816283967642) (lf 972858889278717972) (lf 102816283967642) (lf 102816283967642)) (lf 1108012517094375590) (lf 126450682658827)) (node (node (lf 10671595675) (lf 7969660047360073564168) (lf 10671595675) (lf 10671595675)) (node (lf 98531217821735768159698950) (lf 972865486348222496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3195139) (lf 819740897712635932)) (node (node (lf 11476983971) (lf 7453367386077380771848) (lf 11476983971) (lf 11476983971)) (node (lf 1513254010118275088) (lf 108857020432432) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3522871) (lf 900822184887795752))) (node (node (node (lf 1122313) (lf 8486403093894271664182) (lf 1122313) (lf 1122313)) (node (lf 12416606373) (lf 7305793435686459179020) (lf 12416606373) (lf 12416606373)) (lf 14899888330) (lf 3506557)) (node (node (lf 10134659219) (lf 126450951569484) (lf 10134659219) (lf 10134659219)) (node (lf 105015844192414) (lf 7231871356900223533078) (lf 105015844192414) (lf 105015844192414)) (lf 974947) (lf 109956263641099)) (node (node (lf 85837127663781805736230924) (lf 6272586614173472079880) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933166964745) (lf 101166076002340) (lf 48933166964745) (lf 48933166964745)) (lf 3195149) (lf 7379535384781250838556)) (node (node (lf 88859811120685952352403462) (lf 5903624713299868942348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 102762974726248130400632900) (lf 891820483728162884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227975) (lf 126450682921000)))) (node (node (node (node (lf 1106053) (lf 100062672109612) (lf 1106053) (lf 1106053)) (node (lf 95668988559498) (lf 7231799293808627335180) (lf 95668988559498) (lf 95668988559498)) (lf 65426780905495) (lf 3318163)) (node (node (lf 80999653353768227677749252) (lf 900822185156345914) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091735) (lf 828750302298767380) (lf 105015777091735) (lf 105015777091735)) (lf 1859683) (lf 2953117707)) (node (node (lf 5838659603) (lf 666607519493423112) (lf 5838659603) (lf 5838659603)) (node (lf 14161600707) (lf 7969876227838769135638) (lf 14161600707) (lf 14161600707)) (lf 8121147447) (lf 136348502523980)) (node (node (lf 10805829787) (lf 747672308155727880) (lf 10805829787) (lf 10805829787)) (node (lf 113263322349706) (lf 891813892429758502) (lf 113263322349706) (lf 113263322349706)) (lf 3490077) (lf 8486457122796149047324))) (node (node (node (lf 872488965) (lf 116553870311468) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 7305631306099873546252) (lf 3154468903) (lf 3154468903)) (lf 9076798002144061571270) (lf 3441003)) (node (node (lf 1433739) (lf 954873077803089992) (lf 1433739) (lf 1433739)) (node (lf 1531963) (lf 972878684514615316) (lf 1531963) (lf 1531963)) (lf 65427854647335) (lf 100059182366731)) (node (node (lf 2214764553) (lf 5534689829625983565832) (lf 2214764553) (lf 2214764553)) (node (lf 954873085387358340) (lf 7969849208440028119066) (lf 954873085387358340) (lf 954873085387358340)) (lf 206716307144792) (lf 136348502524010)) (node (node (lf 10805829789) (lf 74772159791112) (lf 10805829789) (lf 10805829789)) (node (lf 6375989323) (lf 855777391849898026) (lf 6375989323) (lf 6375989323)) (lf 3375405) (lf 116553870049320))) (node (node (node (lf 11074183301) (lf 136347495776300) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 855760899175481356) (lf 1466419) (lf 1466419)) (lf 119311441764553) (lf 3424633)) (node (node (lf 3288604689) (lf 1117002666804543560) (lf 3288604689) (lf 3288604689)) (node (lf 499757) (lf 7305631311597431685142) (lf 499757) (lf 499757)) (lf 16644882632) (lf 900819990092513334)) (node (node (lf 6862900449933387776138) (lf 6051207670890045292552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 127008023109831) (lf 855771895499833376) (lf 127008023109831) (lf 127008023109831)) (lf 3326211) (lf 954848888547016732)) (node (node (lf 15235113123) (lf 882780301137838088) (lf 15235113123) (lf 15235113123)) (node (lf 14430150867) (lf 972881985465417790) (lf 14430150867) (lf 14430150867)) (lf 3350935) (lf 1035930175722176552))) (node (node (node (lf 79174032212100) (lf 963870381587398710) (lf 79174032212100) (lf 79174032212100)) (node (lf 12349489316) (lf 5903633724897170210836) (lf 12349489316) (lf 12349489316)) (lf 122059885199514) (lf 3408255)) (node (node (lf 10403111059) (lf 8486466160781729382484) (lf 10403111059) (lf 10403111059)) (node (lf 4228259873) (lf 101165136478230) (lf 4228259873) (lf 4228259873)) (lf 679987) (lf 963880277192015879)) (node (node (lf 88521223348365) (lf 6051252706886319079432) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933703852041) (lf 855785095276511268) (lf 48933703852041) (lf 48933703852041)) (lf 3162383) (lf 9150422815860589019164)) (node (node (lf 1035927981061849222) (lf 666609713886167052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726248130400518164) (lf 972885277557784644) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3342667) (lf 116554944118824)))) (node (node (node (node (lf 1597573) (lf 954865381221548076) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 7969669056758351577100) (lf 24741897609229) (lf 24741897609229)) (lf 119311441748119) (lf 3391845)) (node (node (lf 79174300680324) (lf 9150485882748046737466) (lf 79174300680324) (lf 79174300680324)) (node (lf 135802102669463) (lf 720657309608706068) (lf 135802102669463) (lf 135802102669463)) (lf 7181492323) (lf 9060319272)) (node (node (lf 84023517546408279781031942) (lf 5460866824533992112136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1613893) (lf 82470754713622) (lf 1613893) (lf 1613893)) (lf 7986798679) (lf 1035944469373550603)) (node (node (lf 10671579287) (lf 7453232278088559411208) (lf 10671579287) (lf 10671579287)) (node (lf 42336231399437) (lf 999900283486847014) (lf 42336231399437) (lf 42336231399437)) (lf 3162407) (lf 8486466129995403804700))) (node (node (node (lf 1409392645) (lf 136347495530540) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 7010501415318493364236) (lf 7449600047) (lf 7449600047)) (lf 9076798002144061472918) (lf 3162479)) (node (node (lf 1433759) (lf 109958276939848) (lf 1433759) (lf 1433759)) (node (lf 11584834534455804051482) (lf 7969849205141493235732) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 13208400242012120989734) (lf 9060319276)) (node (node (lf 1261056276323024916) (lf 6124985639985762959368) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 116561655931012) (lf 738678303040503840) (lf 116561655931012) (lf 116561655931012)) (lf 136905708208312) (lf 837755296490520604)) (node (node (lf 2617548835) (lf 891813890416492552) (lf 2617548835) (lf 2617548835)) (node (lf 7449862223) (lf 104465953177648) (lf 7449862223) (lf 7449862223)) (lf 3522861) (lf 837769590141796392))) (node (node (node (lf 73735) (lf 837769592960401462) (lf 73735) (lf 73735)) (node (lf 1532083) (lf 76971183046668) (lf 1532083) (lf 1532083)) (lf 14564368585) (lf 3539321)) (node (node (lf 10805715085) (lf 1035944469373550668) (lf 10805715085) (lf 10805715085)) (node (lf 4228341815) (lf 738672805482364950) (lf 4228341815) (lf 4228341815)) (lf 1630361895557480490) (lf 1116992772206690358)) (node (node (lf 51129505521691) (lf 7010438362724686807048) (lf 51129505521691) (lf 51129505521691)) (node (lf 8486466157489772093574) (lf 891800692518862880) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 3547567) (lf 85769020866588)) (node (node (lf 10773096719422698307588) (lf 8191246156226359771144) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1761491) (lf 108863999836230) (lf 1761491) (lf 1761491)) (lf 3473729) (lf 954873077803057192))) (node (node (node (lf 109960827576454) (lf 954863183272247350) (lf 109960827576454) (lf 109960827576454)) (node (lf 12349374612) (lf 828744804740546580) (lf 12349374612) (lf 12349374612)) (lf 1826911) (lf 9060024331)) (node (node (lf 14161240211) (lf 116555346903124) (lf 14161240211) (lf 14161240211)) (node (lf 175925887369248) (lf 855785094336987158) (lf 175925887369248) (lf 175925887369248)) (lf 2023603) (lf 109957874253835)) (node (node (lf 87971467526284) (lf 7231844327605877866504) (lf 87971467526284) (lf 87971467526284)) (node (lf 14564270279) (lf 7969849213937586257956) (lf 14564270279) (lf 14564270279)) (lf 3293455) (lf 900805694092541980)) (node (node (lf 22542605918217) (lf 7305577262904345001996) (lf 22542605918217) (lf 22542605918217)) (node (lf 118761551708356) (lf 999907975236288582) (lf 118761551708356) (lf 118761551708356)) (lf 3178833) (lf 1035945568885194792))))))
set_option maxRecDepth 524288 in
private def p21509 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ba0f5c06303d507b603181ec823f018408f439181120e4204cc08301310fce28683f287ef14341fb43f58a1a0fd21f8c50d07e1084604382108a67142429945378a1214da1f7c50d07dd12b628584ac894f142c25344a98a1612a2321c069190d190632c864c8c5b196431645cb8cb2172a2d5c6590b55188632c86208c7f19a433245f98cd217e22dcc6690b71164e33485928aa719442a9459d8ca2167230dc66119611796330863e8bc717942f145d58bca17522dfc5e50b7d16be2f285ae8b3317942cc460d8c3618322fec61b0bf9165e30d85968c73191c31c462f8c8e18ba2fdc6470bf5188e32386228aaf19d42ab46338cea18ca314c6750c51175e2eb86448c33175c30c46058bae181230bc6170c851856320861484b7198c12d454f8cc6153a2f3c6630bcd166e331859a8a8719c42a146678cde150a332c6670a85193e33285428c9319b42a145c58cd6150a27cc64f09f1155e32484f884b7171412d40158aae00522a9c5530029153e2a7801498df018c6374c698a4a31a261fc08f187d028e04580a2813f022c04f41f380d607ca1cbc091072d07ee03581fa83ef01ac0fb41f580d607d20fcc06b03f108560478214842f023c10b4219811e08621adc06d06b5048e0348122825301a4094407f80ce01fa04ec08b0139028604580a0824f01a4093412580d2049203dc06700f5055e046815686bb01b41ae435f80da0d7a1acc06d06b130a618a8c289847013c6114cd38332169603485a48b7b191c2de4cc581be06ea2d9c0690332048a2b9c20f0b66185c2b98cc5012d33462ff83ca86c301b41b04ccf87be11d22fbc5d70bed162e330858a999b020c06682210082025a665c1c703c13326033804d00f515f61b183cc815315f405440778092019c03b4c27809a309a663c38300f532d62ac809a8ec70b8c3b14c1180d2049400d8c108103013c04045eb8bd6158a2bbc0a9196a15da2aac05f0112155465b4cc582b206ea661c3070729330628482ee8b3f167c0544c6f846e31ba2fac6630be932fe02f80a90aee19842b18075000a326a65ec373078d32ee0c6808501d20a146424cb7875a017c1838cb69973017c65bc36d069515ee2bd80a8996b19842ff83c88af715ec2b380748b031604054439589b20e52659c5670c0532c62bb80a8993731c40f5464b8cd2192c27c45a79936169a3dfc2e10f7d32be171885c8b3f167c0f6458f8b06163a63cc015015231e42a74cad8c2e16ca655c069034e108c09245e98ca217a263dc0ef18e517ce2eb85f28ab3156405445798af202a20a4c2bb015231ec0a44ca9876210fe05483cd087e15da63fc1c718fd329e2b385708bb314242ec4ca585ae093417f4ca385a20b8417c4ca18326064463182bf0cee174e33485d2993f019c0258c10993b18142eb85749937185c2b94c998cae177264bc1d904f9325629985430caa19a433345ad8c8e16b2649c0af0172321a2aec55d0c19176628885328ba3323c2e886750bb1195e32c86568aff15fc05446078cd2181a62cc2f918b21742648c1a105e9323e12c82e5057d31ce03481a518e532360268c388b4719442d145678ca2159a61bc067009630da03bc0dd00ed321603080a9190a047a641c6750ba115be331856e8b83170412a4c198a9619ce2a18c190ce53206606861c8b3f320c2d145598aee19842b645558be602a42ac85808a9b167c2d3854d0aaa158c2f88c80991715ec0544c81990201d2644c30301520d2c2bd85ef8ca217ba643c04b00ed160e3288582990b160c641c6510af5170e2aa85c29903001c1a5455180c2154263fc24500d60a540f945918c82164263bcc770b3d31f6330859e8b1b198c2c645eb8cc217aa63dc58d18f3198c2bc455181d202a42bc85510b1a052a2d2c0ef024516162c286410b4931de330856298eb15542d346358cd218d2639c297024531c62d380a90aaa15fa1c3c38700f931be0e081e88b8302a42e086610aed01f6033807c98db01ac12281c703e931ae2888549181e14c2608c0e100ed0bbe2888c1085db0bbc05f82ec8b9f0304178455f8abe173a634c4590a7d319e0e881d30a0d15762ae865c8bb3176417d4c658ca615862b0867318c714442a54c4198821742630c25d04f1317e29382b30a7d311612e8101188931762a082fa98b730ac0194c598ac2176262bc5d90ac219cc6284c558392314e02981e0989b0f5c22c8c4c98a314742a54c4f87ae3136086840098970bec1468c498bb2171e33a85c6988f04741464c45856609e2326c64d09f116562ca86098cb218222c4c55d0b11310e02b81e0988319d4329455b8ab6172c14646118cea184261fc241042d30f628e82e3051530ee16582cf011e072412182169873019c61bc38b00f901e603380e100f130d61ad8c33898213142834c3184be09da617c50b095a30b62a186210cb219aa615c1cb039a141a614c06d07820d62613c0e1184b019c03b4c2381c2019c1c38078984303bc0884c1f80ce0e2403d443f8cc217fa21cc43f09fa10e260ec54305f2199c33485da983728540998a6a983319d43324c178a1214cc2548c158caa187e334861e9827150c2de86470cd930462998549181f194c606c6750ce514d62848515089a14d2605c5090a2e14d21eec3db07ba00ca604c25905be0b4415e4c0783ca0812298c5090a61) (ReplayFast.packedGroup 6 0xbe46e7c5e30cf92a1e0988137150d2dbe10081ff16dd3736035806904ba0ab26e5c38b00fd372611886648a9b15340f54dc784ca0b2a6e2c19f1b87109c0924dc186060d9c1a44c9b847a07aa127c3c71936180a024c049049d0e1e02783869b1713246b64cdd80c2064c2bf45d787c20c7618e85068b6b064408f424f81ba01ea107c065096a022426c81c1041e33740f5420f849e083c2da85d709d9093e1278d8b09d936fe0dc85369b7b18242ee4dbb836e12426dcc6550c3e129a6dbc3d71b6b14b42834db3809601f26d8c3db067136be24d84a69b5b0c9425345fb82f605e4028809e875319242fd83a89b5714b421b4da984c6042413e4da785ae0774126822a9b4b0b8c6af4da380aa028a6d0c999172a0da45cb4d9f89c612ea6cecb87173213645d04c7798ee01d26cdc47b020636026ccc1dd0959285e6cc8a1d0732285a6ccc39b073e2c526cbc50504f1350e22e8d429b2b18341f74d9388fe11ca6c8c45f07fd363e045808d021a05f26c6c4551a55362e30b857e9b13087c10d8a569b0f28fc10e8b709b0b126c2544d838b8a195c29b4d7d812202346be4c478a46311a6c0c3d308920fc26bfc027003204426bec3d908e935ce3248623094d19ce339854894670b4c6b94a279466289a590c5171afd2a6655f816114d528ce6be8a9902c228ca2adc55b0cf1289e5138b209aff0a34298855f0cbd333e048808d199d312e168851704b20b7c625455d8aba0fc26a1c5250a7d28be0b1815b145d190632086789a3f347c2e24a8b9a860fba513ca8b02c6289a6bec15b02ba27ea6bdc241039e07d26bcc7f70fd60c943ef4d77878a198a6bac4e30c7e19dc6b24d73841a193c64182bc83af07540eb85069ae3141c0eb82ce9adf021c117857e9adb071c0fa4cef861a33ba6b5c3b9060e12d41a74d6983fe06fc0ef4d6783420b1c0ab4d658a3215226b1c1c90429358660a85329abf0b5c17d44f180d213c26aec3df1a45356e22a8c4e9ab3126c255470f80b6336a376cd590dda0c9c3874d5986520c8c37e4d5787360e644fe4d558c1218da692c2ed04be3494176819b0376054c1674d53940a04d44f540158bee0052278c06d08710a3e06f8a0285130a24278828e9aa3023c12180c49a9b0a046a64d4f80b600ca6a6c25f05d9352e251852b0a0d352606180b303ea007403d4d41884234361e2835e981f0f046a4473589ba0b7410582c88e630b946058c0f0a951c7e60685468e2707945c9468f893212a2314c6290c3918ee1ef8470867f03c40ab416d867e1a3c16c8d0d0c761c4c2cb8083067e1a3c042816b03561254389859701060cfc347808502da0cfc34787310e6a1184081871e8e270cfc347847d0e2534960cd872984860bca367c485072d0cfe367833f0e2611e469246cf8d9e1cc439a8d191a821c7a367cd0d0d9e1ca431c82d70a16192268cc4611a7d0b0616882c0867f02240418d0d0d9e1ca431e863b0e2616642fe833f1a320e9a6a4c31506b5351e1ec83fe9a8b350c1fb433f82020214041833e9a43016419c433f867e0b6c690433f82da348219ac335003e0cfa6a1c60d0ccd350623c87129a7f0f6420047318e6234f632a85d88e631ca431a8d110e6134ee0a98cb09a73181c30f84a709e60fba69bc47906520e9a69ac3d9080934ce12f827c9a63054c0be4d2f8a5a1102696c6490c72137a695c3d7080134a612e827a9a4f195429b4d25821a1c7a160c2e10581348e0a984709a4304343474d1f8c120fc268ec24305e1179e2f386009a370f642374d1986521c7a0dccc9905f506de0dc81b70189345e086827c9a2b097c1644d138392085a688c089010e342a687c6570c6d343604480870e521cc4685c49b09bd324612182c7192117c603185f10bde31d4645800b03d53426186837906b1341e2b785ec94bf035406480d314bd17ae1a585eb00e9307e0278c1e9a0b067c0914d0387be120c2374d0181e2065c0b8815699ff0784130827899fb0c342188cd699f7033c02183a1013533e6204848099ef022c0be4cf586320c5c2834149810e08e40a44c7798ee07aa679cc7703d133c612e827699df0dec1ad4ced8762186a675c56b0c0a0f32674c1a70245339e00d8c24994308dc0e0808700c6322c2bf85a3195a3282672c0bf0375338e007814c99c309941674cdf86060d2266ec4ed0bae16a266dc3110675336623c854299af0f141ac4cd5874202621c4c38900f9334629e82b4998f02c405782f0998b00c419c4cbd8c3616042b185f31979330e61581e0997b01d465dc0070691163e2c7814a9973108c0944cb5861a0d82658c25f059d32860f4821105020adc175457381a608bc043821d006e15ca64dc56700e9321e0268c24986b186c668467586060d2a338c5e30a8519be2a185e305f50c4618983110a0d19b60c7861a8cd7012c612458b8ac6162c0a542af82ee3312153c2a709fe0aba2a8c18f0aa119a60418cb48ccb018c64d459f80c6167a331c06d186915561da85548cc3062c650454d80ca153232cc0d519790e5604483948ca30224661464d847632ea323c06d198d19161d78cb880eb017c03a44ab8a1612aa0f4c06303d1026e041809a841f021c107414b810a052a0a6c08502990d2e032834a812f020c04b439381120e4a1a4c06506910d3e032834e869b01941a641ef80c6)) (q (ReplayFast.packedGroup 6 0x8dc09789dc846f019c03689db002a01a44b189bf023a04ac08d89810916277c29e83b100d601b4033899d127227844a8806b00da019c4ce80bb00ba008c64585a3046e25224a8c0bb00da019c01180871293085c4d54939815a01b40338017019e027c4974237838208dc1b181ef095e135a38dc12b13011c2e0368067061725fc4c1836513010abe49983651259083e4d98365136d005618586ed002a02e4036806900ce01743858939041e27344c089631292064c4ed82af076224bc04180cf074226d41188c34841f01a4033871b12c2064c10789d08e370c0c1b283bb0172019c02e871b122e260c0c98415055e24cc4db894b0be60d3c25a89e89297020c11880cd0b0124fe23f84909273005448cc47f0356124248bc06900ce258438fc36512c91c6e0338de512991c2e18586ed00da01ac0338573933a12ce4cd836513410c2e036806b06161c2c1b98bb10e160dcc185806d0ae61c6c25981bf0e3d1c6e0368ac68ae71c2c1b986ed00da37d2259c70b06e60c2c0368bcf0ae601b403484b316311c36110809a8ae702ec05c80ad00da005c0118df1042e027c5fd8c01177a15cc539470b86161bb4036870b16b601b40358bab017602e40568017004637c45e58217013e2fd45f68bbb14de07042b9c4d90ae51c2e036806902622c42185c07306da0da400a86ed00d22c5456284150d4e00541b683690dda01a458a819300d62eb45ed83bb061611fc02e8021002e11540888275170607fc248817102ee2ce45388a5f179a021411082310b811bb61b18dec8d2704c44f74669837e07a2308c20d1811154e03680690a0213ec22044b18a2a14c2185c01508fe12320e2c4150d4d00560e2830b002a12c225bc1c10cc912c61b7836906da0d8c6f68bf6861700540e2806d00d20c2c1bb813516310c2e036836317fa0dcc6f68bf0838b00541b1806d00ce07144ee89db06e237b44e641c580ce0d8c0e289e506ca37b44e941c580ce0d8c1b583671bda2742076cc650bb103ae0fe8dc8808f08743344015861607141b18067004a005c075801513ce0d9420989d4802b071418580eb06c6122c00a8365008e01ac0338025002e104c4cd4047875e01a4033804712c225fc0c280ec841f0ebc03380ed81da26a411b8df113ae273c10789b281db02ec0118216808f0ff46f0401581d60c2c03381c5138203b41fe89d108aa01a44b2806b134202f40568025002e043413a809d132624cc02381bf002a0e5c4f1401581060c0c02e83b5073e1c341c88117002910664f1839f12650f560a98dc681db019c1b18de113a21bb438583250e3503ae185806d00ce276c185806700da26fc29e89df0916260406c806912c60614035899d12320174241855307aa1c9c28885d90caa194c606854b0a8e08ec14283b3190a322c00780eb01da168c32584b103dd0f56033830b00da07144df89df0916260429e848306c6119c1ea81b1021a1a4a1eac067061601b422181c5137e277c24589810a7a120c1b1846707fa273428a85310ca63034308841907aa019c036806b133a12dc11e8546896f019c036806912c6045c0e2806700da277c2a980d90a8e0ecc25b455380da019c044808513b211ac4b944b780ce01b40348963030a01ac4ce89bf00ba322c13a8991008e06fc2a9430b896e0c2a38fc275170912de1b4837300da01a45ff8b19091612ce0988b5e86170c2c0e2441796b60db45ae430b86c6009400b830b08270ff419d430b80da01a4185836d17e62c442458df286172fe458a848b02622d72177c4b7096a14c438f8652838b0714036806712922b1c1bb8ac9159601a4542848b02622a720e2c1c506de0db40348ad1159e122c54341c5838a019c1b18d8d1bf10716033895100ce01ac49f8069126e250c02e8dfb12760614099894f129a0ebc1b280d90a7a0bbc1a18413082e0714259830b011202144a5846b127112ce033806b127e08f44a9430b830a15fc63a830a838b019c4a789430a7a01ac49f8917037e07140e1861d0ca612ac298872c861704740f741c3838a070c2ab42ef80ce01ac49f8069126e245c02e86810e4e37fc177823b050a322c64285ef002203ac076834f096e12cc6fe42ef80ce245c1774287991617bc1a7801106160c2464282871bf937fe25a823d191617bc1a7801106160c246428287050637f629885570ca537ee245894f06d625326fcc94d1bc237926fbc499094d2a1e5438a9e96a72c040988b529beb2f7c592c36917b528de6fa8b2502c228da6fac16302b628aa6f9c13116b5278611e89e09be302f401283969bdf0c1c1c84ded804a005c19c4deb97b226fa2f5c013000a17aa6f4c3731621379e03389bc9bcb01b46f28ac186da0dcc5604de580da019c4a3c94906ca251a6eac06900ce37525ecc36d06e62f626f1cd0701313786012801706752e3e1e983ee971b149c1598dcc96cb2d941018b8c96cf01ac03389a116ce080c5c74ddf83fa07fc4dc4b4195ce26540988b40927b24f409789569283256c09789409bbb01ac03480671bba256409d8a7a9bbb01ac0338135025e24fa4c3c06b00d2019c4c3813515b5376e1ef843c9bb3270c099895c9bab2a5c6ea894300d2019c6ebc12b12b937560348a9700ce25f254bca97026204dc53f4a97952e04b456a458583de161408f4dd3825a2c126e8c2e318a2) (q (ReplayFast.packedGroup 6 0x14446324df59bea12a26c9c5310caa194c31a8c0d1a16318c1c78d929cc7043413e8e6182a630ea715c2d71c55397e22b8d2a9a4714440a982cb18760b7413e81010a6219543298607181a0fc46918c629c7707741268e3b05f139762dc85da9cb70f846a54d2388fe0f446914e59993a0f1a72bc1d91ca1355612f8c3b059e09f410581011aa915762ae85369c07142c7014e558416089260ac531182a3612723c61f0c0e361472383f09ca70ad413c467185ae19c46af4e51856a30c2724c2b31c91393e17182f89c9b02a430a84809c970774725426d84da389a725c24d0449392608682789c8f040464b4e4580ae332a6aacd551c8934166828e45893613726b8cd711c4d30b66168dae9c8708a4720c5bf0c4d38fe070817e9c7b079425d4e3b8bb616e41124e039c0617126f3c50b1bcd38e623f80ec9c6b09342a18c1d0b7e0b7471a82249c6f03ec0934e3584163452703ce070a8538ce1f085069c63303439a4e2f856631822fdcc31056617ea716c917052a0b222fdc729015e066c2fd4729859e1ca4165425184a209240544e2b849a37420bcc17902fa037c04f4e29849a0be2014c08d0052389a166c2cb059a023c1354cf7811a023c166426b84d609b40194bff811a33da39ac49f09c61cd46b24bf9824611024f3cbf917fe0da44f344a58a56129428341f18a0213f40f84e27859e0b2c121821683e307c42674e25982a14c2711c5091b05388613282e70591387e06b80ea98af315c17d4e1d87b2016c02b84049c370b8c60e4e19849a30726cacd2f08cd35866b08dae8c4b36bc6ca86249b130b5c6c44e1786520c9c45f4e1586522a2a310c6210bb9151e27185190a8d34e61948d389c27077460b4e11812a05ba707c0eb13e537ce6f98624863b11e416b831c9c1b11e43244e0b8932144c60b4e098a560ab2703c5e3194936ae1ef8daa951714345454c3f8a520d5421b45fd8362329218ec3290a1a199c2e28c3f0bfa18841d3821f13c10c6e18d831c9c0b127c27184da9c0718844f04e01812a199c2fe83a69bff005436b4dfd80a602726fdc79b08fa238a6fcc2e305f537d660a85369be718341fb4ded862a0f041cb4de997d62fa41b28be49bcf126c6f2cc2d09512a6654c84389bc314a42674dd3836236226e2cd01091d36e616f8cd48e0f00543834d8985c633526c3c3e1006535ae28e82e30a912b4629484368c6f144456886369aab35541f84d698bc60be26acc0db0aed3196632853089c3127c27184e09a5b0b844584d058c7219ec2a44cd58372302a668c63f1a79326e2888c168d13005434446f3802a1bca648c1cf0482085261fc49b1a59093e06a824e8e6314743984149831a0522073c0d701cd2fee070807e97eb36246c3455581aa1552386c0410e192fb60c7814c97b7033c66a439587720e52328c3b50ca129c60e88a7087230eb41c84939807e24e25dec19902492eee07b8dc496e70b8c6284b6581ee341259bcb3716b6027a5aec39700620c6c691821896b7007400f821701860e5a2a6c4b50a992ce60a98472966f02c4059821700620e5a56cc3c508423422568c6570a652b3e0e381f29597118429f4a999b56334a543c45f1a8d29ce0ee868e94e30a440fb4a6f838e07da4f1c505055917ae12f82ca8a9b17ac2a649e1865235624ecca99166d26a6296852b06b9260e19483270fb925fe481832911e125ce0258c2092cb1d543ad83290ead25460e481e092970f64238491b894a00ca1c8c30507320e4248bc1cf187d1a065b282010d011cce07b8c728baf09742eb470b81de0a4c09145e786e20e8406783af0606179c6e085ef0c060f1a2f3c3710742010c0678449065a179c1e346ed80fe01f40598553803e0d62259c513093236e429942af896a326a11bc13715b1039e0b18950802b005411b83631bda039a143c25d04f9039e034891706d20db458a4015802a04b403382370dda25cc00a812b0e16122c1438df101cd0a1e4ea820f86ca279a073c01512ca25cc3768101130614f41b180e70a52135a073c2370776064c37684b300ce0174107823112a60abc04180cd129617cc11b86ed0966064c00a80e7077604044b289730256260c2048c8505061c2c245855300ce14f4221806d00d601744bf84cf096a35ac399891b050d260e29e83631a6a119a075c1bf01d526061408c9092ff27a41b289d6896701ac03384b292e700540968015025e019c11b86ed13a60d944f24965802a019c11b806912ca25741b68dd292cb005409686ed00ce08dc6f38365138108de1b18ded046d167611089510ae216746b44953815a005c04f49518442025a38dcd3305d508de11b8015025a1c6a4a4c28119a11c6e03680691bd22c62340c1ff16e508de0368067002a01a44b182370d021c6a49cc16301960262340c06700da01a44b180e71272277424589db13be252434089b500ce01b4034896303260ec4035899d017602e411880db190a0a0414282f3138d252603680671272277403489630916277c0c989db0762039c4a4806b133a02b422a895112e602144a989b501b6193464289c7050234924a9c06700da01ac4f0899c92a3019c03689db02b201ac4ce836300ba05cc4978083007e033c6f089cd19aa15b44da82310c35252605c80ad037524e6033806d00d204bc4b14237802a019c036806912c6) (ReplayFast.packedGroup 6 0x2bac09889989e2b0b3c0d082c89e273c4c3c9844f0ef93c4e22584490ef526be17189ae9e230b64168876e82cb05946d34f0f85ae0b643a94f0d88f611f446f4f0b8b7a089a784c3d3088e0fc2620cc0b18823022783c45f0929338622f84009963150c2f18ea0954b087c10e8aa4951f2d440988afe946f04b455a42f1816e02d4178408d811e02346704989946e2a3a492c9891962249410d892a9963087410f898a85e3269c17841878be6061a4d3c08f011a32c24c4c929131208844d34f0588fa18fa781cee108dd38967128dae9ce70b847398ea09e030ca46d74eff88b6189277ec4bd0512157c31841eb846207aa6f1c0cf1d8a0e6c6f14efb893235ca77cc1c9180506e628b81b887db01141f64ef78a560ac277ac51d05ca0b543394e3d8a4238f2779c2d118393bc60ee8d8496d7108461442d385a62daa662c01d19893bbe02880a29ddb098413b4eeb80be018403289629dd3363422a805907fd0af61728259057924362d0859b03bd240e486844912053a2e27e8e8a8a9b0ef42a640c9819201d20c3c18701b2160262ccc0905be3162591c50d08f618fa51acb2302c2056c51a4b239452058c5914a8f951e27fa6ecc01f00f52a36546815d15352a3e54e815d151d2a866ec813d15413b9e773813d02622bf2773cee912b53b0e773813d1d853ba609989b89dcf265409989569dcb00ac19c41d783ae0852771c4c30a0d3b7600d8edc857f096415f4ee18346055a76fc1a702513b7601783389db7073c12081f29d5703dc755466587820c541b0414b801a004c3324115822a052a76cc36b078d1b3e18786ce9daf03bc0934ed5834a04a2769c3ad079115761e984470ab93b460868c608c8319042a54df985b237e2588c10d1a7d184e7328b10829712040a5858d0c25392612e8e489d9f0b740f182a89d9b0b5431f4d838a1211f416c8d829807016c4a742cd80d20b3407b8032876f0edc1d883bf1805156e28e855b18a13b2e06d83c88af7017c2bd4ec9899233ba763c3af081e3702762c3b5060e0d221f6c30306ce0fb41964ec382622b9a760c0d300e93afe03580690a0613ec1564ebd84ae155a75dc50707f209f2073c03f01cd1c36066870c9d7303bc5de459d819216722a8c0850aa13ade0268c5a9d6b142c31f433780b20cda0dcc1b90a652ade55b89c3025a2c1a751c43d1d4610ea759c121055938ce23f848e835306a41784dd7972607fc4dd4bf58a5a38ca5dcc5eb03361ca25dbc25d1a952db610682c096d708341124a97890618ea530ca9712fa375c4a14a5588f23862526cbf5176e29341108b6a929f02444a74a4194822ee4530821f16e92906520821b04422952520ca41043a2db2758c2e305c22032757c2e1057d39f63e884790fa505460a88e7c9b6b0f7c6da4ead809e01f2755c19f02493aa65df8a6304422dda5edc24d04112a860988b069513010c5ed4219839208624c2c25f04f1253e1878032846f08dc550894f02622a2211bc985046e259a4c2c12b025a2612753c2ad055206940924e2985ae38a25e0c9c3178208045ce4ea5848a07d2751c3c506b53a8616882e105f52f3e12e8db4979b0b4c64749b7936e2f341b48bce829f053c2384e899d122afa74fc52b1d2e141a5b7ce990a0d26be17088588f7f0b8c3df498d935e26345b78b609d3b0ab474dc0fb0a0d3a66130826300653a5e1338e969d270a4c28349af9d2626ba74bc26900653a5600a869a9d27080c0fe89989d230b7c1688cd49d1f043413f4e8d84fe09f412e82b49d1714141544caf85c232ba744cb0f025a272a4d7cb8916de26ba743c2e305c22192742c5cb0cf13a0e07980f50a0d3a060cd82f09cff1fa43fe8445100130f60f28c3c9cfb0f942384c6b85c631aa73dc017004a019c036833d071939e62888d6087d714442858d6107d6334258ac451162923ee47d844f0892234a73bc45108a620aa738c45108a62322732c451089a210258ac44d11f123ee47d844b11952c4642384491095258658a896106da2c42674c43d19d210da725c49b1b5938ee00a86b89c2b327c1c64d938d9e11d26b8c0b1015e0bca6b4c30d06b9136e24d84da8bf717ec6aec25f1cc5348e2888e648bf7097c2fd8d5d1ad2348c6b8883c9a470b5c0a982cf04161444691853108f219543f885b91c9535c623c8d229ad3054c42282d70a220b2c16e85310ff6197c1268d689abb364c2fd4d5583b239d22fdc25f0bf534161948e708bf725fc2fd4b5d88b612524bfc4831ab91896241848c879732741e545fb8bf634140a98c3b05960b3c5ae872904ee0a646b883d10c4a215c70a88f28c4b054c1678b5d0e5234140a982cb059e090c1058e270046007416e8c3b005209dc14c8d7107a218942a08479107e38ec3f9462582a605e4080820b07e2355430584e30c72342c1c78b39090a06dc24a846709a625fc3124e1588f238525aec0c1090e2d7459c4d05920a23ec28d815305960b3c16e820b1a0a138c4818c3b108e1ff4269824d03ba119c5ba45fb82a630ec2fd82ca9c8339041154e75856a09da739cdcf0a9139c619388c09cdf0c946cc4e15920a23cc16b8e149c370b5c1268e1a923714a428384a38946246a736c4a5006539ae0a982ca9b2714440a982cb059e0b741058d929cd3016c19c8e6780620782732c1dd1829384e24d8e1298cb)))) (q (q (ReplayFast.packedGroup 6 0x322c2f780b301ca006c0168a01042a0adc5f68a07078a27fc50184b5060e32dc1a585b1923e0d8c03d414d829a0aee6ec8a02829b282407b89ed031a0b7426689f300c6021407c823f01ca00b465989f503820aec2d8821109b22804760814d01513b0601783ab072d16c607285b1029b16440a64cb385960852266cf311965132e26584cd0a0d383e05381290a523b8a659c02d03e508fe659822d005a07cc6598a09047e3dc2659c9f3046227da399ccb31e6d19360c9818f032a27ac4f6873313f510d6053812487cb017c036844307623764053861b0bfe19346a98091062a0f04726840906c210d409484c100360f9474f443580be37640538e4d081a0e4e09289ea83a30e4c0e881d31e4a00c4707835b0706247c1ef8c67086a354a707c3c11a050e4e01883610cca0d741d58a0114120e4c4f981cf13ea13641c1837b123e27f46ab83051e3619621c9c3ab072532a60c48ca887270d8c1c1837b123e27f46ab8305007a1964127860103fe17d44f88393039213644fa41f184ce07c42524cc9876608fc6454c8984023b02326cdd914020e7c769457786ca32222a9c2f713f50e461e381a38c0217d41c84197982227bc06b8f451c1e32344f840a79e52247c05383631ee5029e50180a70762281c0d3819d13d627bc7a98a03014e0eb450083b1140e19344ff8197140a0e045b541979406029c1d88a07034e27ac0ce8181826627ba053ca031bb215dc0cb89ef1e52247c0d189fb034a27ac0538a031bb219344ff8f3d13e606040578133140a0e0466489f101d627da0d1ca031bb215dc794891f014e065c4f78f3d13e6018c0c0823b034627ac0d38ca9140d068e79e89f31406376411d864d13fe161420485531eb1029e5018dd90c9a27fc79e89f30182022404280a7140227b418a819f0342068c4f589fb140e1614204840d06b20e045024f299e5228220cbca031bb215dc79e89f3030230440cb819b123e27b44fd8085047632fc7b2c20113ed376606a80d91ed115de257864d13fe15dc48f83830c9a27fc06080af1bb20d6a2bbc4af0c9a27fc5018f3d13e6018c0c080c11eda3d941ad8c0f061a28040448d570aed3db679e89f304763db27b2cf751ec93dde67789fc9eeb19341bf89fe8c9b280c79e89f300c6060432689eb034a067c0d3819913f627b450389ef0476021406c8f75123e0db46544f759eea3dca66fc36519bd3dd6501864d13d6067c4f6808503023cf44f98063033227bc06c81a513f608ec0d38a0706c632a2326c64d13de04c448f8f75140a02bc6e5464d94060ebc79e89f31822065c0ce819b123e27b450389fb01aa10543264f7594060ebc79e89f3081e04cc4f78c11032e066c48f89ed13f603543264f73815e01fa7b6c9fb033606947b589ee98b30b4462c40d381ae034c7b4c9ef1822247a79ecf691e623cf27b4cf6d1ed227aa7b8c4b713f53dbe26481f49edb2824794891e9ed704c44f54553818202bc1c0855300f53da660889ef015e04cc03f838b14093d965028d53027a06644f74f299eca04c44f581a513f6069c7944f678766280a7b2c9ef033627ec0ce8f289e7b02fc79e81f29ec73b6c04389f49ec30a040f94f5f9e5228227aec545141130467ae8c1113fd3d761c18bfa9eb727bc7acc13314093d5e15d814c9eab28242a28483140d16160c88061050a00246458c850b46003c0f740098012002c2c24255845e086c12a4e9b81f23a6a7a9c131123d3d460988f4f824627aa7a6c46b14013d2e1c184c91a920d6a7a4c36d14053d0604382391915353e1888d4e9e473d047914f45830206140c189eb13da108c07b81249e47036403283ad011227dc7a18f450c06322c0c481850306281c4f589ed01ee3c8c6558a049e8f069c0924f458bde3b142048f45030a060c4f58eab13d93d167a1806501120eb406c85790bea186c2ff8f4501b23c8c5024f45870e0e444fe4e0f9a8212bc2648e0e9e8708d45044f4186ca27f4027836300f93cfe4fb820301b608d46bd8255043627d279ac0e1051e247c79a820300763ce279ec1c703a209f2608ca0313ee28241de8c1101c2307c4fe83031e6a0d242f786031e6d30462048f3d13d606646084f3d881e10545028f3b8916281a79cc0d500e93cde06d83cc9e6b0db41b58365123e281461189fc8bcb036c2f285ff077a0db41e64f31853627e225bc29513f10206183830513fe27f41be8080887f021c25b440b83fa0d364f88a03096a0ef406d823d123e32346138a0513de3c8c1b586030bde0d2c1a68307087e102c5008f31140d3cce25a83bd0bde168c1a58013055d08f606d823d04020db42a647338e6627e263bc003001631da798c18308d627b2797c18108d627b40c6818b13f627ac12282a105e510fe006823501b60ebc032843e9e573cac4f785b301ee27b40c689fb1e5b35c46924f2b83062d944f64f298a8a281a5fbcf2913a60db45fb4f2986ca0da44f24f2784ee318402b811090bf0b8c170885e90c30b8c17088609e4b109420e850696ab2d544bec97d026a2b5253bc4990979284609a813b027a29da10fcf25043e086c5084f25941a087456f4b5396a626f2566cd5715890e7e7928acd073e280a792c3a107322802791c3af06d60f32790c01f06b53c7e02d833c9e3b0e6478c84d91e3718042fa83929e330e647694f17968a) (q (ReplayFast.packedGroup 6 0x131c2618a09046a0e2401a820313e227e463f8acf053627ec14889eb0a8a141c0c88a070aaa11a450040358302247c18c80350076332c4f84389875e060448f836d01a633aa1a9c14d13fe27dc0c0891f1ada27c401d8203063215a42e18f3f14110536264814c869f27ec1428f4e86330db479c43079ea227ba182cceb1e7107ee1dc8373060a3c720e8c37b13fa0dfc50283630302247c32683e4832f319c0fa407b80f63524790418f846a322a0c0ca09182227bc0fd89eb03023d644ff818f1405060650183b313ee3d0c6ec8c1113de07ec4f58185070627e40e889f30302021c044808513ea28044f68c29181e102425780090b0a26044fd41818706280c1d989f703f627ac1838a070302065c5024307940637641d981fb13d601844fb8f43182227bc0c285810c320e0c61a8307140233e4614430794063ab46ab41d18706280c2648f4b1a9229c40e8831906be2fd40fb41fb83f627da15dc013086908fe027838883f727e460889ef002631cc2a941ed875e0d9433a418f871630444f78f23140201fc03e80b3003e0e5a0a6c1d11edd052e0a583c5029a0d842188d5283073764122824113f627d45048191010e33220a6c14b140a0ddc6ec8301061a0c544fe8a01075a35ec4fa8f1d1411052e1bf8d4081ff27e414d8f6a81fb08c400980a70ace168c1a68d530502048a075c0d307990396537829b1aa502960928123083e10a47494013814a27fc07589ed00260eec1da8f4d140d004e50489f7014a27fc07f89f3096a0aec072801313d608fc20580fd030a27bc608891f047a280a072c2bb014a27fc00989eb081e28140728a07029606140a6414b802627ac08e80e5140e03ac4f6814b01123d320a5c9f701fe27cc00989eb00c208fc64585a3141202944ff823f096a102c0f640ff81ca281c07f824113ea2824043823f13ee034c00989eb00c209144fd81910b0217dc07589ed014a27fc2358651140103fe07589ed01fe00bc00d8021004e00b40f981f509863a7a072c02d029627cc0c182451ec2052c4f98183002627ac0c980a513fe105407589ed047e039415d8c85010e27d41638c9083073d744fd414b93ee004c4f5801b0296247c60889ef026630e4502414b81a6004c4f58193014a27fc20a823f040203f425a8a0881fb17c40a5834e81d7282407e89f3002627ac0c58085014a27fc1de80eb13ed03f601680fd048a12dc0f940fd857627dc4fd8a0901fa02944ff83bd014a27fc00989eb010a062c072823f190a103c5028415140e0bdc0a6c48b13dd03f605289ff14120ef400989eb03160214030823f01ca0a044fb80d31db615e44fa858d1ead029607e801313d6046400989eb01fa060c4f9828513f6053448f80a9014a12bc140823f014e0bcc12189f713ea034c100843e83071324052414d8706006c03e40a99ece2822052c02f014a0d6c00989eb029a02a448f414d805e02940a6835a814b03f4140801313d6006c01680c3016607ec4f9828513f6060c03d8d25014903f600989eb00c208fc072802f01fa0eac1e283c1140e28045018193011237642c08c850c0a10242068a05031e0d741b183791e3227f20c7c0fd078a281c00989eb0756064c5018dd9047e0f04500808900c215fc63a80b3003612bc1a9807b123e13244f98f6503d903f6501802f031e0d6400989eb01fa281c2108a0503020c1c48f41819822060207ecdd9005e063c1ad84af06b20f8c204801313d608fc072819307623214042800913da27cc07e84ca829b004c0a6434d8402322400281e8860f004c157c4211aa5063e009818393d602a448f814d86fe354a054cc1107023d6a052c693123d02061e28f5e802728244fb801313e627e407c80fb005a0a6c70781f680270204058801b00260804205891f0c8e27fa009c0d3014a020406180f713da021411f802f0152281c1df8013123e03ac4ff814d095e0e0c1ad414d982227bc069843f13ea090c2a940eb81a612d4075834c8027029403180f713da021411f8c8b0bde15fc63a80a7029a27fc25a82af0b3e004c140834f081204a20a6c0a501ee27b4042823f0102030c07d80f9005e05341b18662829b32fc2bd84af007a3dda054cf6700c6034c052808101ee27b404280fb01f208fc017857f18ea02a44fd814d123e304417b89ee829b029403180f713da021411f8c8b0102030c01780a7029a27fc25a8f330b3e0dbc1408cb914090536218836106b212bc1b18cbe8153030c12189f503820abc05489fe814b020406180f713da03ec07c823f005e02940c78183031a281c4f789fb18220914504891f13ee27cc10080a913fe3d242a640a9886230cc1b04081804e00840538081018a05344fd89f9052e35c2040c4cd13e60c1c04089ff0b622822040c307099a27cc15d80a913ea0eac059806301ee27b4042823f078a0f045038a011412063c2c085f7072a020423bcf65123d0c1e07b80fb060e27fc1e283c108ed0c1e50184cd13e60aec05489f5141207041d580f713da08fc00d82af096a16a421f85f3031e1644503830707862802054c14d13f602a44fc82971e5502a61d584cd13e6018c07b89ed010a08fc00d857f191631d42f78a0901520f044ff8a03096a164400982af0b63102c4fb4591875602cc1a586450b6102a607b89ed010a08fc1d584cd13e6018c05485911412) (ReplayFast.packedGroup 6 0x7fc5a14241840607f44bc423d967e25dc1008b3c845b00b400d81e08423013403e41fb9c8212a20f9c2df036206e20f6c329094d0746085827c839306c417d85e308fa150a0e0c1b11b7d06f629b813f0b1219720c7c47b0206347a0c1cab7030629fc09d895c830704d40978942830302fc0fa414b97ee0dcc4ee40d380d6034a08ccaa116a903fe16d8e0081fb110c58840eb85ca096408e844d164103961718e2881c7111c05340a9828e11fc4a540a787a60ca423c83ee814b0b5c75a4081821e387469940718a0613ec15440358762065430d401381ae063a007c0d919d900260048f4313ed0026054800913e6003c04080b1014e27e414a8c7f0e35002600989f1037e01c4004856318fa07a40078081018e060448f805f0232038c30d4009802627c40df8181123e00ec038800f006a27ac04080c7016601d46a9813106c627bc147814b063227dc4fe89ff014a34241868cef0812107425786631b923534004401380e200d44f58081015a060448f8013026227bc14780e50ac6052c4fe80eb0b52168c63a85f301fa021c04489f51df2280207ec181123e020401a89eb026227bc147814b13fa354c063805f1916337407f8a0715b227fc1b68cbb063103ae0388081006a27ac0c0891f026227bc14780e50ac6052c4fe805b01d627e46a9894903d103ae0c0891f029627f404080ad0156004c0de800500660c6418689fe81cb003c0c0891f006a27ac0388081018e017c63e80e30c3604640c58c6f13da27d41638cc681c7021c042800b13ea27b44c081e8814b020401a89eb030a27bc1478193140e060448f837306ee27f456c8a0480e3060423b400f93ee02940c0891f001e080c10080fd13e2071c4f9400f8102031c0c0891f00be00d44f589fb0322038c64585a30b06186c2b180a5016603ac4fe80e513e60a142cf834d029a280c2578071001e0c642da89ff081232d2072c0a5006a27ac4fd81910302247c02f8081018e038c30d856301d627f40588013014e3d444f78acf01ca27c2071c0a513f600d44f58081016202b400980870112002c4fa8a0101c627c40e48c0313fa03f4075856318fa053456789f2829b0a140f440fd810202c40c0891f040207cc4f940eb8102060448f8013014e052c147830681c7029401a89eb13f6060448f820301c627cc142869881c73d8c052c9fb014a038c4f940e5810202cc07240e381c602144f680891402021c4fa8d7b13f2130c295829108da141a071c03513d6064404080c70162060448f805f0c36322c2b185ef1406038c4fb89fd0296080c4f88d8b1ada27fc25781ec81c700d44f581910302247c02f8081018e186c2b180b3015a02ac00989f701c627e4148829d01a627c4072cf351d9227fa069c1c71a9d0296140803513d627ec0c88081018e02cc0c0891f1aa604c44f7828f13ee080406980e513fa34244ff836d014a000c0058cf31911039601e814b06e615ec2b1800b18fa07a2069c03503c614b412e82b0806b00d415d40818102060448f80d313d6064c0c28a0713de122c6a940d38576020407289ff0302247c01a89eb03260abc5034035940602a407289ff006a27cc4fb8181123e109c502837701fa180c0754081940602a407289ff00da27dc01a89f30462060448f820101a6004c053818313ea02044fe803d06e6052c2bd85630112002c63e8a0103d20f041408d51069d02060c189f5015203944ff806d13ee00d44f982310302247c10080d300be029c18680811916022450083c11aa227ec0a684af1eaa31dc1b18c28829b03944ff808914020f046774081830627d407289ff00da029c0a680811aa20d647aa89fa8103168c0c0891f00be27dc06980a9006a27cc11880e513fe0f0450080890af2163410080c3030627d4053808113f60bcc68e8281056e0b1c0f48ce313d90206072808113fd060e50180a901ca27fc4fb803513e608c40c0891f0402034c02f80a7010e070421f8d6f191612bc6568567029627f4186814d181e0d6c5008a090186136410882e1194227ea0a6c181123e27dc01a89f30402280c2b3814b13fa03944ff836306f203f20a5c03d06e63ce208cc2810026029c08c8f4e81ff004c053840902360e4a072ca0313ee00d44f98181123e08f450440a580be322c2bd8cbd0b46001408e81e8806b27dc0698181123e017c009806b029a02dc1168241048a28244fa89fb010e280c1d980a513fe0db412a89f1038e179401a84af098e13b42a284d913f2281c50083531e5e15dc4fe40358302247c4fb80d3029a09044fa8a03014a27fc1b6825513e200d44fc80e50a7a135a052c0351406053412089f51412030c4fb80d30302247c76484c913fa303c0fd8a00806b05344fb8a03048227d4043822d014a00d407f89fe806b0e2401a40a58302247c4fb80d3029a08b412089f506c609544f881c71406021c05b806b002627e407f89ff014a0e54263835281ff060448f84c903a2052c50340a593fa060448f89f713f2034c0a68a09048227d41b1825513e2280c1d9805f06820c0c1c680a514de03fc14d89ef13d6060c2f78349082a3cea052c181123e017c00980a7095e130c32280a50bde060c4f542558076080c03a85690b8609521cac06b0302247c009820313e227e40e38a6f053a0d4e1378d4e829b280c4fb8181123e05344ff8353095e))) (q (ReplayFast.packedGroup 6 0x6ec0c1817103561a2405d82f30bd61ae408e87190dca114426544f18816145c2c1845b09e211fc2998653181a2dca205c6890b06102c22d8e7a8817060c08081ab0d121a6c035806908160a9c6e682dd0a1e1b14228844d0e311b1629886550cbe181c2f182fb1abe15043608f090d89102e4f186dd0db621f429886550c0e3c2423c86d8830702e40d585830d3602ec034806703062614630844308b60bac20586d709961b5236bc0b901760bac03386b905c6250a35cc06905c62bfa205c0690e4e1bac36f82e108151a262c180b9015a01a403386890376117c08681828d13160c034806708be04622c1c69b00d601a403380150e0e160c18f86f90dc21c0434482d903623c5c56a897d0d721b5c1428cd48dc31bcc6ea81010e0e0054036806900ce008400b81110232114423385370caa174c3898541152e25fc24183df028e1b846978c8f0dad1c4e2e9860707e213dc54b897f028e129437046f98b060c7c34d8707017202b40dd86f90e0304346cb84048df306ac00a86f308a21ae436b8d891c751ae600a806b00d20a9c16e8dbf05ae1ae22c1c69b0df21c04034806b0b061c1c05c80ad00da009400b81bb1da21bcc19d845117ba122c6ca47019baa3afc034806b0b06019c08c870107fa2f3c233470180d2019c5a946f9802a1b5c34d870700d2019c01287010df2110c189871303562982389c015130a3a4437046f9802a1c4c37989f10df21b5c08e869b0e0e01a42268b0693e3005436b869b0e0e0b8c22a8e3909e11c0600a86d7017602e403580690e011c4e00a86d7017602e40358069004a005c1f3833b0e032e54580828505e62f4234dcb8d017602e426a82f313e21344171801500d61c04389869a93e313546ff49ef85020ad24f6c06b00d20ad412e8ef693d7080c4d149e38a2a145c36e49dd80b633fa2fbc2430bed05864ee816102ba2a7a4eec00902b628ea4e7c083011228b24cdc50b0a1a24024c1c3ad07360f1c64e809a9303117c20343a988f20ca41d4497b9792103c5e24307942e0c1c50d83a1163925de17182d90cdd259e1d983cc929303bc6498124833b12540ce848c928b385424a4943946e26ea0fac509192901ee1c18f4b099200c403d80b103e924de2e18d0719f519b6042866c91bf22f446f832711d124d623e84790ef5222645d847d0efd22166fd847b08f21e4243ec87d08921144444487d90fa1134442491f87663562486caa5001107ee16b824d03ba07ea0f6c479065237cc0f648fb893236b21f2c3e505f5230e2858c2c8ba30b7c2e8476380323b923a8c2e10d791c6e4a2813515011c2e5088139026624da35ec2fb19321762349c2e318ad19d617087628ca30f5c1ff464d835638ca316c4550c5a3632323cc0d1ac9132e26585368c8b2ad45a8812b15fd19061708c648c5b2a5c2418dc48bef13fc28281d68be33c0c23a45e585ca3142236c51908d9053611d814c8baf0ecc76543b5876a37ba2e1c3af19bd032601b80c8851f05dc14745b587ae3ba22d9c52d0bad16c60338eb68b2309a474e44a585a23aba1c4c38911f5099e13384a48b1b1074331458580ae316a2c1c4fd13c5052e0a58bf706de0dac1b389d08297052c2c1837506e2276a2c1cbef06ee27320a5c14b17e115fe6f58bde88b3325c25641a788b2069c634457985be154a2bbc5cb051515a653986211949155627a828a8aa70964623451b8a360b846518dcf0a95153630f8497094d148e0d88ea089f711e469c418f8a1a063a27cc50919a1136608d811718f1133623d81030ab9132e64c8ea0898f126425c414b82962ff225bc3d90913387466144878c3e12a223bca8f137501060fe81bf04420104486446d893e367a0a7c489029d11a616d809508fa304c115443582a605e2209c50b0a1a23121c4c453089a1144461431380b2104a10fc389043e283a122c43d01de33a20fcc1531c4d074e21f81d2832f0aac1568245032d074e21a880f08da36cc3da882b0a7a074c4168ed708920474573896704062bf20e9c82f09a220c424c880f0a4210d43da81e508da14f429d8db310560c4c35e86b908d200740168031067611dc76d81f903a602fc061824502460d6c68a8b6f0872206c75883d108fe0964320447790520ca44cd8baf026a04f457785b308ed11a626881f7086a11b429d8271101e1ed4268883103ca36cc157882f0a7a20ac414846906522d8c101899a88ef2d1c194882888db11b46a1882c88db203c618881b04b210d4415831307a6148c268882f1062126427c862303da20a2234c80f08d20b8c5c589b103fe2dc2234cc7b1dce3cb411e41a19db63454167824503420bca21fc2b319e110d623083ef04e2043c6a38339867214ec188440b823a2bfa1f7c27709fe14fa189c50b105d069e1eb8d2b07fe016419c802f06260c3421b843d034e048c3858db687cb312414543e38c5a38f21e4c3af07910ef665287d4877304c4099893487570b5c1688750872b14346a2439393a20e6c4e74307942e2c4a14ec29d060e1fb21c4c093043e2b741108af486a733d41ac434f803a00b4088434d81623392183cd79053a0c8c3f142bb8216041c25142af80b2336a14ec9831af1028606f80a082fb015c029817c81eb03d46c3429184ba2edc736428f81be014404e425599ea0d72120c487029d08f611e824112f6) (q (ReplayFast.packedGroup 6 0x9400b802303c2005411e81bb09163a341cb817108e50056010800b0a7a135c22f80170046078405680bb08863a3410b8101013e005436486c10d7e07b424c86cc802b01a4033821f02622492005c01700460784005800300ce00544ca82a71371005602e80030402005202ec00b000601ac5b482a71721002e00180d5001600541008203130d002e00180d500d601a4033800b12b625640fe89568017025c00180b901aa041405681bb02ee05c40ac806d00d6019c02e800b132e26744b68927130e094c1258085031633342b6861b075e2d9a005c097000602e406a8105015a06ec0b8815900da019c00581fd136a25c420780e905020a1469289b081d303a40c5858f023d002e04b8003017203540828021015a06ec0b8800b00da019c4c8898b12d6103c129824b010a062c07484d5056a0a0464283af13250416001806900ce377408b810503fa24f208bc13b026a07fc53c410580d2019c4a040d58046005c0f04097804201a4033809704ea1c2c2c34097800601ac0348067047a3b9c09e81331d8607f44ac4015800601ac00a813516ea07fc5c8401580d601a456f81ff15d1002e0018e3b049a00540348067002e008c0f086fd03ba262c56f813516e900164928a41026a087a001ce950816116c353840b1d2a117c3518003000a04ac20584430c16111c74a845b001619543038d8108f21a7a002c40b1d2a117c351800301aa045c08e84470a2a102c221860b1d2a116c005865f0bc619742c486550c0e194c0028509002a01741e98097025a04143568145038605342d081430cfe153c1a2813f056e02ec036806700460ae410a89aa828705342d0825b00ba05340a185a0828b182c0018e950816116c35680150886111c002800b0ca61954303865d0b12197c2f180d5023a025c08283d3022e1454284805d05f60bf41688231038607a42d0825b0287192c250867f0a9d04fe250864a812f145404b814481ab102c74a845b0d4d025e28481831b020f4c11d854103860fcc0f482ff007a31f42b18c88801714c425885130e490016033806b0006002c098840b134206d4002809700d6019c6f8899e812f01ac0368067133a005404b83c70c0217d41da4097815a01ac03380170736027c493400b8816000c00284cd004200540358097027e050c096800b16962a5406a8275167a00ec182400b82b201ac2458aaf02e205dc5968a4b0316002a0a1c06b00ce25e424589a4827f102c0018e9508b6071204bc15900da01ac033899d169204b42458aad176605c40bb81931656291c005c0e90b160322002c06d00d6019c00283af076226745d9813109162d22002c06d00d6019c4d08bb102620eec5a5848b1769000e036806b00d2000c5788005075e2bca002c06b00d2019c00189590042005400281b5026e29ec13a8adb007601d42b58605079a2bca002c4470816110c34485130a6219742c4806b00d2019c001895900da2bc400a813f00721a0c57940038c161ab4036806900ce000c4b184b512d1000e2058e95028606bc0da81ab004201b403481370006001401d800b150a09d4571400b88b60d1c35340058816111c22185130a6219542668159002a01d42b2856f0016254c002400b812e026416b8509088601b4034800b0c7e0e8c58c400b87760bba002c06d00d228641d78a1c8007102c22384430a2614c432f85e3099a056400a80690006001403a856b0c0a002c0ef81e7079a28720f3c0750aca15bc041859d012e15ec16b823b05f1077e00a8069079a2b92005c021099a09d40bf4005804201a401d8037001209d4506400388163a5422f84470886144c298865f0bc61954303800b0006001401e81df047608c417c854107ee1a8a0efc4470a5e008402e8c8b0b4627bc0f4400b88161a6c25a84470886005403a85630aca15ac63e859b0c0a077c2bd800b18d607a20efc40b0042111c22185130a62197c2f1801500d208ec11881e705f20b5c0ef83cd15ca09d453e469b899a008400a806d00d22a1413a817515c62b4c01d80850af608c457d4143888e102c22185130a6219742c4801500da01a409f814300721a6c56b848b16322c6c06a83b106091a6e25a8069163e111c20584430a2614c432e8589028604fc01c80150d0703541d78304899b3a54205845b0d061a6c74a840b08ca1a9c35984cd0d451a6e205845f1d29102e20586898d5a182e2698e948817102c223c4470d65161e0348067142213c64aa812f1275111e26a8e9488171aa4205806d00ce0e3474a440b863e12ca153c06b00ce080c0fe89a28307111c25886550cbe181c2f18c5d1e1100860c1806700d213c420580210d12005c6ea81110232110c632806b00d20b74153864105c61b542c1c25f1cd513c60c1893e88171a6c34487230d721a6c344872303063754080858300d2019c08c845b0e4e360430586230816076438b873713c21cb2205c1830d3602ec05c806900ce33c461886df05d61bac16f847683071a6c05c80ad0376060c0b8840b09e22a5c39344f18d361a242058723017202b40dd818302ee04040d5806b00d213c408e86df054e0b742c3860d1b021ae623c87168b0f17846af86d089e311240d5858306c601b4035806900ce2c0c4ae8aeb027e284c2c38589006e2c1430385e1075e36042a0847905fe0804127440b89e2102c14080b9015a) (ReplayFast.packedGroup 6 0x1b0604289ce8bef14244cd42c5858a17da26cc06109b1069e29281a683e70b440f940ff88fa03fa35fc25d1e4d1ae611a891e801f062400746b38942240a356c3af1db10b3667b82cc8d5311e470146a785ae0b4440f458f85ae210a28ac3ab0a2a389418f8c1503b2008c24d85310ca6171c32a858f0a82142416b82d10aa620841e98ebd1c8d1a8e16b82d110491a7e16b82d9089a1d6234dc2d705b21d52326c2d705b21d7a28ac5150a2e0b4442e45b585b20b443b8440b836237e21e1cd031bda193219fc40b072e030419f83c28aaf0ebc70f433d80b20cf20e2c3d71b1a16d408481c487d3142424d8d6107d2155a344c2210202051c0b342459b1e008c1228d168cff333c1ef81c48cdf07043ad4579888612522a9c81f0af221020afc563191e0b7c6dc815f0aa61d62330c79d08fa2392328c44d11b51936241814e8b37120c6818551072d11ce2cd8f0d08e51906320879908f21e3a320c47b08fa2382305c74708fa1fb2304caff026a26ea2f8c1b112ed174668a8f1505e5132e45384791141106626584188b9321fc47f86111085167622f81b4883310643ca459b9e1a1e5a1aac2d905ae1d72136c15504d90cce086870104f20916199833102850546294835508ae0f5c1228e5e829f053c1ef815117f1163e16b82d11019132e23d84790f1507a613081e8896b132c23d84b48b171fc423e874a8b0f1d2423e87ee8b0b1e9423e88e8872b0c8c1ca456d881634fa2b5c7bf0a91159616882d71045158e1068c408ab703bc7a34551854e124a2a7ce830221144e029805702fd041608283fe89cf340c6f683dc899b327c24a44cb8fd611f43a244b588f21d0a258c8e9107223ac271849f0e6a137410688a0894b113422888f489470b5c16c875a8943114422688f688e711e43c6445b86462a2a223c031003e078220cc47d11b90f0e4a583c30815053e1ef814e88170f642f880f108e9101e1ec850685d30b6478240c585ce0ba406243f79d5617aa1f9ce4519e10e8e08783a281ab099406a82ca87570b641d543eb822e12521eec4831b550e8e084803287270934651418f87a6063a1a3c0ef05590d162c88ea6863b0b5418e8b731232369218ec76508fa219a172c2d916450b563a9847d105102e605c8935116d0af645f847d0f05085e16b84f8815302b446b889f05a2142c43982e50a3a085c22182bd0f0a08bc23d80a8857b227c168887305ca147411782bb036a232a15dc479118108be337864d1831085e05688d7113e21cc3828709042e1e1411780a98152232a117c47b05a2142c172851d12ee307477a85c5183206b40d98235077e18247268d05171d085e056889f05da21cc46c821711ae096428582e5119620d44608479146503ae22a8650815b02b411782bb1e2226bc07584430d7a06ac71c848e81d73c4429b8653048203aa15dcf11135e21643b282bb0886144428482bd1d4206ac247886708fe11f460c42bd8a12176c433847d1d990aee0d884ca845f02b4788822f022a22dc49a84f8845f1dec05c84f8822b11ec27c40eb9e22374c3b740ad815a0aec4d780eb0476056408a81ff888606d608681fe81d70aec4d780ad063a08ec075411584b2302c3988c6b09962c8432a865f077e174c2f182bd094a328c117834481d7056412c82d50dea1bc446481b5088603ac2ad81330d2503ae07582590a2e11fc24781ab1ce6312c2e883bf0cc2045216ac2d507d639c216ac2d50e610c7646286ff0df6235422881b581d61cc463584cb03120efc27381b51c990aee056889b0a2e227440d8e130f9d02b64368859015a216415d864105ab246426540ad90d20b442848871101e219c18e8479071e340c05642bf823a096417282bf188d02a643982d5036202a2120c2e5181a320c1208c50857f17242ad85d3048311fc12082be81531a4c05485d08483051c4a54217821a0f642028b1110e60b946ad8241042e234c0948553023a172c540895f0bba04dc750434581ae15420ffc1ff08010aee08684431a560aea196c47909f10c16228886885fb142c6b942ef99ea198a15dc873089a21aa15cc3d703890a9e05980c10375019e033841907320e844984291821a0084203840100b636c2142c10d130909ae22688b884b73b9c5a7424b841a316211dc2d105ae206a0ffc10d03fd087e03482b0842f308c024817e83ff141472941e9869e09f20f3c1dd14e6093431385af180d000e001858481eb000c07a41df800636ea0e4c00309450716001891a8387000c15d41b780060a420d7c0031a9d060e0018c02829b000c74f41458006253a0a1c0031d3104fe0018e96823f000c1354117800606da062c003018900ce0018032820b000c1ee40e98c6a18aa071c2d903620bfa06aceab055502f616c81c881770ca43bc40b988f611e43bc40ad8b8a193c3048c83015a0834604887310ce038c43540ad917e236407188d081470a5c76a409788a2025a04fc51703e9025e27d8d2680db028c6d18051080901ae077812480d33a6c0924067872624b202ec36917590096181832c8047043468b8505080900860868d170a0a100200bc51108fa07d200ac10314f5002e1b48b5e80070084005853d002a000c26987068007000c010800b0a7a00544f682dd088614dc32f85e31c52134c71d401580060084005853d017a02e4056806b00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x43c082436786de0d9c328436f97c227141b78be486cf0dd41b389c68dbf37a436f8be306d62f8236fc36706e22f9a36ec2d1104d1b6e24c84b90c5212a22bbc51d0a9215dc33c44ab893212aa263c629098d1b5e16b82d90ec11b5636a86d712011b6617082e310b51b5e191832711d91b56192832711c518263048bd68d9b142c6f2465193960da45f4445188a21942364ccf508791a7e20f82ac8d13250c57f466f84e633d2303c369170917260ee88348b8f0b6c04a822a8b371304792458f9b520ae608782b88a2f163c28b836906e62f9a2c7cbe3138a0db45f0454f877a153c185812b0ac515fe5608ac506d22b1a2a9c3bb0762276a2a7c12d0a9e154a2b9c37306da2f2a2b1c94712990e7e1cf8acd1585154e54d83691539153e09b813115060da454243b9943e0ee451e4537821a0cd228bc9c706ca27221fbc3f713310ef64b083bd0e3e258a28acb9d026a2baa1fbcb9706da2e6a051c0a307ed083e4ea820f13bd13ee27d8ddf132a08045ba44fb972227ac5b444f380b2153a02ec05d0ae511d6733833a881700bc00f8110880726444c98365131d017602e837306da2eaa02ec05d17610fd6496893306ca24ba1f4c9b306ca26d21dec37306d22c621c7c05900b609fa174c57f05d22c944e0431d9b66084413f430584fa141420142e997b20d944de42df84ee09e402b8c2084af1d5c23e88368437228423e877283ff23d423d879c83e70f640a8830f08e907066a581c9029906d62418d0307be06d20dcc61f0c0e129c27983f4836b37b4568415187b2364c4a5409f813e07040da844d08a611444438871110603ac0a8831f112212cc44641b58382027c22881b503720b7c3cc41b9836a07cc04f84530382145c299865f0bc606e42058782837303ac18f85170a66197c2f181510dae12cc20587a6836b027c22182e3036a06e40d58494836b070404f8451036a0b5c42241f3813e114422681c10a2e14bc47c85330cbe178c0ff840b0f41005e16c80168383070404f84430a5e114c22881f310fa0c1424183df187e086c44041f383e6027c0e0825701d60c7c28485110a66358432a876905d221e212bc44d0ece095c23e887684af0b6427c41f3813e11440da81f28437176432a86351c0a0e3c68141f38382144443f88131c261f120e0c09f038207cc12b85170a66197c2f184510da2114c0fa831d0172145c299865f0bc6086a18ec45108161d5a12bc5170a66197c2f18451089a102c3c9421b9b4a06ac5ae41f3813e145c0e0844d08a207cc12b85330caa187c18e81f5077a145c299865f0bc6195431a861f0db2384c6b08d850fd60e74685821b1c9d0ef64bf881e863b070429786a70b1e097c6aa8d8484af21042528e130fe906d604f84430a5e06d20e0c09f08a6145c221852f0a1214cc32a86530cbe187c60685e3036a0704075831f1b5e128c1de831c838314bc04f8443036a145c299865f0bc6194c606865508a61134284869f04ae070418e42578a121e7478288e4838314bc28b849b0382305c12b8d54877b03ac198859a85bf0b640d882e3037107ce28b85330ca6171c168825905be0a3409981b8838314cc32a850909363584325831f0779027e04f81c10f9614dc32f85e3102e093471480e305ba1dac170858310c5070628b85310cbe178c04f81c10c9a0fa416f84fb03e61dd42fe882489f7027c28b85310cbe178c0e0864d07d20b7429782b51862261468a805712a10fa61f482f90e9609343af41f38fb207cc3a541c18a5e0ad404f85170a62195432f85e302be154c28a85b903822014427824d1c520b7416f85c9115d07062fd81c109f620f445182df1c51154e47f87fb108a17ec71482df1151145635182d70bf6213a0e0c7fb09f61fc204fc09f0aa614dc32f85e30a2a07041268d2301c61da20e0c6cd0a6e197c2f186550b2614243a788150362038c0e08f05093637d416e86891d61145636685148aa7027c29782b50ac6154a2e4cc311a2a076472a456382be158c16b8d231c4621fc23c88788ac714dc32a86d51025154e29b865502be1f1c3e284fb0f85145629b86550a121cf478287c28287050c13b446d842236cc74643bd87a236421b0c07f009236cc71f40ad83ca11b204fc5170a5e0ad405685310cbe178c1b0809f077a1dcc2b1875a877b07cc0d883bd1045027e25185170a62197c2f18c31130a015c4a88d1505ba027c3378e290c150fa616c81c086c3145c29780ad0a6219542e982b502be0d842b2809f0996158c2e4847910710d862978360878708045df43619ca2097c730415f9d1e04344ee8700815b145c29782b50786302c7128c150caa076461883ab013e02b425a81dd12ca0b946c18836815b0f0c28b8e25063e02b4075898108be3c1c6c88945054e0f6c2698360815b0f0c29782b50a2e30540ec8c310756302c32985c70caa174c04f8e25063e03ac0af861f015a392c36487708787145c29782b51c4a305418f81d90e0239d4728825709fe0f0c60586530b8e19542e98517182a145404f83e90aa618440ee87d28db325fc26546d788161eaa26cc2d105ae20720a0c4d902811b5640a84fb10211b4616c82d70ead1b3616c82d70e9d1a260ec825f1a660b2c3448810863b0c7431f46c985b2374a056c52f01591b1606d89668c4b117431246ad81b21ab2199cd8f0665) (ReplayFast.packedGroup 6 0x16c29d8cda802b00141378211056a13c400280bb014609d41088067054e0d34002826f0176174462a80a304ea084453782b50a76005418d839681770ad429e800504de0ad405d8edd198a14ec0d740bb800a09d469f800504ea084411e89af05da04145b28129015e06646fe80bb144e3c4a082c9af05da04ba05dcbe513b202ea002c161056a00146d98ead0209001615a853d02c2001415a8d3f04e2043c19c84f082c3058415a833506c2001429e81e989ca052a0b0c00503d234cc12a807f01c21bb403b8ead00fa006c057815701620bac15a853d02c219d436f4255856a14f40f480051a660cd411ec367046f34342a8835e83d30ad429e82b5000a0dbc6d9827109e104be0978e88820b14f41824005800a0cd408282b50a7a34fa097c71b027604bc4af4105800a14dc0028271056a0ee41b78cc50a760412002c2b50a7a0014011823704fa098c093823d04fa098c0938d3305da08ec4d784e5092a12340d5847f03d21a4c407423d8fbe1f043f0829d023a112458b4237800a074e15a81d31dae09c429d8255033a123424a847f035605c439489af04760bb40f486930f8107a61268e2b15f225ec4354005856a14ec0f4830504fa29c413e8263024e1414209800500fe02860708494800b02e46998067069a028411b81d7000a1ed211bcf0f047a13ec4158449105907a615a81d31dae351c0f481f7082636cc05c8eef046e1d042f887c0846f02e42098f0f046e08f60d58e06846f08f411b825a86cf0bb41b344f1829614ec12a436786ce19d443086d9195e0d0c081844f159108de09e81331d863b9c110892080cf08dc5088f13036213c200ac06710ce1f743bc88b7117a005445c455d8a4e14fa1a2c4fd068915365cb83bb173d116e22d88c0863339fc18c445b8f0a060441a43198fd21fcc3fe880107a6116a0c0c24d08d102fe12e85270302318408480bf19e1058618c898906ca05845938161145e2a4a164cd7b1d4a0b22107c9e7041e0db41b98bf284d314b413442bb8576232a272cd0d0cca0d7418b846e89bb149c56544db88fa23b2074c0e909b90ae608482b8864314ac190418184ba0d1c0c0827b045a02fe7538c6d1ada0aac05f8124868f09746788c610216041c6658ea683030d3c0c08ea5068e3a9a0c0c2ab0552060403544bb801224341108ab084d309a475944b18afe158a1a2c5010a0a0d12255c50b08f21b6a1d5cb8117060db4201432b91be0ca437943219c1203bc75342bd84ca0702038c2f1098601c210dc31f0955055634786470c3905060a081550f161fb42ec865f0bc606c4652883882ab05540a084a282ab050404f84f908fa176432a86530cbe18d460685e308320f643058d7d04ba1d6c714839305ba086c2f5808102aa06dc258422989ce027a0e4c4a309f1050604f81410a8207242da825d04fa269c080822905b21e3c3c4855d0bb21e1c32a86531b52043c31a8c0d0e6a0f640e0878c8453027c0a081c90b6a269c12e827d05b21e3c2ec86550ca618d460687350f1a163c0e48141013e16d412e82d90f1e176432a86350ca6303439a878d0c3e126c25d84d30ef1072604f8141045207246d4825d04fa043c15e89a705b20b5c12e864d0eb214d432a86530c6a30341ec8735036e0d5215ec3ab028108a604f84e70393050404b86d0828308a415e8d33021e36a44d3809f04ba050427c85d90ca6303432a86350c3e0c8429581c9080d0c862c58321107a1cd441d43219de229cc47742bd82821444190878f057a1d0a190c5d90cbe178c19081b10ea10c863e885fd103908a60a082290f1e1d0c28882bd9c261d52114c5d909f2197c25a82570bc617f20edc1dd0451050604f870b04ba13e40a089a71a6636a408785d90caa18d423e83d90a9a070418f8325073a364415e8e050f01050612e85d90cbe178c32e85890caa18d430f847d061e0f642a684e70886117c384831f06560c94190839d0f061df43a0868b194634d426d8d8503b608d41298203020213940a04713812a369a385c4f90c8312d432085111c26095a2a6c4b31cf21eac2ec852b0caa15342034709863e0c946c8876e8e0f099420346f3864a231a12bc25708f211ec3aa41b9820206e2273c45509cd063e224818e875314341d4468181b232a225dc4a7064a12ec3c34417882e07d221cc3410871061e0c38348829b35f41ec814c819f033c4c145cf82aa07ca2b6c0c30b9d0cfe34086f313210c3e2b68d3f1a8e0c3c19f445388a611343be426b88a609aa382ccaf135e0d0c430470188fa0e9a2c5c5870e6a162a37fcdd716ed1bf625b8d168df7028424a46f98e9a1fcc04a87bc8de71a044ce81fd13691bc616b82251cba38a2375c17d02f10cf619e8f1f04f91b960fe828a874735f46a383a31a7d1b360ee86cc8dc307dc5378eec8db70ca477d457390960254473401583ca047400a43e9936e15cc1f4458586861b6a18cca35151a002207ac03301ea03bc21d403b80760c62277c90d154512ee19183270f150416084810f00660c4408244b18b0a12c439a847d0f4d105e27786cc8617126425d4169836205a2005c30b082e0dcc00546dd96ca1ca40d282ca873f344c2e84307888617ea033c39f00ce04b418343a386620e8a1dcc3fd06dd096e1dc8b410442096a328c2d70db902ee3bd80bb0efd0dbe2058336820b)) (q (ReplayFast.packedGroup 6 0x17fc3628ba080f3266401b805f1712020c5cd83b100aa031c058839b019e0f1c127821d0bfe26345c3866d006a358c59482c7172500060418b9b173e0ec402a80b100f210240f5800f00022e2412d8b99019e088410e8b611a262e1a12dc05f13320e0c61441eb80aa2e6c06380b30bfe0f1c1d0839b172a2e646848c29173a0df40f54079973e06240418b9b0762031c72681ab00aa017c4cc83830dee109c249405580f22e6c02a8b9d06ee26641b58b9706e22e541b180e1168a33f412ac13315d5047e11e8b9880f32e6c02a8b9d06ee2664070849280ab09540598ba100f2096c5ca8cef061a3424257859b084e2bac5c48b9f174202bc05880ab04e2290c02a811f027e0bd42a28b9284e32e6c5d08235173e0ecc06380b3010633742a28617172613b416283971b39096e5cd83b3018e0dcc4cc80dd1712290c1d083cb047d01e65cd83b304aa0d8c06380b3015e2b645b58421172a2e641ac837301120e64017801f133201e406e8dc3168a2e245218aeb047e08d403081850ab109561b18b9b07ee2e5c1b28ead172908fe3868c8d16c108f60ae846b165108ae0358aea84333c5c09b84230ab62aa2105c13d168907ae09e89988137026c04c821d02b2359c5c341e9827a2e720e9cb4513323c5c09b85a5155106fe1c9862114e50056132815307aa0b3c16e820b0029068e42a8911101206fc3d6850b03ba068a0dfc809122206fc105885503ba074c00a41bf837e34ec45941d385ba06fc45983d505c6224a0dfc855037e20240ee8910837f202442a8393049a176c2dc82d31229068e404824d08d223c20cec2e10029058e17187c082ab097c2e84121897613ba073cc4d1c92001414240cb8a3a0a2c7428c508097012c46780cb09c62342065c04b01ce0b7409082ed01960552090c0e705ba012c46788cd019630c40ec812111a1055666080bf11a50486271815481cf039c02580cb017e135a073c0cb0fc2012c467886b03ca0b8c3708b928197012c002807b8566135a026c2b30009012e46884d10fc2234c41685111c262332020c929149e0db4529401985c21f6a004c0770196012c140825501ae08fc0d1804d02420e2c6e5807d015e006c004812b003228fc5348a65142a0a6c6558dc3148a29b45338063046207f403d818907760d9434e8c708033002403b80cb009609540d1804d02420e2c03e801f0036372c05980af047e035c14081630082006414d81250812039c5be8b7904b62dea073c22101ce15c42d1807b174e2e9449b8ba280f708c40fe86688033032c12a81a3009a01dc02581211b9602bc059838b00fa006c00f80090256010411f80d7047a074c5858b0d01ce0e8400c4041871601ec6e1835b0456074c2578040801301dc065804b04aa068c0268121071601f400f801b1b9602cc057823f01ae00245538ab9157a08841d08cfb00322aec03d835b095e07ac6e1822a82430a040ce81e9053606fc11881fd0cd216842b7827114d604e4004404d8346012c065804d191a30940ce80af05260a7c09085011b6a01a2090c04d184a012c06581a3191a067414f80ab0432048422385b08433068c646804d184a06740578125005a07820d1c23f019601dc6d9838b0706068c13a8218834736cc1c1838b047e0954025828100ee068c11881fd0cd216842d4856f0be609c45358a6714d2299460d83af1b8210244a44271836233320d1c383071608fc12a804b019601dc13881a3057a0c141d082a6860b2e9c5f5829b02662c3215ecbe5174604cc14d8b08854f035c3868575003218143568be48347068c60d4271974a2fa414d81331615096e1d08a890033327400c4255847e095403b8a5717862f2409c8ab31b662f1c2f38383178909561c5838700ee36cc03f807d178e295c5e18ab3015e006c1d0812b12722be42b881251b8617bc20485c31789068e14d8a448097032c02582b4819701dc0d58a630196068c1c38bd517a20e8461b8645156a24e42ba860504aa01fc03e8211015e006c754827084ab0e0400c8bd2834701dc12a404b80ee068c025825597ae04e455a82551b65012e61b81a3070e2f440258bd500ee096c75481ab015e298c32282710036135403e4271824a370c204893717a5012e0d18c2500962ad409c8dcb17ad096e10881a300ee323412ac383047e2f5c5318bd517a2179c5e9423d961204ac55c41eb80122acc0208aa6837f2ea409c8aaa808306fc02081fd03d5068e29e81a284572aac0958aec83470acc0d1421996fa2dec51f8b790bce2dfa0f4cb7f02722a9a0e9caa702562b820d1c4d5034506be26a8db2834701fc03e8db3015e006c091819d833a04ac0998abe833b2a0409c8b0e82fb109c093416185ae3862097c09f0a560416086852f096e3a32046c08d057902ee1ad84c50cc610ac1a9405392a2014c02b8d31043102d60be89508147143470640678a16187c2dc863f1b320e94115402783460eb41cc865880330d941e44015849a1bc2002c2b509a20ad429e8005002a2ffc13a8d8f003201f4015833b03d2074a00ac005056a006403e8d7d015602d40dd8027024e0064088853d00cd00160028275002a39a469a40158146001400a827502a61baa051c2b50a7a001415a833504de0844278800504ea084417689af033a04a40974015856a14f400282751a7e001413782b5002a) (q (ReplayFast.packedGroup 6 0x3bc6698059081210a4213841f19e230ac5cb83f7028a378c5cc40358002003c5ca8c1f133204b455483fd070a0cd2012c001001e2e5460f8999000e2d14012838506f62e7428a813b15523ae41ee8cd2804b00040078b95183e26640038b45006a009428a40358002003c5ca8c1f1332001c5a283b9155204b45758025833206ea007c001001e0d8c1b9807f1331003e5218b89006a17a40078b89148600d40218025011e02445c38b99043a033a01ac3a10c06175c5d040259712266402f83a10086020c0038b450bde159c064898d040600d4554805700d200945cb803b19a63ae42968055085e109c615866f01e900ee02f8aeb0a2a0dfc01d819302362e7c210804a804b2aa40038b4506060ebc1a580250b860cbc28f83e7081212640888eb9090e05c4575862b1652062c35c830a80d32aa402f80ef01e22bac594818b00771ae45d04035800e2d14080813b025a2e745758035172e0dfc0278427177a00bc07d8c3306b900d60cc85c308123184094400f9486000403f838b07062e742f38b96800f00040038999001e2bac095866b1551003e00389990002003c5cd80350002307c5ca8eab08122eec1c58c8d172e01245b08b891486088449b4035973a04e43218aa8801f001c4cc8001001e2aa409c8b9d19ce0e1c5ca8b291552056c655803506c60e045cd854d01b200ec03b8a42806b000403f400f800e26640008642800f01bc0d58f17000e06940078b92800f01a403781ab027a2e7401a8007026e2aa478b80ef03a60494296841f00d6290c0288cc304ed01ae0d5806b012605ea035c94b05bd01a603781ab027a2e74003813715523c5c755841f16ca14b413b80571985001e12e8007148613fc03781ab027a2e7401a813715523c5c0778b651dae05f459484090a9a05740a78b9700de09cc5b08011172a368418183490bda15bc6668b888023140c27f83fd09e5001e03781ab027a2e7401a8b9f031204dc5548f1701de034402f800100a2001c0d2819f1652097476b817d013a15345cb8409010a2e4c028808b02b200440ea803306020fdc1a485ef191608cc5c44011972e2e1c0a48f41002217bc1fb8348800f09740e94001800e0002027c0f9084e2ef201dc3a11cb22a22007c2f71711001e003804f17122d1417b8b92800f003c003850309fe02bc070899900d2122c28a400f807603845a2800f172e108421882551739003e0078b9501ba290c0218b9b074210242e185ed0bea15bc03c403b801e2e545cd899900aa2e5c0358423173a179c01d8a4280d7266402a800709fe141421e848b1e2d015621084310a29003e5cd800f07662e82007c00f009f001c05780b104be0974175400f800e2e4c01d8a43001e2d140708999171208cc0278b9d00aa06340c88b2915d604ec5b28aa904ca340202ac999006e020c0038055018e15ec4c6813b04e62aa2027cb93001e2d145c482330076290c0708999006e017c0418409000e0154063842108462e5c57581910b0215ec09685f3131a2aa476281cb01e6060c5cc400f9726003c4cc804f00d60e1c5ce406b971208cc01d8a43010610240038055173602bc055813902662aa457584310b4a2e5c09f80650602061a01dc0dd01be26645a2800f807607a2003c075173a001c4cc800f1486037c105400f800e266403a8b9d00022e6c057800f172a145409d85e715522e5c218806a801f026c0558001000e266403a8b9d173602bc28a813b155201ac0778433086210b41888003001e2e5a04dc0f70001001e00080551736031c06e80e114862d140038b950742026c11e8b99075a0e4204dc0dd14862e6c0038b95074201540638a890aea18141e74007800e2e5c00080b3061a0df405d400781ba290c03a8b9d00022e6c04d8b95000e0e6c3678b98800f2e6c1d780e1168a03745218075173a000402a80af0d5a180c30085ef0bea15bc49c8aa900f2001c1a48409081e08aa03cc0dd1486038403c8b44813703845a280dd148601545cd80c70742010c35686030c0217bc2f4856f1d8e00941f6809915d60f9c554815912e501d603a8a430136047c5ca8b9b07422e2402a8ba10bae18042b7823e823f0e1c04dc0010136122c5a2400f97122d840078ca70e1903de5cd839b17320e843678b94813706ac01a4079818e02641da811e80eb000406e80df006900ee211813115d500d65a28219133100361bf8425083a0bba000cb9f00022e5c0068a4317422e24041806517360ec402a80c7015e08d436286810c0618042ff8b450ace15bc30d80350cda0384007819317262ca44cc807915d600dc5cc80f701360e840918eab172a0a8c1ef8c2b030500360008b97001a2e7a007c999131a00ec5b0400d97360ec402a80c7079a037c5a280dd00ca2e6c1d88055018e180c2ff85ef00ea003c336800d1e2e2ca41a484091d5500060008075971208d45d0400197362e7c1d880011486037406f80751332017c5a28b9b0762031c2ff866d027a3c5c5948bbb173901d602a8b9b018e0f32000cb9b173e0ec402a80c70166020c0008aeb00c2064c30d85810bfe18641e383a1172a1204204840d1a122e72000cb9b173e0ec402a80c700022d1407089991712017c01b807917320c540f5866d1652093c3998074849f2664055898d01ee2d94755852d084e10bc5ce800302762aa20f5c0551736) (ReplayFast.packedGroup 6 0x15c230845d06c203e4026827f04f214141308cff18a6144c245846f18522d6c020405780aa0214043829101f20cd402f807701f6015c59b8b3316620dd44b740fb82e6125202fc055052203e419a808702fe2fec07d84d1029603f40b6834100be1aba02bc08501122cec4ba813b1521015602a8537021a040402a836100ae05d407c811101fa03ea088c6970d421a9416b8479089e0e5207ec0fd00e6020c1fa40fd8112020c0438ded14a224c448b8201149103ee044808314b2297449583691bda296a07cc083010e1aec00b86f50dde0b5c1268f0b0145015e02a8361010a020c043805714461b045148923122e37b45108a2b144a0da4100801680af0154045845d009a02140438057166e2cba02bc08501122cd202ac46518be1334045805702e2123c235805481170a3c24a4057810a020c0bd8a311246334c09a8a0a80ab02240418a75147204f4498403f9a2218f42df86b50106021c16d81da806b097402a81a3056610fc717852700ae00fc01a8c5f18da022a02ac5d90cbe178c32b865501f60f540a9805505ba03b423f863b01f103ee0a085d901f6195430f81d901fa21346c2885281fb176432f85e301fa200c2fe87a481fb176432f85e30caa144412e8c17092e36d43ff80db0f3d03ee20485d90cbe178c32b865500aa03e600180f880ab1424401884d11d238a402a82dd0b061e9207cc61f0bf60d540a084f903b2161c6c2885301b61eaa07bc25f034101ae086806b1a7d036e06d8ca4800f340c2418ded000d03d61d5840306e6181a079c2b31d19000e001852f01e60e2422185d90ca63034246847f0a8e134c3594003800603d407e81c881eb110c6a3831f1cf203ce2218b1501e6113448340f38bb203a632a861f1622351c18f80e88007000c22884a50bb2195431a85110a5e0e2458a8d61073a381426984a08007110c588800281e3351c18f85d90caa187c074c4ad03b20502001c00308a611f41354003889a110c001864103fd000e6be8d3f07b2351c1878059063e0cc40a085cf0066000c0e6850f0cc2027c6b0814d0966242a007c0f11a0205c400740db85ae16e40b28eb4819b297c06d80cd1265038630f8479065206e422c40cf82a6033a06fc19b069a0bca06ec4610a7e03660d3804c81ab13f41eb804d0a7d033e0f98d46807f0acc05f4039807200fa064c3e10d91031e16c81688157016c23a407585b2045201ac25d05520aac0e380750599005e3f38017006a031c07387df0fba02ac0ec808f0d520b5c3da40c7806a005c3e780c71c9202ea063c2d1011e1f7405581d90fbe1aa43f340bb989a00140af40ab802e10fc0b180bb0fba031c3f387b505ae35d405540c7806a005c23c87df08c2008205dc50b011d00d601a87df002e11843a081b105b2123423f869318be1f0201ac017006a189402540358e82040c23d81b105b2366c30785e30b323a846fc82fb02d21f3c01a87c0815713443f240178fd21f7405580170e8102ae3f387e9015607642ec86550c3e361404740ab8fce1fa404785111ac20c7c011829c812318e4718408f815621b405d8091082620bc16b863f0caa176404740ab815602ee04888c508f222ea055c2e3105e024420981610fc50246055886d05c6147441782d7117602443bf8889012a02ec46b8461045e069c37d8005123902ee0488889042e20ba048c0ab0122027c46b40918122039c44d40ab905e02ac047c8d70fc622ec05d808f0efd02ee12682d708fa02540d880e30bb6164c622816e8157024444d82650bb2195c284882f0122226c45d80551cc61dfa048c7e305c2024446b85110a66197c2f18e29105d02463f1882f0726176c2e9809110da0276159809b89a2350c05f40918c222352047c52704ba0acc62f8e2f087e0d1c0858ccb01171a7c661407994e618a4056407584be0b2415082a51cb6035202ac2db00a901be159852704ba0e3c66d40458ae61e8a01fc03f008a24b2035c4630b39017e28c84e300bd01a6106819c80bf127c07484b880ab11f42e2404f878626ea021c2e1104d00ee1098e20805b00b413640378a52149426b4035828e0b746e340278f460d0c3c2402589321b32008cb651dbe38dc238400f8222015c61840079532124a000cb9b0022001c5a280010376003c03b8007168a0664575800f133204b40124011801e001c5a281771552009c4cc803900220fdc5cb8683000e2d14007802702ee05cc375898c804f01dc0074011801e01dc0078007168a0044012c28f155100464cc812d15d604ec5ce842700222e541bf8c29004e2e62008c00f000e2d140008011155204b409d8aeb173a0664213804f06f204a41a28c331ad100461868177037603040cc851506f23424008858c801f003c5ca8a43000e2d140008c1f133200dc0128159006a2e7428a837702762aa475c8cd3007610242d9830d1732378c5cb403b800e2d140128001001e2e5460f8999006a2e7409d8aa90a2a3ae4669852d08120ddc0ac8a43006e00ec1bd8b971bc62e641ef86cf086d00ee0868336806b00040078b95183e001c5a2803515d6066401d836307ee0c34027842706ba04a41a28c32807700940ac8a430002003c5ca8c1f133200dc5c4803b16c226346668ca71e7100ee01d800f13ba2e5201dc03515d600940ac8a430002003c5ca8c1f133200dc0038b451d72)))) (q (q (ReplayFast.packedGroup 6 0x9344608e570b8d00be41a8017001621cc07285db011e02a40528d5d057500ae005809e802700fc0094023807e393200fc03f04a1005601f8580801b00fc2e0400b805e0acc26b800b011e008c11d80390096003429a86550c3e000c00b8015025e007c691802b1b310056006802f05660052011c039001a000c01782b30016023c2fd801580460502006c02f0566002c00b8015001a023a00ac02f0566002c46c8835002e093400a878501c6176c30f8ef1011d005601782b3001620d400b808f03ba005201cc00b005e0acc00b8047011e014c01c8835049a0b5c77881dd0c4e178c2d780e305fe08243c2813d0bf500e60058039008e023c029849b002e016464d81dd105639dc2fd80750ea501664d3852d04ba0ae425b827c80a7002c01c802f0566011c04789a704ba236402981c51191011e005802f0566023c023827500b623646c6805880b7011c0ec800b011e126c01782b3002e326c00640599192014e04b88be808f002c00b8053049a206c01782b30016023c00b800d008e3a840d582e1127e03b2029c0390016097402380e319461b8c3b7827d038636d2023c02f0566002c04780170bba195c2ec800c807301ec017cc6107e6097413c803904ba00bc29682a905e209a404d86bf0572135a01cc25d005e14b415482f1055a026c13b8c610216135c66181c3085e3782017cc610136097419084d68057385c46440238016023c2858f0f03b2005c011841708b5008e00580b9005612da00fc829065a20aa006c5c911b220d4034889e801700bc159801f007209d426b805904ba002c0a0802303a2041c33f84668017007c006805b005e0acc01c827507d2135c29580f502020164221825d0016011c02984cf00ba125c0fe88070ffa07b43f94053852a38b428b80431a5a077400c40478a5609741fc80eb1d76043c084810d1d72130c046834d1d023bda005c01f001a016c01782b3007209d41f484d70a5603d402c825d0922002c02383f901d63aec08781090ab6130c04681b71dee02dc0d44047807e12bc23386d50836108c28383bd098604c40c2805d139a155c4e84039810a00bc037805b00b2007c00681f109620fa462980cd00a60a6c63f89171dd60ef428b80390916153a01cc233032200e41078545025a011a029c03f00de003400f805b010a00bc15981f118a60fa406684b1007208b4257805900e2110c14084cf00ba14040318231080a119c043820f0882014c08982971a26145c2a28195008e080403b859e808f0fd42a989d713d226b41d08046810f122c655854e80a71244220834d052e014c123408580f600ba038c4fd0a5a1014233406f81e600ba02dc02f056611b202cc02f056611b400f800d029500be00f800d05d20844678401f805e14ac00f800d04ba016c0378d2900b203bc15783fb0a0e01c40e0406f801a00bc02d82b304ba14ac1888d211d19016e02d852b04ba0c4411681f10ec600ca017c4d7056601bc63480be803f007c15984d7005e39a4042825d1a2e14ac157408586de0164295825d02120fec04282b105e20702042c52b04ba3b8a017ce69050d00ae29584d6803f097400f852b1c120aac17882770a56097411680d2803f097400f80850555007e26b825d0a4e0ab4636843e801b0034017801f04ba00ac18b81c119ea021629384d6801b02b412e808501660032042c0ad010a021c17882b3019e03141e083c50112346c23340d59212212416b8dbe819f02b4043856d04ba00360068358815b021404382971352097405680cf1aee10ea067c3df015b335c246408793520974043835906ba030426484c1043d021e04282b3010e02261ab84d6810f0d6c12e8c33085e132477b40859352097404284d7135209742688c5f06ba109c20e8196810b30cc26084c90b223a2c70481a5085e0492041c46101aa0ffa03bc3bb07620efc58f8c05076e30041bf84271851017e22180ce80af143466c402585ae009202ac0ad0c5618bc31a867b0e6901063118f00807f017c020871500ae19542fc803f00aa1c8201fc05f00821c5401f809f010a022404180870c3e174c2fc8077063e12cc25383a702da125c27a85410a560b0c38386e880ef0f642fc861f00be010438a803f013e02240418d910e0623ec192816d0e0214ac08286908083017c020803e80bf1cac01f8637007e027c02f816d0a5614240428089010e1c442ec865509be174c24b82c10dce0994203871d08f218fc16b86ca80bf022404384e080af176401f40558112020c69b40418bb2343c688403f80aa010416c803f010a020c0d880570d6e37e42ed859302d6059c23d81011a321b0a02bc04100aa06c416c803f010a020c15984dd0aba350c36184430d8e11ec08183d307e216540b54055808206c402b804105b200fc042808300aa05ac0b3847b0202346435240558b2e178402b80550d3237e4020405780820b640418087049a017c02b822680bf06c402040578b7a177c652405580aa076421f803e80ab00fc293804105b2020c04382b304ba13440b680550932390c25440558106021c355824d044616ec2de85ab0bbe081476782f8808301043428687007e020c268868d02da12640fd404d8a16150a01fc0410d2a1cbc39c803f0da50106020804d0b6e18cc3978d110e71013602086d301061cbc6d386b48083135402a8083010e) (q (ReplayFast.packedGroup 6 0x9e00b80e90a3211f447d8027098d028e050847d010d01a6286888b109a23a416b82e314a9017e1928016809b063c02a403180be02e405280c508fa0b5c001804d0b7e1c4c018405f80d2000c05280b30146017c2fd40b380d20b5c15b862d01660afc05a8097001501a605280b700d202e417285db0bfa00c2034c0b700d203ac05a82e3014a02dc28680ee81d7029405b850d01d603b405183d505ba03be0b0803081db0b5c31f85db072600c2075c0b700d311e40624003800601a2022c0030089010e0018042804f000c01340e98006068a00cc0030031039e00186f881c7000c18c40e180061b5a06dc0030ca10366001888481af000c74340d5800622b2069c00311c50346001887a819f000c41f40cd8006239a062c00311e50306001874c817f000c3c840bb80061d8205cc0030f5d02de0018904816b000c44a40b38006243a056c0030d6102a60018846814b000c42b40a3800622d2050c0031149027e00188268137000c4324099800622aa049c0031031021e0018776810b000c3ed406780061fca02dc0031095015600188008097000c3de403d80061f3201dc0030f4500e6001876c806b000c3fe403380061e6a018c003101500ae22f83a2800700c41148002800f11540034003805600c401a8141088e05440018031006a0504116803308fe3b8425b8e1d0a1e25442988d150ca60b742b04033806a00c40a08447045a000c019809f096e387468d895119960e5c05980c1184a055c68a829908be2f02018c0311dfe00aa018c0350062128c0018e230062106201ac03b0bb2195401a80310a12159431f80310072132a01ac5d90ca6303401980310a5e25fc0a98003013e269c13283d503f230ec16782dd05ce00740e78c63086a11fc080849103be2ce40d58c9f0782035419f8415037900ce018851100661d1c01c87d50fda1eec16b803503e900e61688038806b11e46ae87f680670b642ec86550062142478287ec806300d404f825d007a00ec0198d3d006200e440e80e1103d00f601d8033013e176432f85e30cb616b469e85b90c3e00c4015825d014a00f477881dd1c5229cc652824d1b4e081416e81ab00ce024c0f1849116ba23bc0bf855b1ded00f601c8e7c8077025c0154035805600d422f80f0806b00d404f825d0bb219540258033006200ec3ab80e10ea900ee2ec865f0bc6196c2d686550b72187c01d81dd1b3238a45398ca5049a016c6d384a900ce0894102803d01a2026424e82390b4e07ba01dc0390e7d00d62ec865f0bc6195401a80db096a029201ac257006900e6170809a806b176432a80310a1218fa019c03312fe00e4019c033013e09946da84970bb2195430f814103b212a2019c03307b2027c0a081d9091214ac2ec86550c3e00ac01a821b1b2100ce2ec86550c3e05040ec80330d1e029423984d3005500ce0188e6504ae388a018c09f0bb2195412e80a100621a9c07084d8806300c404f85d90caa0284368825d01c21a6a018c52f00623a3404f81d90056382c02a4031934e027c12e80a10216041c05180310066021463d829900760c1c064403b814214bc01d85fa810b0f5404f403b85ae184a018c03b0062269c12e802b0bf602142218003067a021c1a883ea8147042c04f825d19e207640f081cd038e382c01a852b04ce0c84704842f099d0286288802b08be03a4299409b8d7a2464076409788be2c42047c323002d0236222801680d301a43d481b1011a01a43d482d9100e023c2ed859305ca24041ec808110a2093404b800b09b633840808e1111d9025e72882b512a205541a68b4c811f201c6528850811b22c4047890900d21ea4046880710a2176c126851b08fe025c1ec82e51201025e04685db0ba62144238814716da244a047c8b110a22a5c0a3808d0bb6174c77f8bcd011d01a6476880710a201a416b824d1162054c69d858304be02d416e8d1705f224042f18056811f002c4474069856e34b4034408d900e0e4c4284069900e0b44489885111da093471480690496178c0ec888f00ae097468b89008113002c15a400f84be26140078bb8810f052c1c68016810b110c050852f0cd6321c746400d81ae003203dc00916a101e63df847680ef0ba400b40758a1619c2038c065097901be18f8325150e005a002c00b00090176193801680b707745ed40598a16013460e82fd185e157c27a86e480ab134c01a4053897e12f42a2855480970a0404f404181ae0624006403f85a232c2017c1dd030100960d88d9b1b7a37e200bc02f011e010404e8017007e00940258867117e01e445e4025802e00bc04e8041011e142c01f80251c3621ba012c03f002e0094047403f802e00fc12f802f013a0104407883100aa20ca025c017009600bc23c847d00a601640f2805b00020364415405b802e079c0474059808200fc01788c701ce1e02029c02f013a00fc43480e70ec9012e017803f013a03da020c4d1005d00fe047850b047600fc414883310360b84025882b0082028a025c02f013a203c28e80bb08c20b54117403f805e005c047850b03ba0934025889d117e060404e82e1007e1e0c23c80bb1191012e00b808f03ba00bc285823b013a011c44b81810d521dbc05d8898808f0774034403f811e142c11d8c1c8073000c2fd402f8016027c00580a9005e1e1441a8017001621cc07285db0b72) (ReplayFast.packedGroup 6 0x18bc0318070806b001c1e8802f005a0184089803108fe10ec012400d85f6003417c40318d263744006c185001900162af85cb0cfa17742a582fb00820be2000c005000100be01880008057005400c40278076009a00bc02b002e01cc4e84005805e001200bc015001e0bb400d8beb002e272200dc01b0db1000e06e80028067117400140318a76000a017c525000500b6001853d0001009e0038003004a002400a8019001e11740158073004e272404086d88057002400a8019001e1efc4e48beb026a04f409d8b0d16ae334c55e40278006000429e89e4804b00140004021801e006404083350f7e2f9200fc0811395007600080070009006600782ec801700640014001800613540018001002a002c6a1800f001232bc3df802d00e6270c23086d910be017405589bc8003000c00a800105da006626a800e8003000400ac09d00050006001800b1a8608b409380010d12309c32240018006002c62181c7002a00040d7804e802b000c00584471a8608b4093801908c2119418980148033182464f807a8017000c005846507dd002e00184d10015004626880028017000c0058c3105da00246a1801908c2008400882370c12002400587bf0e0a01cc4df4019800600240058c311a86006436c87bf0e0a01cc4df8d69137a006e02e885e8033000c004800b18620bb46a18019003a3b5c00d82770a0a1b8437f807902e2122c238401d84f6098c09386888037000c004800b18620bb46a1834f081635fc76b81f70dfe01e40a18051069a0bb410a8a4d0f721cec3db80250f6100661f7800280130c7400180490016003c176800504220d846d9807d00fe2fec0148525003602c4057815704fa14140eb8019144e29343ab8009010214f45ac40198db219d475881030241005614e8bd0801f000c26880150006003c12f853d04ee261429c8019088e01dc6a1835c801f097c00586dd0006097c00780050a76032426883df1d45003e12f82771cd2005408c80030016020c007401987fa1c3a00acdb3042234ca008ced71c6e1002003c4d5000700540018097000d000e0088015000600a4005802705da00640028bd31852346a00cc0150022002c176802f0052009c001801907b6335c0028bd28033002c00a802900da001476f8a6315fe00640224011802a00a4005825f1ca239a4223839f1a6a030c6d9827506b201da001c003000e00540148011003e057a008c0e9002a001c00880150052016a001c007003a000c00a8029006203a401580d5037e0152018c015000e057c014801f803e0012017c01502be00a4002401f802a01ac295801e805700540038011812e00aa003c02f05ba038400380030a160054008804301760b8c2a180930b32002c2f5814707b2031c0808ce0802300bc07080070006142c018854305c6178c0688011002a06ac783800a8063000c00a806f01c2001c00188c3006100be01780070006142c0b080c1000e000c0d88074805f000c28580cf017a02ea00fc015048a0ccc13786fc8033047401c40158bee000c00c80e1000e005431f85db003e02ec0ee83931c6a021a00fc01901c2001c2fb86490c46199c306863f0bb60054001801f005e033c1948df701d200cc02d80a709a60232019c0370a46027a017c5430b7e18fc2ed81dd0726369c71a80a4803f034c054802f0065006600e80150006007c2fb8003003a006414080d70a3a036c00a80350c7e176c71480cf0652016200cc5f7003a036c00a8003003e00d400c401f8152007c04c4035802a11e400e80cf0142000c00fc0470061006600a863f0cce176c306801d0032028404f809b194a002c0d58b5d000615e405380d48033199c306863f0bb600640678093001600fc0d58b5d000615e4053805a80330e4c00ac0350096019c28682d700ae11e42ea86670c1a005400e8085007e06ac00c803d00162d740018579014e015200cc6110061005601a850d00960b5c03384790c7e19dc05680e7018201340428019007e3bcc0d981ad0492000c19483a901fe0eb400f80150c2a18142be800b01c600f420484810bc90136060803500960b5c0268037803a022c618808909a600da045c0310006038400381d91bcd00de070825f005203a401880070bee1924048864e805300a404583d7006e1222014c095011600a42738e5101ae0bb415a831d137600ec22a8bd6812b00a427380b28073025401c40b39ca20ad417680d717a9022e269802908ae313c070802908ae313c003800301d2126417e845707ae0c7c1ff402989aa069a00ec0030bf6110c12f815300520b2c1678e27048600740bc808b02f6045c242848c812b024c04a80d0814b027c04a80a081470d8c1a4401786ea005a039c073002d0206227801680770ddc00b402d8896005a015c343002d009e00580d6802332940334007804e00b423e80cd01b2001c01580d10022047415a81b105c62bfc06f8ad480570f640058267005500b606080a301b202ec013803b07b235f4003825f010200b40e082b5024e00e4126811d15ed028e06c80bb000602fc00385410146134c00b8e6f0c3a09040058038804f001c06c84550369001e06c83d9004e001c6c64027804e036478381ab014a11f4067800301d215a403340a5800603a405d85690181009e0748003004e138c0184027802e03a428c8027019e03342c281dd00cd))) (q (ReplayFast.packedGroup 4 0x7941718d6b0aee19e427a83e2800300140088001100601a4001c00b11f900060088005000e0004012800f003200240018335006621841958be5004e2712005c0290039001600384e3000a005400580730f95002e00a802d000a001c0058009004a003c00c87bf0052272c04087c48017001c0048007002a00b400284e3004a003c00c802910c6220c170800c800b001c271800500160b5c009802500521fec25587f08027138c0028805001703940f2824d0bba16ac103800700e50016271800500161a8a006c073003d0016271884f005a0b8c27484eb0a32142c24c80130046001c0178061022600c4002800d006a11fc2ed864b0506014c21c8024805f001c24c82e30a3200bc002828d04b2003c3d9403585c618c431785e30cf60be417d804116e500be031802e80471264171851903ca008c030802f80ca3bf2011c1e505c600d4144801d0932079417184e909d61464204802f097a18c431785e30cf60be417d8b7304a60624011402f822600bc01683411bb500d60f2802f005a14642e6855f0c5e19f453b8b73068211fc00e83df086d004e24c802f005a0b8c27484eb0a320f4427b803503ca30f406583e50b9a172c23f81890c5e177453b82f9068201941848411002610dc2f780a3004900d627b82e30a3200d414685cd000a) (q (ReplayFast.packedGroup 3 0x3433b801d003e187c02f8df6800700040078009002a008c00187bf003601cc040802d13a5000e011802b0012000c00b805d138a00b45f2803b0015005e00680230056002400a887900e6023c4e24003802a009c01680208003003c00a8861000600643e487d70fde1434000851d05a211e43394003802a003c430802b0012005c0398003004600bc4e24017802a003c430802b0012008c00b80731389005e04780288017002c00b401b8016006a018c00b0fed00860058020805f002c19540298016237a013c00b0539009600586d88047002c19a401f801621d200ec00b10fd006600587f88027002c3e2400d800a) (ReplayFast.packedGroup 1 0x38011001e00540008003001200c400980270932148400284a7190215aa004c00f002a009428c80050a92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21509 : (runProg 6 (evenMask 217) (s21509,get4 s21509 0) p21509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h63 h64 h76 h84 h90 h94 h96 h109 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u110 := (R u126 (R u112 (R u109 Z2377 109) 112) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u54 := (R u118 Z2772 118)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u119 := (R u120 (R u118 (R u116 Z2905 116) 118) 120)
  have u104 := (R u120 (R u118 (R u116 Z2916 116) 118) 120)
  have u88 := (R u120 (R u118 (R u116 Z2917 116) 118) 120)
  have good : Claims4 f s21509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5163 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z976,Z6895,Z976,Z976⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7826 u104 104) u119 119),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3690⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z5468,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1341,Z7044,Z1341,Z1341⟩,(R (R Z2423 u45 45) u48 48),Z3939⟩,⟨⟨Z440,(R Z5777 u114 114),Z440,Z440⟩,⟨Z1659,(R Z7249 u28 28),Z1659,Z1659⟩,(R u121 Z2961 121),Z4494⟩,⟨⟨Z705,Z6786,Z705,Z705⟩,⟨Z1853,Z7539,Z1853,Z1853⟩,Z3390,Z4997⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5226 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z6919,Z1088,Z1088⟩,Z2220,Z3778⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5536 u102 102) u114 114),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1384,Z7078,Z1384,Z1384⟩,(R u57 Z2521 57),(R (R Z4147 u84 84) u102 102)⟩,⟨⟨Z535,Z6714,Z535,Z535⟩,⟨Z1718,Z7298,Z1718,Z1718⟩,(R u57 Z3033 57),(R Z4575 u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z6813 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1937,(R (R Z7596 u28 28) u119 119),Z1937,Z1937⟩,Z3500,(R Z5025 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5268 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),Z6955,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2241,Z3823⟩,⟨⟨(R u71 Z331 71),(R Z5661 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1471 u61 61),Z7145,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u116 Z2642 116),(R Z4214 u86 86)⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z6737 u88 88),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1765,Z7407,Z1765,Z1765⟩,(R u62 Z3193 62),(R Z4909 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z6843 u28 28) u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2016 71),(R (R Z7693 u28 28) u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3545,(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5426,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6988 u88 88),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u112 Z2280 112),Z3866⟩,⟨⟨(R u71 Z365 71),(R (R Z5713 u102 102) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7206,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R Z2745 u61 61),Z4374⟩,⟨⟨Z657,Z6756,Z657,Z657⟩,⟨Z1817,(R Z7491 u28 28),Z1817,Z1817⟩,Z3341,(R Z4935 u86 86)⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z6868 u119 119),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R u121 Z2123 121),Z7769,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3618,(R Z5129 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5185 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z6900 u119 119),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2189,Z3710⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5479,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1362 u28 28),Z7049,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u109 Z2440 109),Z4074⟩,⟨⟨(R u90 Z476 90),(R Z5805 u114 114),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1674 1),Z7257,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 (R u57 Z2966 57) 62),Z4507⟩,⟨⟨(R u7 Z714 7),Z6794,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 Z1860 116),(R (R Z7578 u28 28) u88 88),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3437,(R Z5003 u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5247 u86 86) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1101 u54 54),Z6924,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2225,Z3784⟩,⟨⟨(R u7 Z317 7),(R Z5547 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1389,(R Z7097 u28 28),Z1389,Z1389⟩,(R (R Z2582 u52 52) u54 54),(R (R Z4166 u84 84) u114 114)⟩,⟨⟨(R Z544 u76 76),Z6719,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1729,(R Z7322 u28 28),Z1729,Z1729⟩,(R u121 Z3058 121),(R Z4675 u114 114)⟩,⟨⟨(R u71 Z751 71),Z6821,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1950 u54 54),Z7601,(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3506,(R Z5045 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5279 u86 86) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1184 32),Z6965,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u12 Z2246 12),Z3833⟩,⟨⟨(R u7 Z335 7),(R Z5668 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7154,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u116 Z2649 116),(R (R Z4230 u86 86) u114 114)⟩,⟨⟨Z620,Z6741,Z620,Z620⟩,⟨Z1787,Z7416,Z1787,Z1787⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4916 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z6851 u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2053 u56 56),(R Z7701 u88 88),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3574,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5444,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1277 121),(R Z7004 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u109 Z2332 109),Z3875⟩,⟨⟨(R u1 Z398 1),(R (R Z5738 u102 102) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1591,(R Z7216 u88 88),Z1591,Z1591⟩,(R u63 Z2842 63),(R Z4407 u117 117)⟩,⟨⟨Z675,(R Z6763 u119 119),Z675,Z675⟩,⟨Z1822,Z7497,Z1822,Z1822⟩,Z3357,(R Z4960 u114 114)⟩,⟨⟨Z938,(R (R Z6877 u104 104) u119 119),Z938,Z938⟩,⟨Z2141,Z7778,Z2141,Z2141⟩,Z3635,(R Z5136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5211 u86 86) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R Z6906 u88 88),Z1049,Z1049⟩,Z2200,Z3716⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5499 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1369,Z7062,Z1369,Z1369⟩,(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R Z4107 u117 117)⟩,⟨⟨(R Z488 u76 76),(R Z5855 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1694 65),Z7265,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4531 u102 102) u114 114)⟩,⟨⟨(R u7 Z722 7),Z6799,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1893 u45 45),(R Z7584 u88 88),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3446,(R Z5010 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5253 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z6928,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2233,Z3792⟩,⟨⟨(R u71 Z321 71),(R Z5575 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1393,(R Z7107 u88 88),Z1393,Z1393⟩,Z2626,(R Z4181 u84 84)⟩,⟨⟨(R u12 Z551 12),Z6725,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1740,Z7335,Z1740,Z1740⟩,(R (R Z3092 u52 52) u64 64),(R Z4695 u117 117)⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R Z6830 u88 88),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u7 Z1986 7),(R Z7613 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3522,(R (R Z5058 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5301 u86 86) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1196 32),Z6976,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u12 Z2258 12),Z3854⟩,⟨⟨(R u7 Z339 7),(R Z5676 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z7164 u104 104),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R u120 (R u116 Z2697 116) 120),(R Z4246 u86 86)⟩,⟨⟨(R u109 Z632 109),Z6745,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1796,(R Z7444 u28 28),Z1796,Z1796⟩,Z3320,(R Z4923 u86 86)⟩,⟨⟨(R u65 Z851 65),(R Z6858 u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2083,(R Z7733 u28 28),Z2083,Z2083⟩,Z3589,(R (R Z5104 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5450 u117 117),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u90 Z1317 90),(R Z7011 u104 104),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3879⟩,⟨⟨(R u65 Z418 65),(R Z5745 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7220,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u57 Z2941 57),Z4473⟩,⟨⟨Z679,(R Z6768 u88 88),Z679,Z679⟩,⟨Z1829,(R Z7513 u88 88),Z1829,Z1829⟩,Z3375,(R Z4968 u102 102)⟩,⟨⟨Z958,Z6887,Z958,Z958⟩,⟨Z2159,Z7799,Z2159,Z2159⟩,Z3649,(R (R (R Z5144 u84 84) u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5220 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1074 u86 86) u117 117),Z6910,(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,Z2210,Z3757⟩,⟨⟨Z269,Z5522,Z269,Z269⟩,⟨Z1374,Z7073,Z1374,Z1374⟩,(R u57 Z2509 57),(R Z4131 u84 84)⟩,⟨⟨(R u12 Z499 12),Z6001,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1701 65),(R Z7273 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u63 (R u57 Z3029 57) 63),Z4554⟩,⟨⟨(R u71 Z736 71),(R Z6808 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1925,(R Z7591 u28 28),Z1925,Z1925⟩,Z3458,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5262 u86 86) u102 102) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),Z6940,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2237,Z3806⟩,⟨⟨(R u71 Z327 71),(R Z5654 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1458,Z7137,Z1458,Z1458⟩,(R Z2634 u52 52),(R Z4206 u86 86)⟩,⟨⟨(R u12 Z559 12),Z6732,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z7372 u104 104),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R u116 Z3105 116),(R Z4715 u117 117)⟩,⟨⟨(R u112 Z799 112),(R Z6835 u88 88),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u7 Z1993 7),(R Z7639 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3528,(R (R Z5064 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5419,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R Z6984 u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2271,Z3861⟩,⟨⟨(R u7 Z343 7),(R Z5703 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z7198,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,Z2735,(R Z4326 u102 102)⟩,⟨⟨Z652,Z6751,Z652,Z652⟩,⟨Z1813,Z7457,Z1813,Z1813⟩,Z3328,(R Z4928 u86 86)⟩,⟨⟨Z864,Z6863,Z864,Z864⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7741 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3614,(R (R Z5111 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5458 u102 102) u114 114),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z7039,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u62 Z2365 62),Z3883⟩,⟨⟨(R u65 Z427 65),(R Z5757 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z7239 u88 88),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,(R (R u57 Z2948 57) u61 61),Z4478⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6780,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1846,Z7531,Z1846,Z1846⟩,Z3384,(R Z4991 u102 102)⟩,⟨⟨(R Z968 u84 84),(R Z6891 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2166,(R Z7809 u104 104),Z2166,Z2166⟩,Z3672,(R Z5152 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5178 u84 84) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R Z6896 u104 104),Z982,Z982⟩,⟨(R Z2186 u122 122),(R (R Z7836 u104 104) u119 119),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3691⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5469 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1355,Z7045,Z1355,Z1355⟩,(R u112 (R u109 Z2428 109) 112),(R Z4050 u84 84)⟩,⟨⟨(R u12 Z453 12),Z5781,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u1 Z1663 1),(R Z7250 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2962 121),(R Z4499 u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z6788 u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 Z1854 116),(R Z7541 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3425,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5229 u86 86) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1097,Z6920,Z1097,Z1097⟩,Z2222,Z3780⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5538 u102 102) u117 117),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1386,Z7083,Z1386,Z1386⟩,(R u121 Z2547 121),(R Z4150 u84 84)⟩,⟨⟨(R Z540 u76 76),Z6715,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1723,Z7299,Z1723,Z1723⟩,(R u57 Z3034 57),Z4582⟩,⟨⟨(R u71 Z746 71),Z6814,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1939,Z7597,Z1939,Z1939⟩,Z3501,Z5027⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5271 u86 86) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),(R Z6961 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2242,Z3824⟩,⟨⟨(R u71 Z332 71),Z5663,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1472 u61 61),Z7146,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u116 Z2643 116),(R Z4215 u86 86)⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z6738 u28 28),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1773,(R Z7412 u88 88),Z1773,Z1773⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R Z4910 u84 84) u102 102)⟩,⟨⟨(R u1 Z825 1),(R Z6844 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2018 71),(R Z7697 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3550,(R (R Z5091 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5427 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6992 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2282,Z3868⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R Z5715 u102 102),(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7208,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R u63 Z2836 63),Z4376⟩,⟨⟨Z663,Z6757,Z663,Z663⟩,⟨Z1818,Z7493,Z1818,Z1818⟩,Z3351,Z4952⟩,⟨⟨Z917,(R Z6869 u104 104),Z917,Z917⟩,⟨(R u121 Z2125 121),(R Z7771 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3619,(R (R Z5132 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5188 u84 84) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z6901,Z1023,Z1023⟩,Z2194,Z3712⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5494 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),Z7059,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u112 Z2487 112),Z4075⟩,⟨⟨(R u90 Z483 90),(R Z5807 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1675 1),Z7258,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4514 u102 102)⟩,⟨⟨(R u7 Z716 7),(R Z6795 u88 88),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1864 116),(R Z7579 u88 88),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3441,(R (R Z5006 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5248 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1102 u54 54),Z6925,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2226,Z3786⟩,⟨⟨(R u71 Z318 71),Z5549,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1390,Z7098,Z1390,Z1390⟩,(R Z2585 u54 54),(R (R Z4167 u84 84) u114 114)⟩,⟨⟨(R u12 Z547 12),(R Z6720 u88 88),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1731,Z7325,Z1731,Z1731⟩,(R u121 Z3059 121),(R (R Z4679 u114 114) u117 117)⟩,⟨⟨Z758,Z6822,Z758,Z758⟩,⟨Z1977,Z7605,Z1977,Z1977⟩,Z3510,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5283 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1187 32),Z6968,(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u12 Z2251 12),Z3835⟩,⟨⟨(R u7 Z336 7),Z5670,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7155,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2655,(R (R Z4231 u86 86) u114 114)⟩,⟨⟨(R Z621 u45 45),Z6742,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1788,(R Z7418 u104 104),Z1788,Z1788⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R u65 Z845 65),Z6852,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z7705 u88 88),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3575,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5445,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1279 121),Z7005,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u109 Z2336 109),Z3876⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5739 u102 102) u114 114) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1600 u96 96),(R Z7217 u28 28),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u63 Z2843 63),Z4414⟩,⟨⟨Z676,Z6765,Z676,Z676⟩,⟨Z1823,Z7503,Z1823,Z1823⟩,Z3359,(R Z4962 u117 117)⟩,⟨⟨Z940,Z6884,Z940,Z940⟩,⟨Z2147,(R Z7787 u104 104),Z2147,Z2147⟩,Z3642,(R (R Z5138 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5212 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1060,(R Z6907 u28 28),Z1060,Z1060⟩,Z2204,Z3752⟩,⟨⟨Z247,Z5501,Z247,Z247⟩,⟨Z1370,(R Z7063 u104 104),Z1370,Z1370⟩,(R (R u112 (R Z2505 u104 104) 112) u128 128),Z4114⟩,⟨⟨Z493,(R (R Z5858 u114 114) u117 117),Z493,Z493⟩,⟨(R u65 Z1695 65),Z7266,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3020 57),(R Z4535 u102 102)⟩,⟨⟨(R u7 Z723 7),(R Z6801 u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1894,(R Z7588 u28 28),Z1894,Z1894⟩,Z3452,Z5012⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5254 u86 86) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),Z6937,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2234,Z3801⟩,⟨⟨(R u71 Z322 71),Z5579,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1424 90),(R Z7119 u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2629,(R Z4182 u84 84)⟩,⟨⟨(R u12 Z553 12),(R Z6726 u104 104),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1753,Z7339,Z1753,Z1753⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4702⟩,⟨⟨(R u32 Z772 32),(R Z6831 u88 88),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u7 Z1987 7),Z7615,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3524,(R (R Z5059 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5303 u86 86) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1199 32),(R Z6977 u104 104),(R u32 Z1199 32),(R u32 Z1199 32)⟩,(R u12 Z2262 12),Z3858⟩,⟨⟨(R u7 Z340 7),Z5678,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1509 62),Z7181,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u120 (R u116 Z2698 116) 120),(R Z4247 u86 86)⟩,⟨⟨(R u109 Z635 109),(R Z6747 u119 119),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1797,(R Z7445 u28 28),Z1797,Z1797⟩,Z3321,(R Z4925 u86 86)⟩,⟨⟨(R u65 Z853 65),Z6859,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2086 57),(R Z7734 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3591,(R Z5105 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5452,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u90 Z1322 90),(R Z7017 u104 104),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3880⟩,⟨⟨(R u65 Z421 65),(R (R Z5748 u102 102) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7222 u104 104),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u57 Z2945 57),Z4474⟩,⟨⟨Z680,Z6772,Z680,Z680⟩,⟨Z1831,(R Z7515 u88 88),Z1831,Z1831⟩,Z3378,(R Z4973 u114 114)⟩,⟨⟨(R Z964 u84 84),Z6888,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2160,Z7800,Z2160,Z2160⟩,Z3651,(R (R Z5146 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5223 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z6911,Z1077,Z1077⟩,Z2216,Z3763⟩,⟨⟨Z270,(R Z5526 u114 114),Z270,Z270⟩,⟨Z1375,Z7074,Z1375,Z1375⟩,(R u57 Z2512 57),(R Z4142 u84 84)⟩,⟨⟨(R u12 Z500 12),Z6005,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u65 Z1703 65),Z7275,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4566 u114 114)⟩,⟨⟨(R u71 Z739 71),Z6810,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1928,(R (R Z7592 u28 28) u104 104),Z1928,Z1928⟩,Z3489,Z5019⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5263 u86 86) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),(R Z6941 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2238,Z3808⟩,⟨⟨(R u71 Z328 71),(R (R Z5657 u102 102) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,Z7138,Z1461,Z1461⟩,(R Z2635 u52 52),(R Z4207 u86 86)⟩,⟨⟨(R u12 Z561 12),Z6733,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1762 u114 114),Z7384,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u116 Z3106 116),(R (R Z4904 u84 84) u86 86)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z6839 u28 28),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u7 Z1995 7),Z7660,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3530,(R (R (R Z5067 u84 84) u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5421,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1256 u26 26),(R Z6985 u88 88),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u112 Z2273 112),Z3862⟩,⟨⟨(R u7 Z344 7),(R Z5708 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1520 62),Z7202,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2740 u54 54) u61 61),Z4330⟩,⟨⟨Z653,(R Z6753 u88 88),Z653,Z653⟩,⟨Z1814,Z7461,Z1814,Z1814⟩,Z3333,(R (R Z4931 u86 86) u114 114)⟩,⟨⟨Z868,(R Z6864 u104 104),Z868,Z868⟩,⟨(R u121 Z2117 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3615,(R Z5113 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5462 u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u90 Z1338 90) u122 122),Z7040,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R u62 Z2367 62),Z3884⟩,⟨⟨(R u65 Z428 65),Z5759,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z7241 u88 88),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,(R u121 Z2955 121),(R Z4489 u114 114)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6782 u88 88),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u116 Z1847 116),Z7532,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3385,Z4992⟩,⟨⟨Z969,Z6892,Z969,Z969⟩,⟨Z2171,(R Z7818 u104 104),Z2171,Z2171⟩,Z3675,(R (R Z5153 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z6897,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7845 u104 104) u119 119),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3696⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5471,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,Z7046,Z1358,Z1358⟩,(R u112 (R u109 Z2429 109) 112),(R Z4051 u84 84)⟩,⟨⟨(R u12 Z455 12),(R Z5784 u117 117),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u1 Z1666 1),(R (R Z7252 u28 28) u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2963 121),Z4505⟩,⟨⟨(R u7 Z710 7),Z6789,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u116 Z1858 116),(R Z7547 u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z3427,Z5000⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5231 u86 86) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u54 54),(R Z6921 u88 88),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2223,Z3782⟩,⟨⟨(R u7 Z304 7),(R Z5540 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1387,(R Z7084 u88 88),Z1387,Z1387⟩,(R u121 Z2548 121),(R Z4151 u84 84)⟩,⟨⟨(R Z541 u76 76),Z6717,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1724,Z7300,Z1724,Z1724⟩,(R u121 Z3047 121),Z4602⟩,⟨⟨(R u71 Z748 71),Z6815,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1942,Z7598,Z1942,Z1942⟩,Z3503,(R Z5042 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5273 u86 86) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),Z6962,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2244,Z3825⟩,⟨⟨(R u71 Z333 71),(R Z5666 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1484,(R Z7147 u104 104),Z1484,Z1484⟩,(R u116 Z2647 116),(R Z4218 u86 86)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z6739,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1779,(R Z7413 u28 28),Z1779,Z1779⟩,(R u63 Z3231 63),(R Z4911 u84 84)⟩,⟨⟨(R u1 Z827 1),Z6848,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2021 71),(R Z7698 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3555,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5429,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1274 121),Z7001,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u112 Z2285 112),Z3873⟩,⟨⟨Z387,(R (R Z5719 u102 102) u114 114),Z387,Z387⟩,⟨(R u63 Z1566 63),(R Z7210 u104 104),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u63 Z2839 63),Z4386⟩,⟨⟨Z667,(R Z6759 u104 104),Z667,Z667⟩,⟨Z1819,Z7494,Z1819,Z1819⟩,Z3352,Z4954⟩,⟨⟨Z926,(R Z6874 u104 104),Z926,Z926⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7772,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3620,(R Z5133 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5208 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,Z6903,Z1032,Z1032⟩,Z2196,Z3713⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5495 u114 114) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1364 u28 28),Z7060,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R Z4099 u114 114)⟩,⟨⟨(R u90 Z485 90),Z5809,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1689 65),(R Z7260 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4518 u102 102)⟩,⟨⟨(R u7 Z719 7),(R Z6796 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1866 u104 104),(R Z7581 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3443,(R Z5007 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5249 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z6926,Z1129,Z1129⟩,Z2228,Z3787⟩,⟨⟨(R u71 Z319 71),Z5557,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1391,Z7100,Z1391,Z1391⟩,(R (R Z2586 u52 52) u54 54),(R Z4170 u84 84)⟩,⟨⟨(R u12 Z548 12),Z6723,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1734,Z7329,Z1734,Z1734⟩,(R u121 Z3060 121),(R Z4686 u114 114)⟩,⟨⟨(R u32 Z761 32),(R Z6828 u119 119),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u7 Z1981 7),(R Z7607 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3512,Z5049⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5298 u86 86) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1193 32),Z6973,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u12 Z2252 12),Z3837⟩,⟨⟨(R u7 Z337 7),(R Z5674 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7158 u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2659,(R Z4234 u86 86)⟩,⟨⟨(R Z625 u45 45),(R Z6743 u104 104),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1790,(R (R Z7434 u28 28) u88 88),Z1790,Z1790⟩,Z3318,(R Z4919 u84 84)⟩,⟨⟨(R u65 Z847 65),Z6856,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z7707 u88 88) u104 104),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3577,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5448 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1280 121),Z7006,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u109 Z2339 109),Z3877⟩,⟨⟨(R u1 Z402 1),(R (R Z5741 u102 102) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7218,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R Z2848 u56 56),(R Z4470 u102 102)⟩,⟨⟨Z677,Z6766,Z677,Z677⟩,⟨Z1825,Z7508,Z1825,Z1825⟩,Z3372,Z4964⟩,⟨⟨Z942,Z6885,Z942,Z942⟩,⟨Z2151,Z7797,Z2151,Z2151⟩,Z3644,(R (R (R Z5142 u84 84) u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5216 u86 86) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),Z6908,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2207,Z3754⟩,⟨⟨Z267,(R Z5504 u117 117),Z267,Z267⟩,⟨Z1372,Z7069,Z1372,Z1372⟩,(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),Z4115⟩,⟨⟨(R u12 Z496 12),(R Z5864 u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1698 65),(R Z7267 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3021 57),(R (R Z4539 u102 102) u117 117)⟩,⟨⟨(R u7 Z725 7),Z6802,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1897 u45 45),(R Z7589 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3454,(R Z5015 u114 114)⟩⟩,⟨⟨⟨Z35,(R Z5256 u86 86),Z35,Z35⟩,⟨(R u7 Z1139 7),Z6938,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2235,Z3803⟩,⟨⟨(R u71 Z324 71),(R Z5582 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z7128 u28 28),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,Z2632,(R Z4183 u84 84)⟩,⟨⟨(R u12 Z555 12),Z6727,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z7356 u28 28),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R (R Z3094 u28 28) u64 64),Z4703⟩,⟨⟨(R u32 (R u12 Z775 12) 32),(R Z6832 u88 88),(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨(R u7 Z1990 7),(R Z7624 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3525,(R (R Z5061 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5305 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1205 u56 56),Z6978,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u112 Z2269 112),Z3859⟩,⟨⟨(R u7 Z341 7),(R (R Z5694 u114 114) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1510 62),(R Z7192 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u120 (R u116 Z2709 116) 120),Z4314⟩,⟨⟨(R u109 Z644 109),Z6749,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1799,(R Z7449 u28 28),Z1799,Z1799⟩,Z3326,(R (R Z4926 u86 86) u102 102)⟩,⟨⟨(R u65 Z854 65),Z6860,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2097 57),(R (R Z7736 u28 28) u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3596,(R (R Z5109 u84 84) u114 114)⟩⟩,⟨⟨⟨Z164,(R Z5454 u102 102),Z164,Z164⟩,⟨(R u90 Z1328 90),Z7023,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3881⟩,⟨⟨(R u65 Z422 65),(R Z5755 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1605 u127 127),(R Z7227 u88 88),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u57 Z2946 57),Z4475⟩,⟨⟨Z683,Z6773,Z683,Z683⟩,⟨Z1833,(R Z7518 u88 88),Z1833,Z1833⟩,Z3380,(R Z4975 u117 117)⟩,⟨⟨(R Z966 u84 84),Z6889,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2161,(R Z7802 u119 119),Z2161,Z2161⟩,Z3663,(R Z5148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5224 u86 86) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z6912 u104 104),Z1079,Z1079⟩,Z2217,Z3775⟩,⟨⟨(R Z295 u102 102),(R Z5528 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1376,Z7075,Z1376,Z1376⟩,(R u57 Z2516 57),(R Z4143 u84 84)⟩,⟨⟨(R u12 Z503 12),(R Z6061 u28 28),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1704 65),(R Z7278 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4567 u114 114)⟩,⟨⟨(R u71 Z740 71),Z6811,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1929,(R Z7593 u28 28),Z1929,Z1929⟩,Z3491,(R Z5023 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5264 u86 86) u102 102) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z6942,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2239,Z3809⟩,⟨⟨(R u71 Z329 71),(R Z5658 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1469 u61 61),(R Z7140 u104 104),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R Z2637 u52 52),(R Z4208 u86 86)⟩,⟨⟨(R u12 Z564 12),Z6734,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1763 u102 102) u114 114),Z7398,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u116 Z3117 116),(R Z4906 u84 84)⟩,⟨⟨Z811,(R Z6840 u28 28),Z811,Z811⟩,⟨(R u7 Z1996 7),(R Z7668 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3531,(R (R Z5071 u84 84) u86 86)⟩⟩,⟨⟨⟨Z88,Z5422,Z88,Z88⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6986 u88 88),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u112 Z2274 112),Z3863⟩,⟨⟨(R u71 Z361 71),(R (R Z5711 u102 102) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,Z7203,Z1553,Z1553⟩,(R (R Z2741 u54 54) u61 61),Z4334⟩,⟨⟨Z654,(R Z6754 u28 28),Z654,Z654⟩,⟨Z1815,(R Z7463 u104 104),Z1815,Z1815⟩,Z3337,(R Z4932 u86 86)⟩,⟨⟨Z877,Z6865,Z877,Z877⟩,⟨(R u121 Z2119 121),(R Z7744 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3616,(R (R Z5127 u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5464,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z7042 u88 88),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u62 Z2368 62),Z3886⟩,⟨⟨(R u65 Z430 65),(R Z5774 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z7244 u88 88),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,(R u121 Z2956 121),(R Z4490 u114 114)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6783 u28 28),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1848,(R Z7534 u104 104),Z1848,Z1848⟩,Z3386,Z4993⟩,⟨⟨Z971,Z6893,Z971,Z971⟩,⟨Z2177,(R Z7823 u104 104),Z2177,Z2177⟩,Z3677,(R Z5155 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5181 u84 84) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z6898,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R (R Z2188 u110 110) u122 122),Z3708⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5477 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1361,(R Z7048 u104 104),Z1361,Z1361⟩,(R u112 (R u109 Z2431 109) 112),(R Z4055 u86 86)⟩,⟨⟨(R u90 Z472 90),(R (R Z5803 u114 114) u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1672 1),(R Z7253 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4506⟩,⟨⟨(R u7 Z713 7),Z6793,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1859,(R Z7568 u28 28),Z1859,Z1859⟩,Z3433,(R Z5002 u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5233 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1100 u54 54),Z6923,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2224,Z3783⟩,⟨⟨(R u7 Z309 7),(R Z5545 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1388,Z7086,Z1388,Z1388⟩,(R (R Z2581 u52 52) u54 54),(R Z4154 u84 84)⟩,⟨⟨(R Z543 u76 76),Z6718,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1726,(R Z7302 u104 104),Z1726,Z1726⟩,(R u121 Z3048 121),Z4614⟩,⟨⟨(R u71 Z749 71),(R Z6818 u88 88),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1949 u54 54),(R Z7600 u104 104),(R Z1949 u54 54),(R Z1949 u54 54)⟩,Z3505,(R (R Z5043 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5275 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1177 u88 88) u119 119),Z6964,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,Z2245,Z3830⟩,⟨⟨Z334,Z5667,Z334,Z334⟩,⟨Z1487,(R Z7153 u104 104),Z1487,Z1487⟩,(R u116 Z2648 116),(R Z4219 u86 86)⟩,⟨⟨Z599,Z6740,Z599,Z599⟩,⟨Z1782,Z7415,Z1782,Z1782⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4915 u84 84) u114 114)⟩,⟨⟨(R u65 Z840 65),Z6849,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2052 u48 48),(R (R Z7700 u88 88) u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3572,(R (R Z5096 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5443 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1276 121),Z7002,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2292 u76 76),Z3874⟩,⟨⟨(R u1 Z389 1),(R Z5723 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1590,Z7211,Z1590,Z1590⟩,(R u63 Z2840 63),(R Z4399 u114 114)⟩,⟨⟨Z673,Z6760,Z673,Z673⟩,⟨Z1820,(R Z7496 u104 104),Z1820,Z1820⟩,Z3353,Z4957⟩,⟨⟨Z930,(R Z6875 u104 104),Z930,Z930⟩,⟨Z2136,(R Z7777 u104 104),Z2136,Z2136⟩,Z3633,(R (R Z5134 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5210 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z6905,Z1046,Z1046⟩,Z2198,Z3715⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5497 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1366 u28 28),Z7061,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R u112 (R Z2503 u110 110) 112) u128 128),Z4103⟩,⟨⟨(R u90 Z486 90),(R Z5812 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1692 65),Z7261,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3018,(R (R Z4530 u102 102) u114 114)⟩,⟨⟨(R u7 Z720 7),Z6798,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R (R Z7583 u88 88) u104 104),Z1871,Z1871⟩,Z3445,(R (R Z5008 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5252 u86 86) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),(R Z6927 u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2230,Z3789⟩,⟨⟨(R u71 Z320 71),(R (R Z5573 u114 114) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1392,Z7104,Z1392,Z1392⟩,Z2613,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R u12 Z550 12),Z6724,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1735,(R Z7333 u28 28),Z1735,Z1735⟩,Z3071,(R Z4687 u114 114)⟩,⟨⟨(R u32 (R u12 Z764 12) 32),(R (R Z6829 u28 28) u88 88),(R u32 (R u12 Z764 12) 32),(R u32 (R u12 Z764 12) 32)⟩,⟨(R u7 Z1984 7),Z7608,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3515,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5299 u86 86) u114 114) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1194,Z6975,Z1194,Z1194⟩,(R u12 Z2257 12),Z3839⟩,⟨⟨(R u7 Z338 7),Z5675,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7163 u104 104),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2665 u119 119),(R Z4235 u86 86)⟩,⟨⟨(R u109 Z629 109),Z6744,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1791,(R Z7440 u88 88),Z1791,Z1791⟩,Z3319,(R Z4922 u86 86)⟩,⟨⟨(R u65 Z849 65),Z6857,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z7713 u88 88) u104 104),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3579,(R Z5103 u84 84)⟩⟩,⟨⟨⟨Z141,Z5449,Z141,Z141⟩,⟨(R u90 Z1316 90),Z7009,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3878⟩,⟨⟨(R u65 Z415 65),(R (R Z5743 u102 102) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7219,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u57 Z2939 57),(R Z4471 u102 102)⟩,⟨⟨Z678,Z6767,Z678,Z678⟩,⟨Z1827,(R (R Z7512 u28 28) u88 88),Z1827,Z1827⟩,Z3373,Z4967⟩,⟨⟨Z943,Z6886,Z943,Z943⟩,⟨Z2157,(R Z7798 u104 104),Z2157,Z2157⟩,Z3645,(R (R Z5143 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5218 u86 86) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1072 u86 86) u117 117),Z6909,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,Z2209,Z3756⟩,⟨⟨Z268,(R Z5521 u102 102),Z268,Z268⟩,⟨Z1373,(R Z7072 u28 28),Z1373,Z1373⟩,Z2507,(R (R Z4123 u84 84) u86 86)⟩,⟨⟨(R u12 Z497 12),Z5957,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u65 Z1700 65),Z7268,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3022 57),(R Z4546 u102 102)⟩,⟨⟨(R u71 Z733 71),(R Z6807 u88 88),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z7590 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3456,Z5016⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5258 u86 86) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),Z6939,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2236,Z3805⟩,⟨⟨(R u71 Z325 71),(R Z5653 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1447,(R Z7133 u28 28),Z1447,Z1447⟩,Z2633,(R Z4195 u86 86)⟩,⟨⟨(R u12 Z557 12),Z6731,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1760 u102 102),Z7366,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4714 u117 117)⟩,⟨⟨(R u112 Z788 112),(R (R Z6834 u88 88) u104 104),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u7 Z1992 7),(R Z7634 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3527,(R (R Z5063 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5308 u86 86) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,(R Z6983 u88 88),Z1235,Z1235⟩,Z2270,Z3860⟩,⟨⟨(R u7 Z342 7),(R Z5696 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z7195,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R u116 (R (R Z2716 u84 84) u114 114) 116),Z4322⟩,⟨⟨Z646,Z6750,Z646,Z646⟩,⟨Z1808,(R Z7456 u104 104),Z1808,Z1808⟩,Z3327,(R Z4927 u86 86)⟩,⟨⟨(R u65 Z856 65),(R Z6862 u119 119),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2112 121),(R Z7737 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3613,(R Z5110 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5455 u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z7038,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R (R u109 Z2347 109) u125 125),Z3882⟩,⟨⟨(R u65 Z424 65),Z5756,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1614 32),(R (R Z7238 u28 28) u88 88),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z2947 57),Z4477⟩,⟨⟨Z689,Z6779,Z689,Z689⟩,⟨Z1836,(R Z7522 u28 28),Z1836,Z1836⟩,Z3382,Z4977⟩,⟨⟨(R Z967 u84 84),(R Z6890 u88 88),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2162,(R Z7808 u104 104),Z2162,Z2162⟩,Z3670,(R (R Z5151 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5225 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z6913,Z1082,Z1082⟩,Z2219,Z3776⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5530,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1377,(R Z7077 u104 104),Z1377,Z1377⟩,(R u57 Z2518 57),(R (R Z4146 u84 84) u102 102)⟩,⟨⟨Z519,Z6713,Z519,Z519⟩,⟨Z1712,(R (R Z7286 u104 104) u119 119),Z1712,Z1712⟩,(R u57 Z3032 57),Z4571⟩,⟨⟨(R u71 Z742 71),Z6812,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1931,(R Z7594 u28 28),Z1931,Z1931⟩,Z3498,Z5024⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5266 u86 86) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),Z6950,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2240,Z3818⟩,⟨⟨(R u71 Z330 71),(R (R Z5659 u102 102) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1470 u61 61),Z7141,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R Z2638 u52 52),(R (R Z4210 u86 86) u102 102)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z6735,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z7400 u88 88),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,(R (R Z3120 u122 122) u128 128),(R Z4907 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6841 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1997 7),(R (R Z7688 u28 28) u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3534,(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5425 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z6987 u88 88) u104 104),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u112 Z2279 112),Z3864⟩,⟨⟨(R u71 Z362 71),(R Z5712 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1554 32),(R Z7204 u88 88),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R Z2744 u54 54) u61 61),Z4362⟩,⟨⟨Z656,Z6755,Z656,Z656⟩,⟨Z1816,(R Z7469 u104 104),Z1816,Z1816⟩,Z3339,(R (R Z4933 u86 86) u117 117)⟩,⟨⟨(R Z885 u26 26),Z6866,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z7749 u28 28) u104 104),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3617,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5467 u114 114),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z7043 u28 28),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2401,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z431 65),(R (R Z5775 u114 114) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z7248 u28 28),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,(R u121 Z2957 121),(R Z4491 u114 114)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6785,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u116 Z1852 116),Z7535,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3388,(R Z4996 u114 114)⟩,⟨⟨Z973,Z6894,Z973,Z973⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7824 u104 104),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3689,(R Z5160 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21509 ok21509)
