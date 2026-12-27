import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s40501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178833) (lf 1044923081460219936) (lf 90117)) (node (lf 59926403964965) (lf 1144030862041055256) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 8486511190180933402696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108203214755541699262988326) (lf 7453223270889304653832) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112709673787525) (lf 3383707) (lf 8560226090190170095654) (lf 112709673787525)) (node (lf 105564995960976) (lf 1144030862041055272) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966989007) (lf 139652607492186) (lf 14966989007) (lf 14966989007)) (node (lf 1648386740299874350) (lf 7010429357724455305228) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 48929945329673) (lf 1138740) (lf 1044957166320730200) (lf 48929945329673)) (node (lf 140200551866543) (lf 918836583665713204) (lf 140200551866543) (lf 140200551866543)) (node (lf 66526963769417) (lf 1103509461987557396) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941693) (lf 7674539170375017906196) (lf 1941693) (lf 1941693))) (node (node (lf 1351717) (lf 16644137080) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 7822338323837052616762) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 134703328460868) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8560289130689348747284) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3440987) (lf 7674638258362913259556) (lf 872488965)) (node (lf 97318390243469) (lf 1144050653250650136) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 8412670172889455689804) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 7010528434717234380808) (lf 1908841) (lf 1908841))) (node (node (lf 1433745) (lf 125351036649483) (lf 1044936280431722544) (lf 1433745)) (node (lf 12819308711) (lf 837764092583641132) (lf 12819308711) (lf 12819308711)) (node (lf 123709085573321) (lf 139653412798566) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007699) (lf 7674539165976971395084) (lf 1007699) (lf 1007699))) (node (node (lf 2214813709) (lf 12483387450) (lf 2214813709) (lf 2214813709)) (node (lf 141300197744817) (lf 1008916274136809524) (lf 141300197744817) (lf 141300197744817)) (node (lf 121510733439179) (lf 792723702625468452) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249067201) (lf 6493992585651732906004) (lf 17249067201) (lf 17249067201))) (node (node (lf 1026915284114751620) (lf 1008900880973791256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56629748359235) (lf 123157785346106) (lf 56629748359235) (lf 56629748359235)) (node (lf 1013431976714698912) (lf 1103512766159634536) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457325) (lf 7453250302382673575962) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 8560226089090658467876) (lf 11074183301)) (node (lf 7449485359) (lf 119852807651368) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301387) (lf 126457528238156) (lf 121510062301387) (lf 121510062301387)) (node (lf 1117020816129425608) (lf 1044936277747367944) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5436219409) (lf 327691) (lf 909835988728627270) (lf 5436219409)) (node (lf 11585104749883086422042) (lf 8265006130714777223212) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14295916739) (lf 1103490769484300296) (lf 14295916739) (lf 14295916739)) (node (lf 958517) (lf 7453232280287582666764) (lf 958517) (lf 958517))) (node (node (lf 6375858207) (lf 981896874993221643) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 14227767348) (lf 4765294659) (lf 4765294659)) (node (lf 761947) (lf 1103492970520854566) (lf 761947) (lf 761947)) (node (lf 3211529) (lf 828759098391920660) (lf 3211529) (lf 3211529))) (node (node (lf 22542605918217) (lf 139646432870424) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 9150539929242110165056) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 828743704423596040) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 6125057710773940551712) (lf 3440955) (lf 3440955)))) (node (node (node (lf 109960827576452) (lf 3408249) (lf 1044936279760633894) (lf 109960827576452)) (node (lf 16040583343) (lf 12885426216) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132620) (lf 9150611997831264501844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 129757540335786) (lf 8781541966586139164680) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5704425491) (lf 1144008871808172043) (lf 7674737355146901635140) (lf 5704425491)) (node (lf 35738356244511) (lf 9371900847131911159852) (lf 35738356244511) (lf 35738356244511)) (node (lf 1098999269653364932) (lf 1103490769752735756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905574121656) (lf 7453367388276404027404) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 123158188531856) (lf 1144034160575987723) (lf 123158188531856) (lf 123158188531856)) (node (lf 46734412161093) (lf 1144039658134208564) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825498701915) (lf 134701986283568) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408153) (lf 855765298966937620) (lf 3408153) (lf 3408153))) (node (node (lf 10994520702001000833034) (lf 954873077803057176) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 48933703852041) (lf 7822338331533634011208) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474179749) (lf 6493974564656153624584) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 8560081971703559094304) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 7305658340891777351716) (lf 286731)) (node (lf 59926403915789) (lf 1026943867054456856) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033081294923) (lf 8486529204579442917448) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777095) (lf 8781388844198808289288) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918813498284261508) (lf 3539327) (lf 909828291207708714) (lf 918813498284261508)) (node (lf 3557187619) (lf 1117012562409111592) (lf 3557187619) (lf 3557187619)) (node (lf 16040714443) (lf 9150612004428334268512) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 7674512144379207122956) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330573015638421438472) (lf 864793392365174842) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356162593) (lf 12482723892) (lf 35738356162593) (lf 35738356162593)) (node (lf 12691792317210304249880) (lf 1103472079396962336) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 69826438225983) (lf 6125039689778361270292) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 24741763391493) (lf 3489988632) (lf 24741763391493) (lf 24741763391493)) (node (lf 125907571875973) (lf 112162668904506) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332287299617) (lf 1103503967784779846) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408169) (lf 828750302701420570) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 909828290805055524) (lf 2483134469)) (node (lf 103915460010125) (lf 918828887084204072) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 9371900864724097204300) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500755017) (lf 7010555456314998652936) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695919) (lf 3489988619) (lf 7674728336952530599984) (lf 1695919)) (node (lf 1564851) (lf 981879282806980652) (lf 1564851) (lf 1564851)) (node (lf 123709085524113) (lf 1103458883646619656) (lf 123709085524113) (lf 123709085524113)) (node (lf 679987) (lf 6272613637970259607564) (lf 679987) (lf 679987))) (node (node (lf 6241394709) (lf 954868679756480523) (lf 6241394709) (lf 6241394709)) (node (lf 106115557105825) (lf 954875276826345524) (lf 106115557105825) (lf 106115557105825)) (node (lf 122610245066907) (lf 1103490771363348516) (lf 122610245066907) (lf 122610245066907)) (node (lf 1157564758855778496) (lf 738671708655091732) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1368103) (lf 1144008871808172056) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 126456320278586) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1153045214430625952) (lf 6051162634893771505672) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3211569) (lf 909828290133966874) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3408231) (lf 828759099599880230) (lf 319495)) (node (lf 4228243495) (lf 139646432870440) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849485) (lf 9372062994310682837068) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355080093896) (lf 855758701897170952) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14026940557) (lf 139647305891880) (lf 936859785516154954) (lf 14026940557)) (node (lf 102816351084699) (lf 109962706092076) (lf 102816351084699) (lf 102816351084699)) (node (lf 1744981) (lf 1103503963624030216) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 765688908372852748) (lf 8523817079) (lf 8523817079))) (node (node (lf 35736342749209) (lf 981901273039798283) (lf 35736342749209) (lf 35736342749209)) (node (lf 13356277955) (lf 1026940568519524404) (lf 13356277955) (lf 13356277955)) (node (lf 6241820749) (lf 1103478677137915946) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 792714904183635988) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241161) (lf 954865381221548056) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 9150566950839874437184) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139018789) (lf 7453151213295266594824) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211583) (lf 7453223284083444187168) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1138699) (lf 3506553) (lf 8560145025396877279270) (lf 1138699)) (node (lf 35737416605737) (lf 954875276826345512) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465227) (lf 9371981933915436531796) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 936823495189987336) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801155093) (lf 105562444922932) (lf 936856480538820676) (lf 46732801155093)) (node (lf 11732417495893935505438) (lf 8486511174787770613804) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1098999269653250196) (lf 720657312494387220) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1007675) (lf 909804096448970764) (lf 1007675) (lf 1007675))) (node (node (lf 2885984291) (lf 15033524320) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021381) (lf 16643981364) (lf 55531042021381) (lf 55531042021381)) (node (lf 12913288357932668928030) (lf 134703329247300) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3375389) (lf 7674737328758622568468) (lf 3375389) (lf 3375389))) (node (node (lf 102815948431523) (lf 1117002666804314136) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147973) (lf 8043735289215570313288) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003056068993060733092) (lf 7305631303900850290696) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211591) (lf 101165807894560) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 7453250307880231714852) (lf 1138821)) (node (lf 11068532859376786243596) (lf 1144037459110920216) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12175256455500754599946) (lf 126457259802696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407143526567) (lf 7010510420318724866056) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 139275) (lf 3489857543) (lf 7674755355251759988778) (lf 139275)) (node (lf 12550824099) (lf 15033172008) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 136354475212896) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 8781316788803793485836) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3959644179) (lf 918836587893719098) (lf 3959644179) (lf 3959644179)) (node (lf 175926222913568) (lf 954868679756480564) (lf 175926222913568) (lf 175926222913568)) (node (lf 52232909840411) (lf 1103490771094913056) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 7010483405318030360596) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528088969221) (lf 123151745089560) (lf 55528088969221) (lf 55528088969221)) (node (lf 125908377182341) (lf 116560715481146) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944727638820388896) (lf 134704133767248) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195179) (lf 7674566195271317061658) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 7305793448880598712356) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 1026915279751708712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 9371927886321861476428) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738601) (lf 7674638242969750470664) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 109960491499560) (lf 936845485422542896) (lf 2214731789)) (node (lf 16711688377) (lf 1116987273641361452) (lf 16711688377) (lf 16711688377)) (node (lf 1008921229322190992) (lf 1103469878763061256) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007219) (lf 7453205258689818394636) (lf 2007219) (lf 2007219))) (node (node (lf 1279072873855795212) (lf 1026926277485690944) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 141300197630113) (lf 1035940071326974004) (lf 141300197630113) (lf 141300197630113)) (node (lf 999920078253867162) (lf 134701180977188) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227907) (lf 7453232284685629177876) (lf 3227907) (lf 3227907))) (node (node (lf 10847144904496058220550) (lf 112155286732824) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 7822320312737077985344) (lf 13893181639) (lf 13893181639)) (node (lf 1876195) (lf 7305541231908302716936) (lf 1876195) (lf 1876195)) (node (lf 3375413) (lf 7453367395972985421850) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 8560081975002093977638) (lf 40134926082057)) (node (lf 11879702695) (lf 981886979388424232) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 9150566961834990714964) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906463915) (lf 7674728314962298044424) (lf 15906463915) (lf 15906463915))) (node (node (lf 11879587985) (lf 954857684640038923) (lf 127555697705048) (lf 11879587985)) (node (lf 846779546229620890) (lf 112161729380396) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 102762974726248130400632900) (lf 1103472078054785036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466164312) (lf 882806691430170636) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6510092321) (lf 14227767307) (lf 6510092321) (lf 6510092321)) (node (lf 13624729795) (lf 1144034160575987764) (lf 13624729795) (lf 13624729795)) (node (lf 14832853205) (lf 134701583630378) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 891813891221798932) (lf 3326221) (lf 3326221))) (node (node (lf 57727649128457) (lf 1116994970222805016) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259986953) (lf 123158187999296) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678058756990325784612) (lf 8781316786604770230280) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3350935) (lf 7231871362397781671968) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 3375485) (lf 7674737338654227218470) (lf 614411)) (node (lf 11215908654132681342992) (lf 13690830888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302214727) (lf 8412724223781565628506) (lf 5302214727) (lf 5302214727)) (node (lf 1941677) (lf 8781695088973470040072) (lf 1941677) (lf 1941677))) (node (node (lf 1220740) (lf 119852807651339) (lf 8781695121958818873412) (lf 1220740)) (node (lf 11732696719070832476190) (lf 9150611975841031946284) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1827015) (lf 792714906532446228) (lf 1827015) (lf 1827015)) (node (lf 2105589) (lf 5903651739295679725588) (lf 2105589) (lf 2105589))) (node (node (lf 12013838499) (lf 1117018061242564708) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 7822284280641524072506) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202833862875) (lf 114361558327376) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522845) (lf 909808494495481876) (lf 3522845) (lf 3522845))) (node (node (lf 12550791339) (lf 13690830872) (lf 12550791339) (lf 12550791339)) (node (lf 128106595147913) (lf 116561655005256) (lf 128106595147913) (lf 128106595147913)) (node (lf 61029942616135) (lf 8781370829800298774536) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 7674737335355692335136) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597579) (lf 3227993) (lf 7010555471708161441828) (lf 1597579)) (node (lf 103915460059301) (lf 15435874328) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698520779) (lf 139651399532616) (lf 14698520779) (lf 14698520779)) (node (lf 1071984270166999206) (lf 7674593206973476683784) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 385055) (lf 102263909990424) (lf 882806693846089776) (lf 385055)) (node (lf 1387172460461588500) (lf 15435874344) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12396644407632502292496) (lf 9371981942711529554020) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974947) (lf 828747003226963980) (lf 974947) (lf 974947))) (node (node (lf 12483518602) (lf 1026922978950807610) (lf 12483518602) (lf 12483518602)) (node (lf 106115691389105) (lf 12885426228) (lf 106115691389105) (lf 106115691389105)) (node (lf 104576584816600607743361050) (lf 1103509462792863776) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061708313116862) (lf 7674566191972782178324) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 125905692565667) (lf 864785690750451736) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 8412697184591615311930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025113761) (lf 134705744511064) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326251) (lf 738675007189975066) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 7453376408669798318116) (lf 13221568645)) (node (lf 1433647) (lf 102258474123304) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 9371954907919625748556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835916005) (lf 891813890416492552) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473609) (lf 123151745089547) (lf 891820490707484740) (lf 3288473609)) (node (lf 32439015923739) (lf 8412553061706957799468) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107603027) (lf 134702523547656) (lf 6107603027) (lf 6107603027)) (node (lf 134155586912434) (lf 7305649320498383061004) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 4228128799) (lf 1008916274136809479) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 981901273039798324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1810525) (lf 134702523793446) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 828755799856988180) (lf 3449251) (lf 3449251))) (node (node (lf 15503515811) (lf 125351036878872) (lf 15503515811) (lf 15503515811)) (node (lf 15503777987) (lf 8043699256020504772672) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 5903624711100845686792) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 7674755346455666966554) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 909828290939273254) (lf 79791760605869319544422404)) (node (lf 12819226795) (lf 954868679756480552) (lf 12819226795) (lf 12819226795)) (node (lf 130305886822541) (lf 123159530176596) (lf 130305886822541) (lf 130305886822541)) (node (lf 15235375275) (lf 7674737322161552801800) (lf 15235375275) (lf 15235375275))) (node (node (lf 1812111379) (lf 1026915282369413164) (lf 7674755366246876266558) (lf 1812111379)) (node (lf 12953559213) (lf 8265096202707324796972) (lf 12953559213) (lf 12953559213)) (node (lf 102762974726248130400518164) (lf 765688910721662988) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303956185273) (lf 1044936278015803404) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123708011454609) (lf 1008926172627337306) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 1117015860944044084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 1103489672657010736) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 999900282278887444) (lf 3260687) (lf 3260687))) (node (node (lf 10920940892388331913224) (lf 1026926274868150296) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 57730333745221) (lf 126456722931776) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474425509) (lf 7305604282303086018568) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522881) (lf 8191102054232423186464) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1663115) (lf 3473789) (lf 909818390100131878) (lf 1663115)) (node (lf 864788446912544912) (lf 1008922871206674472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731143) (lf 9371954915616207143002) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 6124985642184786214924) (lf 1957999) (lf 1957999))) (node (node (lf 14228299908) (lf 125353654517812) (lf 1044943972181147718) (lf 14228299908)) (node (lf 17114341567) (lf 136350985551916) (lf 17114341567) (lf 17114341567)) (node (lf 53332287332377) (lf 1103492969312894996) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007277) (lf 828747003763834900) (lf 2007277) (lf 2007277))) (node (node (lf 15235080355) (lf 15436177510) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 8265042167208377647162) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967070927) (lf 1103490773108179006) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 8560226080294565445652) (lf 3227941) (lf 3227941))) (node (node (lf 26941055131685) (lf 1026937269984591896) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 119860189937736) (lf 128107132035209) (lf 128107132035209)) (node (lf 65428391780423) (lf 828752500516749320) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342667) (lf 8560199065293870940192) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 8560289137286418513952) (lf 286725)) (node (lf 26941055082509) (lf 14630469656) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747592) (lf 123158724870216) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407277777123) (lf 7674584199774221926408) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552868493) (lf 3408255) (lf 1044926379995103270) (lf 112711552868493)) (node (lf 105564995944592) (lf 1008926169741606952) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040730831) (lf 9372063002007264231514) (lf 16040730831) (lf 16040730831)) (node (lf 13503584176538181550126) (lf 7231790286609372577804) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 48930482233353) (lf 139646432870411) (lf 1071984262045827160) (lf 48930482233353)) (node (lf 17114325167) (lf 954865381221548084) (lf 17114325167) (lf 17114325167)) (node (lf 53332287234073) (lf 1044916485665652756) (lf 53332287234073) (lf 53332287234073)) (node (lf 1810621) (lf 693635712381304852) (lf 1810621) (lf 1810621))) (node (node (lf 29139809902627) (lf 17046683659) (lf 29139809902627) (lf 29139809902627)) (node (lf 112713432342661) (lf 8043699252721969889338) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690018385) (lf 1103509465208782916) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 6051252716781923729434) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 792723700276658212) (lf 1409359877)) (node (lf 130304007577765) (lf 94561490010152) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 8486457149184428113996) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755045) (lf 7305676339897124077576) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695889) (lf 196619) (lf 7453340386469849055280) (lf 1695889)) (node (lf 1564857) (lf 864785690750517292) (lf 1564857) (lf 1564857)) (node (lf 123709085556937) (lf 9372063008604333998182) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007667) (lf 693631314334793740) (lf 1007667) (lf 1007667))) (node (node (lf 1812111373) (lf 1144016568389681159) (lf 1812111373) (lf 1812111373)) (node (lf 141300197744801) (lf 13422362676) (lf 141300197744801) (lf 141300197744801)) (node (lf 121510733439131) (lf 134702523777060) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018081) (lf 828752501322055700) (lf 17249018081) (lf 17249018081))) (node (node (lf 125355399856260) (lf 1026915279751708696) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630151028807) (lf 9150593969139103825978) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153045214564941984) (lf 5460866824533992112136) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506477) (lf 765696604954247194) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 1044925280483475492) (lf 13221666949)) (node (lf 3154468903) (lf 123151745187880) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323595) (lf 9371981929517390020684) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355080093924) (lf 7305766411889671651336) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9731940489) (lf 1138728) (lf 936857586492899398) (lf 9731940489)) (node (lf 105015911276715) (lf 8412580083304722071596) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794259) (lf 1103492968507588616) (lf 1794259) (lf 1794259)) (node (lf 2040053) (lf 747674509863337996) (lf 2040053) (lf 2040053))) (node (node (lf 1318945) (lf 981896878281670732) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1117009263874179124) (lf 5033730115) (lf 5033730115)) (node (lf 6510321749) (lf 1103496269055787046) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 7231916391796985692180) (lf 3227913) (lf 3227913))) (node (node (lf 57727112241189) (lf 864793387331960856) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 9371900858127027437632) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930162520101) (lf 7010429355525432049672) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506491) (lf 6493992592248802672672) (lf 3506491) (lf 3506491)))) (node (node (node (lf 109960827576452) (lf 3424633) (lf 1071957877524906022) (lf 109960827576452)) (node (lf 8781505959783715651750) (lf 1008916274136809512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 9371972926716181774420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857051963562) (lf 7674755336560062316552) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1677893637) (lf 102258474123275) (lf 891820484265033796) (lf 1677893637)) (node (lf 69823350956091) (lf 8412697176895033917484) (lf 69823350956091) (lf 69823350956091)) (node (lf 1098999269653364884) (lf 1103492968776024076) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410180968632) (lf 7453376395475658784780) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 123158188531856) (lf 1026943867054456843) (lf 123158188531856) (lf 123158188531856)) (node (lf 55530505183301) (lf 15435874356) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034719) (lf 1103509463866605616) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424537) (lf 7674728321559367811092) (lf 3424537) (lf 3424537))) (node (node (lf 10994520702000933650442) (lf 981894675969933336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874249) (lf 8412634141893413404744) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307497435301) (lf 828750301493461000) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260741) (lf 882806692772347936) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 7453232293481722200100) (lf 548875)) (node (lf 11068262641749675245580) (lf 1035951066443415576) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99739700883462732043010058) (lf 125357748158536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777063) (lf 6272640657369000624136) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 2684551179) (lf 7453367404769078444074) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 1144034160575987752) (lf 3557187603) (lf 3557187603)) (node (lf 14966972615) (lf 9371972933313251541088) (lf 14966972615) (lf 14966972615)) (node (lf 16040911023) (lf 666609716570521612) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 900822189384204346) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 1116994970222805044) (lf 175926223028272) (lf 175926223028272)) (node (lf 12691900403601361141784) (lf 792721503199559712) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 14093884496544902529118) (lf 6272613642368306118676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528357437477) (lf 102258474024984) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377247941) (lf 9150503897146556252218) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 1103509465343000646) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424553) (lf 7231844337501482516506) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630618117) (lf 3244383) (lf 101166076330020) (lf 4630618117)) (node (lf 130303739076749) (lf 954857684640038952) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 8265123241897275113548) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500754985) (lf 7231916385199915925512) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113261375783050) (lf 9328558120) (lf 882802289893998640) (lf 113261375783050)) (node (lf 1466535) (lf 1008900880973856812) (lf 1466535) (lf 1466535)) (node (lf 1008921229322191048) (lf 630578722877046792) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 111830139851395718072385586) (lf 828750301761896460) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241394701) (lf 981890277923356683) (lf 6241394701) (lf 6241394701)) (node (lf 106115288670369) (lf 981896874993221684) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245001371) (lf 1103492970386636836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 8560027921910960783380) (lf 3162371) (lf 3162371))) (node (node (lf 56627600613411) (lf 102258474123288) (lf 56627600613411) (lf 56627600613411)) (node (lf 12027736546106405347334) (lf 136351925076026) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859683) (lf 6124949611188743929864) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 101165405241370) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3457383) (lf 7305703377987562766374) (lf 581639)) (node (lf 7449468967) (lf 864793387331960872) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 8265123246295321624660) (lf 130305886871693) (lf 130305886871693)) (node (lf 136355080077512) (lf 8560145008904202862600) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10805715081) (lf 94561490010123) (lf 111063023157322) (lf 10805715081)) (node (lf 855787295844221098) (lf 9371846803936382615596) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 48933972369477) (lf 1103509461182251016) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 7453277316283856453644) (lf 8121147495) (lf 8121147495))) (node (node (lf 4362346521) (lf 981901276328181844) (lf 4362346521) (lf 4362346521)) (node (lf 13624713411) (lf 1035947767908483124) (lf 13624713411) (lf 13624713411)) (node (lf 761941) (lf 1103489672254357546) (lf 761941) (lf 761941)) (node (lf 3178765) (lf 8560081965106489327636) (lf 3178765) (lf 3178765))) (node (node (lf 26940786647049) (lf 981886979388424216) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453641) (lf 9371927879724791709760) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930162274341) (lf 7674512142180183867400) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 7674584212968361459744) (lf 3244351) (lf 3244351)))) (node (node (node (lf 106507) (lf 3539321) (lf 7305793449980110340134) (lf 106507)) (node (lf 35737416572945) (lf 981896874993221672) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436465223) (lf 136353669906516) (lf 5436465223) (lf 5436465223)) (node (lf 7315497005) (lf 8560226073697495678984) (lf 7315497005) (lf 7315497005))) (node (node (lf 3556941829) (lf 112155286732811) (lf 8560226106682844512324) (lf 3556941829)) (node (lf 11732696719620923932718) (lf 123156845821996) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 14967005383) (lf 1103472078591655956) (lf 14967005383) (lf 14967005383)) (node (lf 1007725) (lf 8191264172823892541452) (lf 1007725) (lf 1007725))) (node (node (lf 2886000675) (lf 1035953267949748324) (lf 2886000675) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 17046683700) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913288357382577569822) (lf 134703463465030) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391773) (lf 891794095985967124) (lf 3391773) (lf 3391773))) (node (node (lf 11611234467) (lf 1144024264971190296) (lf 11611234467) (lf 11611234467)) (node (lf 110514274869385) (lf 8265096218100487585864) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074083391570215076) (lf 7453205256490795139080) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 7453340377673756033056) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 765702102512386084) (lf 1335429)) (node (lf 97318390292645) (lf 15301640216) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 9150620998433449492552) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008828350631) (lf 7231871349203642138632) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 3489857547) (lf 909820589123387434) (lf 385041)) (node (lf 1387172460461703204) (lf 1035953265466703912) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53331750395977) (lf 139653010145376) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 6051225687487578062860) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6107127827) (lf 954865381221548043) (lf 6107127827) (lf 6107127827)) (node (lf 106115691421881) (lf 981890277923356724) (lf 106115691421881) (lf 106115691421881)) (node (lf 104576584825608357357961290) (lf 1103496268653133856) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140754603065566) (lf 7231844334202947633172) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 55528894341157) (lf 125351036780568) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 9150539925943575281722) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025212113) (lf 1103503968455868496) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244331) (lf 720660608680460314) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 7453367401470543560740) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 11543085096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140365) (lf 8412724216084984234060) (lf 51132727140365) (lf 51132727140365)) (node (lf 57731139051561) (lf 792708307113869320) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3288473613) (lf 116553870016523) (lf 1044931877553242160) (lf 3288473613)) (node (lf 16644571321) (lf 1144008871808237612) (lf 16644571321) (lf 16644571321)) (node (lf 1008921229322158224) (lf 1103472077786349576) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859795) (lf 7674566187574735667212) (lf 1859795) (lf 1859795))) (node (node (lf 1279072873453092876) (lf 1035933476740448320) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 7121298999747529801888) (lf 13690830900) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 999920078253801626) (lf 1103509463061299236) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3252619) (lf 7674593213570546450452) (lf 3252619) (lf 3252619))) (node (node (lf 10847144907794660253702) (lf 116553870114840) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127007486189767) (lf 8265042170506912530496) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789635) (lf 7453115184498247565320) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 8560172040397571784730) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 855785095410728998) (lf 79790579942186610048679940)) (node (lf 12819243183) (lf 12482723880) (lf 12819243183) (lf 12819243183)) (node (lf 121510062301325) (lf 9371927890719907987540) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040878283) (lf 882780299661443080) (lf 16040878283) (lf 16040878283))) (node (node (lf 14027071633) (lf 981879282806915083) (lf 8560172060188781084734) (lf 14027071633)) (node (lf 855786745484361882) (lf 9150503889449974857772) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 102762974726248130400632852) (lf 1103473177566429196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583272) (lf 909828289194442764) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 35736342700049) (lf 14228217940) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235342531) (lf 1026943867054456884) (lf 15235342531) (lf 15235342531)) (node (lf 14832853197) (lf 1103509463463952426) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 909828289731313684) (lf 3162383) (lf 3162383))) (node (node (lf 10920940892388331929636) (lf 1144016568389681176) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 48933703852101) (lf 9150593972437638709312) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076771388835266596) (lf 5903651732698609958920) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 7305658338692754096160) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155211) (lf 3391869) (lf 891803991590617126) (lf 1155211)) (node (lf 11215908654132681310224) (lf 1117004865827602472) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6375989323) (lf 8486511200076538052698) (lf 6375989323) (lf 6375989323)) (node (lf 15906676941) (lf 5682263784414951669772) (lf 15906676941) (lf 15906676941))) (node (node (lf 14228299908) (lf 119856096297012) (lf 909835982286176326) (lf 14228299908)) (node (lf 12953575611) (lf 9371972904725949218860) (lf 12953575611) (lf 12953575611)) (node (lf 14899888326) (lf 134702523645972) (lf 14899888326) (lf 14899888326)) (node (lf 2105581) (lf 6051225691885624573972) (lf 2105581) (lf 2105581))) (node (node (lf 15235063971) (lf 1144039658134208523) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 105565599039546) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321423) (lf 16443179096) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 8560199058696801173524) (lf 3178785) (lf 3178785))) (node (node (lf 12550758563) (lf 1144026463994478616) (lf 12550758563) (lf 12550758563)) (node (lf 128107132035269) (lf 9150539933640156676168) (lf 128107132035269) (lf 128107132035269)) (node (lf 61029942616103) (lf 6125057697579801018376) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 891800693055733792) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597603) (lf 3277145) (lf 7231916400593078714404) (lf 1597603)) (node (lf 95119232770189) (lf 1144040757645852696) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 9372062992111659581512) (lf 14698537163) (lf 14698537163)) (node (lf 1044962122311188646) (lf 747672310840082440) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 647215) (lf 116553869885451) (lf 891813893100847152) (lf 647215)) (node (lf 12819308723) (lf 16643981352) (lf 12819308723) (lf 12819308723)) (node (lf 12396644407632502259728) (lf 136354743648356) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974931) (lf 7231817308207136849932) (lf 974931) (lf 974931))) (node (node (lf 14631002250) (lf 1035930178205564986) (lf 14631002250) (lf 14631002250)) (node (lf 106115691389089) (lf 1116998268757737524) (lf 106115691389089) (lf 106115691389089)) (node (lf 104576584825607806998102042) (lf 1103473179177041956) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140203706269886) (lf 720657310145576980) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 125905692565637) (lf 900814488306286616) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 119859250413626) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890896033) (lf 127551604064344) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375405) (lf 828753601236353050) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 3288719403) (lf 105557411659816) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939109294114947084) (lf 125358016593996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608659657) (lf 909828288926007304) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5435957257) (lf 125353654517800) (lf 909834889216999492) (lf 5435957257)) (node (lf 11585104751532957909034) (lf 102266124582956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 5704933395) (lf 101164197568520) (lf 5704933395) (lf 5704933395)) (node (lf 991349) (lf 7453223273088327909388) (lf 991349) (lf 991349))) (node (node (lf 6375612447) (lf 13422911560) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933327044768) (lf 1008922871206674484) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6510321755) (lf 101166210834470) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 7453250299084138692628) (lf 3514795) (lf 3514795))) (node (node (lf 15503581351) (lf 126450682724376) (lf 15503581351) (lf 15503581351)) (node (lf 1035941177416278210) (lf 112163071557696) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15504007331) (lf 6051198663690790535176) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 909811793030365210) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605869320014209030) (lf 3359091) (lf 936849888703545382) (lf 79791760605869320014209030)) (node (lf 16040452267) (lf 981890277923356712) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898132676) (lf 9150593983432754987092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857723248842) (lf 891787498916200456) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1220629) (lf 1035922481624170540) (lf 909831584239665214) (lf 1220629)) (node (lf 105565801365676) (lf 8412670155297269645356) (lf 105565801365676) (lf 105565801365676)) (node (lf 121510330785989) (lf 1103478675124649996) (lf 121510330785989) (lf 121510330785989)) (node (lf 140754200461544) (lf 7453340366678639755276) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12886220944) (lf 1026940568519524363) (lf 12886220944) (lf 12886220944)) (node (lf 1613893) (lf 1144037459110920244) (lf 1613893) (lf 1613893)) (node (lf 1008927827197329612) (lf 1103490772168654896) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3293455) (lf 1044936278552674324) (lf 3293455) (lf 3293455))) (node (node (lf 1400875) (lf 12885426200) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 9371981922920320254016) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909316706469) (lf 7453178234893030866952) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 8560036935707285307424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3506557) (lf 8191264187117543702566) (lf 1155085)) (node (lf 105564995961004) (lf 1026937269984591912) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449862223) (lf 125358956118106) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291535) (lf 6272559594774731063308) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14228299908) (lf 126453166161972) (lf 936859779073704010) (lf 14228299908)) (node (lf 140200686117039) (lf 139649520484396) (lf 140200686117039) (lf 140200686117039)) (node (lf 66526426865737) (lf 1103496267847827476) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007261) (lf 7231817312605183361044) (lf 2007261) (lf 2007261))) (node (node (lf 12013887651) (lf 1117019160754192486) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 8486403096093294919738) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587355) (lf 134702925807678) (lf 17114587355) (lf 17114587355)) (node (lf 3309861) (lf 8781587009179482718228) (lf 3309861) (lf 3309861))) (node (node (lf 26941055131661) (lf 1035944469373550616) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044949476249747652) (lf 9150566955237920948296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 61029808136231) (lf 7010501413119470108680) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 8781559994178788212768) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 6494001601647080685604) (lf 548869)) (node (lf 59926672416805) (lf 1117012562409111576) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249731208) (lf 9150593976835685220424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608643271) (lf 738665111585325064) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552835717) (lf 3441023) (lf 7453277332776530870314) (lf 112711552835717)) (node (lf 1466419) (lf 1026940568519524392) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 8486529217773582450784) (lf 13893198023) (lf 13893198023)) (node (lf 13503584176538181550126) (lf 7305577262904345001996) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1261056276323049492) (lf 139647305891892) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1144019871287689390) (lf 981886979388424244) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 66526963769369) (lf 1103512760522489876) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153055660864929980) (lf 8559982885914686996500) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 55528894275619) (lf 17046790270) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377215173) (lf 8265060181606887161914) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018337) (lf 1103512763743715396) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 6125039693076896153626) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 8191147092427720228900) (lf 2483101701)) (node (lf 103915728511117) (lf 837764092583575592) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162635) (lf 116561923440716) (lf 59928820162635) (lf 59928820162635)) (node (lf 57731273498697) (lf 7453250292487068925960) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433739) (lf 1138712) (lf 8560145030894435418160) (lf 1433739)) (node (lf 1515687) (lf 918828887084269612) (lf 1515687) (lf 1515687)) (node (lf 114912724066449) (lf 139654620758136) (lf 114912724066449) (lf 114912724066449)) (node (lf 811091) (lf 6051252709085342334988) (lf 811091) (lf 811091))) (node (node (lf 6241345549) (lf 1144016569262653498) (lf 6241345549) (lf 6241345549)) (node (lf 106115557171377) (lf 1117002666804314164) (lf 106115557171377) (lf 106115557171377)) (node (lf 121510733373595) (lf 101166076616740) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 7453223277486374420500) (lf 17249018049) (lf 17249018049))) (node (node (lf 1026915284114751620) (lf 11543085080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027628456416746422278) (lf 125356808634426) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9445746397716005126304) (lf 5682227753418909384712) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522861) (lf 7453277323980437848090) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 828755801064947750) (lf 13221798021)) (node (lf 4228243499) (lf 426024) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 136353133035596) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542600) (lf 7453340364479616499720) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10805715085) (lf 136348770959400) (lf 108863999901766) (lf 10805715085)) (node (lf 105015911276699) (lf 105564659515436) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728707) (lf 1103496267042521096) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 8560036924712169029644) (lf 2007269) (lf 2007269))) (node (node (lf 2214846489) (lf 1008918473160097803) (lf 2214846489) (lf 2214846489)) (node (lf 5570601027) (lf 1144030862041055284) (lf 5570601027) (lf 5570601027)) (node (lf 6510321741) (lf 134701315194918) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 7453277320681902964756) (lf 3260681) (lf 3260681))) (node (node (lf 26940786663433) (lf 900822184887795736) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 8265123235300205346880) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930430971973) (lf 7231790284410349322248) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522875) (lf 828752502127362080) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13422895236) (lf 3449251) (lf 7453340380972290916390) (lf 13422895236)) (node (lf 1450033) (lf 13422362664) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 126458065109076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 8191264170624869285896) (lf 1941613) (lf 1941613))) (node (node (lf 3556974613) (lf 102263909990452) (lf 8560181070686570725444) (lf 3556974613)) (node (lf 69823350956079) (lf 119858310889516) (lf 69823350956079) (lf 69823350956079)) (node (lf 1098995421161226388) (lf 909804098797781004) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1040507) (lf 7674737324360576057356) (lf 1040507) (lf 1040507))) (node (node (lf 1335331) (lf 1026943869671735392) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 1117019159478976564) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825498701855) (lf 1044931878828441648) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490073) (lf 882786896731209748) (lf 3490073) (lf 3490073))) (node (node (lf 102816082665643) (lf 1008916274136809496) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745161) (lf 112163608428616) (lf 57730333745161) (lf 57730333745161)) (node (lf 9003074085041039229124) (lf 7010483398720960593928) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342661) (lf 909828290536620064) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 747687704002871332) (lf 548899)) (node (lf 11068532859376786292772) (lf 15033171992) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175202411205714526218) (lf 9150611991234194735176) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608413863) (lf 6494001586253917896712) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828891648401546) (lf 94560952975371) (lf 8560172049193664806954) (lf 918828891648401546)) (node (lf 1532083) (lf 1026943867054456872) (lf 1532083) (lf 1532083)) (node (lf 16040714439) (lf 126458870415456) (lf 16040714439) (lf 16040714439)) (node (lf 17114718415) (lf 8191020978444014092300) (lf 17114718415) (lf 17114718415))) (node (node (lf 3959676955) (lf 918836583665713159) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028256) (lf 1144016568389681204) (lf 175926223028256) (lf 175926223028256)) (node (lf 12691900407449987383320) (lf 1103478676466827296) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902529086) (lf 6493974571253223391252) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29139809902597) (lf 105557411561496) (lf 29139809902597) (lf 29139809902597)) (node (lf 117111747289221) (lf 8043735281518988918842) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517664) (lf 1103512763877933126) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457321) (lf 7305631313796454940698) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 1044936279626416164) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 981879282806915112) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710733) (lf 8412697194487219961932) (lf 59928551710733) (lf 59928551710733)) (node (lf 57731273269289) (lf 7305703361494888349704) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187857) (lf 102263909990440) (lf 891809489148756016) (lf 1187857)) (node (lf 1564839) (lf 1026915279751774252) (lf 1564839) (lf 1564839)) (node (lf 8265082710607389065360) (lf 1103463281693196296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007267) (lf 7231844329804901122060) (lf 2007267) (lf 2007267))) (node (node (lf 1279039888104259596) (lf 1008911876090232843) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 141300197695665) (lf 1008918473160097844) (lf 141300197695665) (lf 141300197695665)) (node (lf 120410684874907) (lf 909817292937314340) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 6494001592850987663380) (lf 3187075) (lf 3187075))) (node (node (lf 10846892702916925472774) (lf 105557411659800) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12027736546106338197510) (lf 139650460008506) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913040483) (lf 7010393326728413020168) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 7453340374375221149722) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3342697) (lf 7453277330577507614758) (lf 1122313)) (node (lf 7449600047) (lf 900822184887795752) (lf 7449600047) (lf 7449600047)) (node (lf 121510062301381) (lf 8412697198885266473044) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960227) (lf 7305793433487435923464) (lf 16040960227) (lf 16040960227))) (node (node (lf 11879456905) (lf 900814492802809900) (lf 114361558040656) (lf 11879456905)) (node (lf 855787295844221082) (lf 7822338316140471222316) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 51133264076869) (lf 1103512759717183496) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 792710506137124876) (lf 8523800679) (lf 8523800679))) (node (node (lf 6509830169) (lf 1008922871206674443) (lf 6509830169) (lf 6509830169)) (node (lf 14161584323) (lf 14630469684) (lf 14161584323) (lf 14161584323)) (node (lf 761933) (lf 1103490771766001706) (lf 761933) (lf 761933)) (node (lf 3195149) (lf 855785094202769428) (lf 3195149) (lf 3195149))) (node (node (lf 57727649128485) (lf 1026922976333217816) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745223) (lf 8412724209487914467392) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678076773038304280644) (lf 666607517547266056) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277119) (lf 6494001599448057430048) (lf 3277119) (lf 3277119)))) (node (node (node (lf 221195) (lf 3187075) (lf 7674728331454972461094) (lf 221195)) (node (lf 91880723694654925561987088) (lf 1008918473160097832) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376005711) (lf 139652204838996) (lf 6376005711) (lf 6376005711)) (node (lf 1941733) (lf 1044909887320686600) (lf 1941733) (lf 1941733))) (node (node (lf 5704687637) (lf 116553870114827) (lf 1044942872669519940) (lf 5704687637)) (node (lf 96114251527134608856825886) (lf 9371954890327439704108) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1827027) (lf 1103473178103300116) (lf 1827027) (lf 1827027)) (node (lf 893021) (lf 8781559983183671934988) (lf 893021) (lf 893021))) (node (node (lf 11208532131) (lf 15301640199) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1144050653250650164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321435) (lf 134703731900490) (lf 15101321435) (lf 15101321435)) (node (lf 3440925) (lf 8560181044298291658772) (lf 3440925) (lf 3440925))) (node (node (lf 12550774955) (lf 1008918473160097816) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035271) (lf 8412670170690432434248) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 7674566185375712411656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260743) (lf 8560145022098342395936) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 8191120070829955956772) (lf 1597573)) (node (lf 103915728511147) (lf 1117018059967332376) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 9371981927318366765128) (lf 13893214411) (lf 13893214411)) (node (lf 131407143297191) (lf 7305658325498614562824) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 9328558104) (lf 8560199070791429079082) (lf 647185)) (node (lf 1387172460461703188) (lf 15301640232) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 101553310987325458780586000) (lf 9372063005305799114848) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1144045712428351662) (lf 6125012663782550487052) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6107389979) (lf 981886979388424203) (lf 6107389979) (lf 6107389979)) (node (lf 106115691421873) (lf 1026926274868150324) (lf 106115691421873) (lf 106115691421873)) (node (lf 104576584825608357357961242) (lf 134700912541728) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754603065534) (lf 7305631310497920057364) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 55528894275589) (lf 327704) (lf 55528894275589) (lf 55528894275589)) (node (lf 7822338331541218279556) (lf 9371900854828492554298) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025212065) (lf 1103509466014089296) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260715) (lf 6272631660065350516762) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 7674728330355460833316) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1116987273641295912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 123158993305676) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500509225) (lf 8560081958509419560968) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435957261) (lf 119852807553035) (lf 1071953475720118320) (lf 5435957261)) (node (lf 1531963) (lf 7527109346167288709164) (lf 1531963) (lf 1531963)) (node (lf 1008921229187940496) (lf 1103473177297993736) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859763) (lf 720652912099065868) (lf 1859763) (lf 1859763))) (node (node (lf 1279072873855746060) (lf 12885426187) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 9445602264933595545776) (lf 1117004865827602484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 990912328639266970) (lf 1103478676869480486) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3318163) (lf 747678907909849108) (lf 3318163) (lf 3318163))) (node (node (lf 10847144907794593103878) (lf 119852807651352) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503794375) (lf 109964048269376) (lf 15503794375) (lf 15503794375)) (node (lf 15369789603) (lf 7674476113383164837896) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 7453376403172240179226) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 882806693175001126) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 1144016568389681192) (lf 16040468655) (lf 16040468655)) (node (lf 130306155323533) (lf 8412724220483030745172) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040878251) (lf 8560172030501967134728) (lf 16040878251) (lf 16040878251))) (node (node (lf 14027202705) (lf 1008900880973791243) (lf 7674737351848366751806) (lf 14027202705)) (node (lf 12953559227) (lf 9371864818334892130348) (lf 12953559227) (lf 12953559227)) (node (lf 102762974708232082422267924) (lf 747674512212148236) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988264583256) (lf 936849886958714892) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 53330676293657) (lf 1144030862041055243) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 1035951066443415604) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 134702523875376) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 936849887495585812) (lf 3211535) (lf 3211535))) (node (node (lf 10920940888539839889416) (lf 954868679756480536) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729796874309) (lf 9371954901322555981888) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076773038304034852) (lf 6051225685288554807304) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440961) (lf 7453232291282698944544) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1269899) (lf 3416479) (lf 8560181054193896308774) (lf 1269899)) (node (lf 106114751783085) (lf 1144026463994478632) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731147) (lf 123159932829786) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 5903624713299868942348) (lf 15906676909) (lf 15906676909))) (node (node (lf 1736853) (lf 123154631229492) (lf 936857580050448454) (lf 1736853)) (node (lf 140200686117051) (lf 126455380754476) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332287332425) (lf 1103486372243030036) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105565) (lf 6125012668180596998164) (lf 2105565) (lf 2105565))) (node (node (lf 11476983971) (lf 1144039659006836836) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 9150449853951027707962) (lf 117111478853827) (lf 117111478853827)) (node (lf 17114603743) (lf 134705745166440) (lf 17114603743) (lf 17114603743)) (node (lf 3244321) (lf 936830092259754004) (lf 3244321) (lf 3244321))) (node (node (lf 6862972516324592599178) (lf 981901273039798296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 9371900862525073948744) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273252903) (lf 6272631650169745866760) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 7674755349754201849888) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 106663500660868) (lf 3359067) (lf 7305703376888051138596) (lf 106663500660868)) (node (lf 103915460059277) (lf 16643981336) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 8043735291414593568844) (lf 14698504387) (lf 14698504387)) (node (lf 1071984270166769830) (lf 8560036922513145774088) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 81605370723245044590002182) (lf 116557561364504) (lf 909828291610361904) (lf 81605370723245044590002182)) (node (lf 12416606375) (lf 17046683688) (lf 12416606375) (lf 12416606375)) (node (lf 114912858317001) (lf 139653278580836) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 7305604284502109274124) (lf 974899) (lf 974899))) (node (node (lf 119859250946186) (lf 12482723847) (lf 119859250946186) (lf 119859250946186)) (node (lf 141300197744825) (lf 1144019866924613684) (lf 141300197744825) (lf 141300197744825)) (node (lf 122610379350219) (lf 1103475378200330276) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249067257) (lf 8560009907512451268628) (lf 17249067257) (lf 17249067257))) (node (node (lf 94569074278532) (lf 918828887084204056) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670172896167501956) (lf 9150566947541339553850) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 141302345375905) (lf 134706147213400) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391789) (lf 7453232287984164061210) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 891802892078989348) (lf 11074117765)) (node (lf 3288719399) (lf 112155286732840) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939107644646129676) (lf 9150611993433217990732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835915977) (lf 936849886690279432) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288604689) (lf 126453166161960) (lf 936856486981271620) (lf 3288604689)) (node (lf 11585104751532957909018) (lf 9150422824656682041388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1745107) (lf 1103486371437723656) (lf 1745107) (lf 1745107)) (node (lf 958565) (lf 738667310608580620) (lf 958565) (lf 958565))) (node (node (lf 4228112411) (lf 954875276826345483) (lf 4228112411) (lf 4228112411)) (node (lf 9445602263833815416992) (lf 1026937269984591924) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6241869909) (lf 1103489671985922086) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 7674611227969055965204) (lf 3383707) (lf 3383707))) (node (node (lf 126455515504802) (lf 426008) (lf 126455515504802) (lf 126455515504802)) (node (lf 1646665) (lf 9150503900445091135552) (lf 1646665) (lf 1646665)) (node (lf 1859779) (lf 6124985639985762959368) (lf 1859779) (lf 1859779)) (node (lf 3359035) (lf 8560199061995336056858) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 101166210547750) (lf 110510650499205)) (node (lf 12819226791) (lf 1008911876090232872) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 9371954912317672259668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723248810) (lf 8191246156226359771144) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1677893651) (lf 11543085067) (lf 936853182003937342) (lf 1677893651)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 117112149942421) (lf 134702523580428) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410180968632) (lf 855760900920426508) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 15033704592) (lf 14630469643) (lf 15033704592) (lf 15033704592)) (node (lf 55530505150531) (lf 15301640244) (lf 55530505150531) (lf 55530505150531)) (node (lf 1826911) (lf 1103492971191943216) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 1071957876316946452) (lf 3326223) (lf 3326223))) (node (node (lf 90067113590792198824411146) (lf 1116998268757737496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 136352327729216) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307766132933) (lf 6051252706886319079432) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 7453250305681208459296) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5167751181) (lf 3539325) (lf 8781559997477323096102) (lf 5167751181)) (node (lf 97318457409680) (lf 1035944469373550632) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027448523) (lf 126458467762266) (lf 14027448523) (lf 14027448523)) (node (lf 69826438291503) (lf 6493920523659648335884) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143619751945) (lf 425991) (lf 1071967769371279434) (lf 18143619751945)) (node (lf 12819325103) (lf 9372062976718496792620) (lf 12819325103) (lf 12819325103)) (node (lf 48933972287513) (lf 134700107235348) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007229) (lf 7305604288900155785236) (lf 2007229) (lf 2007229))) (node (node (lf 15235113123) (lf 1144040758518464614) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 109963645616186) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114587343) (lf 1103509464806129726) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 1044916484390453268) (lf 3162407) (lf 3162407))) (node (node (lf 59926672416811) (lf 14227767320) (lf 59926672416811) (lf 59926672416811)) (node (lf 936859236700815496) (lf 9371927884122838220872) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108203214782563847118798918) (lf 7231862342004387381256) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 936836689329520672) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286727) (lf 3293521) (lf 828753601907441700) (lf 286727)) (node (lf 59926672416781) (lf 1144034160575987736) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 9371954905720602493000) (lf 1663051) (lf 1663051)) (node (lf 128108608643239) (lf 8560027915313891016712) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 774698310208405636) (lf 3506559) (lf 792726998811541546) (lf 774698310208405636)) (node (lf 3959857203) (lf 14630469672) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 125359358771296) (lf 14966972619) (lf 14966972619)) (node (lf 17114718439) (lf 7453151215494289850380) (lf 17114718439) (lf 17114718439))) (node (node (lf 1261056276323049480) (lf 864793387331960843) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1581121) (lf 1035930175722176564) (lf 1581121) (lf 1581121)) (node (lf 66526426767385) (lf 1103509462390210586) (lf 66526426767385) (lf 66526426767385)) (node (lf 2089087) (lf 6051252713483388846100) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 94560953106456) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 8412634134196832010298) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332689952801) (lf 134703462678598) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 6272613645666841002010) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3162463) (lf 8560081973902582349860) (lf 4630585349)) (node (lf 130304007577741) (lf 864785690750451752) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498665) (lf 828759097586614280) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695883) (lf 94567328481320) (lf 7305793455477668479024) (lf 1695883)) (node (lf 12819259559) (lf 954857684640104492) (lf 12819259559) (lf 12819259559)) (node (lf 123709085556881) (lf 134705744666728) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 6125039685380314759180) (lf 811059) (lf 811059))) (node (node (lf 2214764557) (lf 918839882200645643) (lf 2214764557) (lf 2214764557)) (node (lf 106115557171361) (lf 1144024264971190324) (lf 106115557171361) (lf 106115557171361)) (node (lf 122610245066955) (lf 1103489671851704356) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248821441) (lf 7674584206371291693076) (lf 17248821441) (lf 17248821441))) (node (node (lf 125355869642884) (lf 1116987273641295896) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217785703672605851654) (lf 9371972912422530613306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564843680) (lf 5903588682303826657288) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178801) (lf 792718202718519322) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3359079) (lf 7453250308979743342630) (lf 73735)) (node (lf 7449468971) (lf 136347495333928) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 139651667968076) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020816129425608) (lf 7674701293364533772296) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456909) (lf 139646432772107) (lf 1044943977549987910) (lf 11879456909)) (node (lf 105015911211163) (lf 7822320301741961707564) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698569923) (lf 134699301928968) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 7453250294686092181516) (lf 2007253) (lf 2007253))) (node (node (lf 4362346527) (lf 13690830859) (lf 4362346527) (lf 4362346527)) (node (lf 5033746499) (lf 1008926169741606964) (lf 5033746499) (lf 5033746499)) (node (lf 794717) (lf 1103509463195516966) (lf 794717) (lf 794717)) (node (lf 3293449) (lf 7674638249566820237332) (lf 3293449) (lf 3293449))) (node (node (lf 57727649128487) (lf 918836583665713176) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852103) (lf 119859653066816) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930430971941) (lf 7305577260705321746440) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162431) (lf 7010501426313609642016) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13422952585) (lf 3473785) (lf 855775194571587622) (lf 13422952585)) (node (lf 26941189365801) (lf 1117002666804314152) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 9150621005030519259220) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 8781559980984648679432) (lf 7315693645) (lf 7315693645))) (node (node (lf 5704458261) (lf 105557411659787) (lf 8560199085085080240196) (lf 5704458261)) (node (lf 69823350956063) (lf 8412724198492798189612) (lf 69823350956063) (lf 69823350956063)) (node (lf 9003002017000365523092) (lf 1103509461450686476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007707) (lf 7674755338759085572108) (lf 1007707) (lf 1007707))) (node (node (lf 2617548835) (lf 15033171979) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 1144040757645852724) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393756454942) (lf 1103512762401538096) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522841) (lf 8560172037099036901396) (lf 3522841) (lf 3522841))) (node (node (lf 11745468587) (lf 13422362648) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 9371864833728054919240) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041039229092) (lf 7231844327605877866504) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162439) (lf 936849888300892192) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 1117015860944044056) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12175256455500821782538) (lf 9371972920119112007752) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 131407143526599) (lf 828753600028393480) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918828891447050372) (lf 94567328481304) (lf 7453376411968333201450) (lf 918828891447050372)) (node (lf 1466531) (lf 1035951066443415592) (lf 1466531) (lf 1466531)) (node (lf 16040845519) (lf 9371981940512506298464) (lf 16040845519) (lf 16040845519)) (node (lf 17114718383) (lf 8559955859918876213260) (lf 17114718383) (lf 17114718383))) (node (node (lf 6107160603) (lf 918836583665713163) (lf 6107160603) (lf 6107160603)) (node (lf 1441187619047604256) (lf 918839882200645684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1794139) (lf 134702523744288) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 828750302298767380) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 55528894308389) (lf 109955994943512) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311429) (lf 8412670162993851039802) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600452128) (lf 1103509465611436106) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162411) (lf 7453205266386399789082) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 7453340379872779288612) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 1008900880973791272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 119860458373196) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500738633) (lf 7453277314084833198088) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140957193) (lf 105562444922920) (lf 8560181059691454447664) (lf 1140957193)) (node (lf 104465954128038) (lf 11543150636) (lf 104465954128038) (lf 104465954128038)) (node (lf 941365585509941392) (lf 1103466580228128776) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007251) (lf 7305631306099873546252) (lf 2007251) (lf 2007251))) (node (node (lf 1279072873855795220) (lf 1008911878976176192) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 141300197695649) (lf 1026932871938015284) (lf 141300197695649) (lf 141300197695649)) (node (lf 999920078253867210) (lf 1103496268921569316) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195139) (lf 828753600833699860) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 109955995041816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512067) (lf 9372062984415078187066) (lf 13490512067) (lf 13490512067)) (node (lf 15504023779) (lf 7231754255613330292744) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 855768597501820954) (lf 3326257) (lf 3326257)))) (node (node (node (lf 22541666230281) (lf 3162479) (lf 792724799788285990) (lf 22541666230281)) (node (lf 11879702699) (lf 954865381221548072) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323589) (lf 119860995244116) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906660523) (lf 7453367386077380771848) (lf 15906660523) (lf 15906660523))) (node (node (lf 14026940553) (lf 918828887084204043) (lf 1044949475108126800) (lf 14026940553)) (node (lf 855787295844155546) (lf 8043699245025388494892) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 48933972254741) (lf 1103463281961631756) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 8560081960708442816524) (lf 2039929) (lf 2039929))) (node (node (lf 4362346513) (lf 1026937269984591883) (lf 4362346513) (lf 4362346513)) (node (lf 15235326147) (lf 1117012562409111604) (lf 15235326147) (lf 15235326147)) (node (lf 15101305051) (lf 1103492970789290026) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 882806691967041556) (lf 3244301) (lf 3244301))) (node (node (lf 57727112224777) (lf 12482723864) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964745) (lf 8486511185782886891584) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076773038304280612) (lf 8559955857719852957704) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309887) (lf 828753601639006240) (lf 3309887) (lf 3309887)))) (node (node (node (lf 352267) (lf 3219847) (lf 882796792335859750) (lf 352267)) (node (lf 11215841098488869093392) (lf 1026932871938015272) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7449747535) (lf 9372062998708729348180) (lf 7449747535) (lf 7449747535)) (node (lf 1941709) (lf 1071931485487562760) (lf 1941709) (lf 1941709))) (node (node (lf 83418980840614172431630340) (lf 116557561364532) (lf 8560289157077627813956) (lf 83418980840614172431630340)) (node (lf 11732696719620923834398) (lf 125355869110316) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1728711) (lf 1103478675661520916) (lf 1728711) (lf 1728711)) (node (lf 1711434936395595868) (lf 1044912086343942156) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11476967587) (lf 15301640203) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 7527136375461634375738) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025195727) (lf 134704134553680) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 7674755343157132083220) (lf 3490077) (lf 3490077))) (node (node (lf 11745452195) (lf 1026932871938015256) (lf 11745452195) (lf 11745452195)) (node (lf 114912455614601) (lf 8486457146985404858440) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 720650713075810312) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 7453376406470775062560) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3211609) (lf 828759099465662500) (lf 1335435)) (node (lf 97318390292621) (lf 1144039658134208536) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 136352864600136) (lf 13758980291) (lf 13758980291)) (node (lf 1071984270166999238) (lf 7453232278088559411208) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 385031) (lf 102258473893899) (lf 1044928579018358826) (lf 385031)) (node (lf 11363716796102272647188) (lf 1117018059967332392) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12396576851988690042896) (lf 126459138850916) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007735) (lf 6272586616372495335436) (lf 1007735) (lf 1007735))) (node (node (lf 50031738740763) (lf 1008908580441292858) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421857) (lf 1035933474257109044) (lf 106115691421857) (lf 106115691421857)) (node (lf 104576584825608357357895706) (lf 1103503965234642976) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754602934462) (lf 7453205263087864905748) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 88255274378863047984037892) (lf 94561490010136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 8265123232001670463546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490641) (lf 134705073340504) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 7453223280784909303834) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 882795692824231972) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 1144008871808172072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 9150593979034708475980) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 882806691161735176) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2214731785) (lf 123151745089543) (lf 909831590682116158) (lf 2214731785)) (node (lf 34638576050203) (lf 8043618180232095678508) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728595) (lf 1103478674856214536) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 6493992581253686394892) (lf 1728691) (lf 1728691))) (node (node (lf 2214846491) (lf 1144019866924613643) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 1144026463994478644) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 999919527894007962) (lf 101166210785318) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 8560036929110215540756) (lf 3350935) (lf 3350935))) (node (node (lf 11745419427) (lf 123151745187864) (lf 11745419427) (lf 11745419427)) (node (lf 13893165251) (lf 7822338327135587500096) (lf 13893165251) (lf 13893165251)) (node (lf 1892579) (lf 5682263782215928414216) (lf 1892579) (lf 1892579)) (node (lf 3473717) (lf 891797394520850458) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 891813892429758502) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 918839882200645672) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 8486511196778003169364) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040681643) (lf 7453376393276635529224) (lf 16040681643) (lf 16040681643))) (node (node (lf 7674638256168252833928) (lf 1008900883859898412) (lf 891817185730150462) (lf 7674638256168252833928)) (node (lf 12685107373) (lf 8043735273822407524396) (lf 12685107373) (lf 12685107373)) (node (lf 102762974726246480931749908) (lf 1103475376589717516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988130267224) (lf 101164465717260) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 87046201075363972919787536) (lf 1008926169741606923) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235375299) (lf 15033172020) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 101166881923120) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 101165002588180) (lf 3244303) (lf 3244303))) (node (node (lf 10920940892388331929608) (lf 1008911876090232856) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 44535120437257) (lf 125357211287616) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474425541) (lf 6125012661583527231496) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506497) (lf 7674593220167616217120) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1400971) (lf 3441021) (lf 7674755353052736733222) (lf 1400971)) (node (lf 106114751766673) (lf 981901273039798312) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989319) (lf 9150593986731289870426) (lf 6375989319) (lf 6375989319)) (node (lf 15906480301) (lf 6051198665889813790732) (lf 15906480301) (lf 15906480301))) (node (node (lf 14228299908) (lf 125351036878859) (lf 8560226107782356140102) (lf 14228299908)) (node (lf 12953575599) (lf 9371981911925203976236) (lf 12953575599) (lf 12953575599)) (node (lf 66526963769429) (lf 1103489670777962516) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105533) (lf 6272586620770541846548) (lf 2105533) (lf 2105533))) (node (node (lf 12013854883) (lf 15435874315) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 9371810782835944980538) (lf 125907571876035) (lf 125907571876035)) (node (lf 140202833862863) (lf 134706147819630) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 8191291198819703324692) (lf 3277089) (lf 3277089))) (node (node (lf 1417261) (lf 1008922871206674456) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 8265123239698251857992) (lf 128106595131529) (lf 128106595131529)) (node (lf 61029808365607) (lf 6493992579054663139336) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 8191264183819008819232) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1089541) (lf 3391835) (lf 7453277329477995986980) (lf 1089541)) (node (lf 103915728511141) (lf 17046683672) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 8265096220299510841420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071983720075411622) (lf 8781397851398063046664) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187979) (lf 119852807421963) (lf 101166881636400) (lf 1187979)) (node (lf 1515699) (lf 1144050653250650152) (lf 1515699) (lf 1515699)) (node (lf 123709085573325) (lf 136354877866086) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007715) (lf 7453178237092054122508) (lf 1007715) (lf 1007715))) (node (node (lf 2214813717) (lf 12482723851) (lf 2214813717) (lf 2214813717)) (node (lf 106115691323553) (lf 954873077803057204) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610379350171) (lf 1103478676735262756) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067233) (lf 6125057704176870785044) (lf 17249067233) (lf 17249067233))) (node (node (lf 125355869642914) (lf 954857684640038936) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 9371927876426256826426) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942032) (lf 1103509466953613406) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440941) (lf 747682206444732442) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 936838888352776228) (lf 13221601413)) (node (lf 4228259887) (lf 116553870114856) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082885) (lf 9371972922318135263308) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899593) (lf 101164197281800) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436088337) (lf 327687) (lf 107764488273988) (lf 5436088337)) (node (lf 11585104751532957843482) (lf 7527136367765052981292) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14698586323) (lf 1103489669972656136) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 828753600296828940) (lf 958549) (lf 958549))) (node (node (lf 6375596059) (lf 954875280517398604) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1035944469373550644) (lf 1597507) (lf 1597507)) (node (lf 6241869901) (lf 1103490771497566246) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 765693306419363860) (lf 3178761) (lf 3178761))) (node (node (lf 26940786663461) (lf 136347495333912) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453701) (lf 116561118134336) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859747) (lf 6493920521460625080328) (lf 1859747) (lf 1859747)) (node (lf 3391803) (lf 1044919782925336602) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9664798852) (lf 3375481) (lf 999900283486847014) (lf 9664798852)) (node (lf 16040452263) (lf 1026926274868150312) (lf 16040452263) (lf 16040452263)) (node (lf 8707800064226900869260) (lf 125358553464916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130857723052202) (lf 8560181037701221892104) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3556941843) (lf 11543863340) (lf 1044939574134636606) (lf 3556941843)) (node (lf 35738356244527) (lf 9150539918246993887276) (lf 35738356244527) (lf 35738356244527)) (node (lf 121510330671253) (lf 101164466003980) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200461496) (lf 8560145011103226118156) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 15033958561) (lf 14630871130) (lf 15033958561) (lf 15033958561)) (node (lf 55531042021443) (lf 1117018059967332404) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690034767) (lf 1103496269726875696) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195157) (lf 7453340371076686266388) (lf 3195157) (lf 3195157))) (node (node (lf 10994466657705893576714) (lf 1144019866924613656) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57730333810761) (lf 139650862661696) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307766132901) (lf 6125039683181291503624) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 7453277327278972731424) (lf 3195205) (lf 3195205)))) (node (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 936839987864404006) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 14227767336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448519) (lf 136354072559706) (lf 14027448519) (lf 14027448519)) (node (lf 1648378493358686254) (lf 828743704692031500) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 48930482233365) (lf 425995) (lf 1044949469739286608) (lf 48930482233365)) (node (lf 17114325179) (lf 864793387331960884) (lf 17114325179) (lf 17114325179)) (node (lf 66526426865689) (lf 1103503964429336596) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941725) (lf 7453178241490100633620) (lf 1941725) (lf 1941725))) (node (node (lf 8338730055520019054755) (lf 16643981323) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 9150485882748046737466) (lf 117111747322053) (lf 117111747322053)) (node (lf 1144037465621479630) (lf 1103490773510832196) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211559) (lf 1071938082557329428) (lf 3211559) (lf 3211559))) (node (node (lf 24741897609229) (lf 1117009263874179096) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 8412724213885960978504) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108203214782563847118798886) (lf 7305649318299359805448) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490125) (lf 8560226086891635212320) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p40501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90c8e7528f81aa4a2a946c7e90feb21bc3fa528b80ee093c055528981a202aa943c0d125051d4e023809d0ea621b439f80570006069a942c0d102b94a0e195815aa5031204055527f813a1d4c3ab886d10ba1cfc3f58055000a0e923f3c7e710da200424d527d84a202aa3bec73f10da1df48e7527b87ae1252905d20b02ad49e60519277815209f28f8c09d0eae21743f591f0a4eb01e423e80d5015549ce010807ea4e316042b4526f81460a02936d2090f2549ae2348047068e0f2c1d35265a4ca0272934c801092d499e02383cb075549963ab920900ad1d763ae809ca4c71c242b5513b8b0e44ea930d2091009497e38482f08f9b214c3e682e8a4bb1d4c04e525b856e0bc20d3c1a7035d496602381c1004a014a92bc30904e549562c3849aa4a7214c3e651dd813a47740ab525183ee09e28efc00f013a477c3974797905e1e5a3f0c85d0fc1493e0b782328fe31f443f851fba3f60272926c03d0436492e0b7819c8eab1d5404e513b813a126c89d8752a49348ac1885247818e09e2922d2090e9d077615b81dca48701bc0ee52218d7648823c5c26906211ce639c878aa4830b8c18547bf90ea1efa91fc035229d48f601a9182a477031c914523981a20a0291bc8090fa21d4291ac04101e148ce0568280a463031c1108278a45f0944140522d80e6031c11091daa457218c3ea47358e6a2022914c22104f9489e36992258dde218443a8872a4471edc3c6c8590f191b5635d84b909fe14f436a473b8e762042910c6c90da5207e43a881e90c72194431475b8eb60272405c875101545e6360828705291e3e3c7917904d9487e1438292a43b0314556487f910221fc8d8521b890602aa2bfc48f0afd06460618190a40f1b041439206a433077c3c8c09d23be1e4290bc86d0f1d4856061805ea37b00cc8de52138142056a908c16b0bf606d2907c85d0f01483618d915aa4171dd4904c85d0e85475602481c523a9481e149919b05791ef644087bca40b1b0414991af0da547b63c891ed04dd45b601a916ca3ab008c029474d90de1d3239ed1cd04dd1c3e39e870e90771aac8ea883a8e6702743ab87330f0206ca8f9c06f009205ac8f981df24071dfc900c86f0f2147fe1f78060a3fb01248f951fb8ea621b43a551c981661e16101826e832301cc0c847378fe21cd604e87370eb91cb63be87850e5a1cd439f87ef239147e63ab809ca393472402b51f790ba1faa8fac785105e1fba8f9c16b035d47c62fd83470759452e01b914aa3df1d348f6c86f0f5147ae03c847d01551eb639a87aca39300141d34aad80e647220c8c033010d06360c78aae831306240c8818d155947a602991cb813a472c39f51e788ce02aa8ecd1d90ef94796436877ca3c721b43f351e1813a1d5c39987eb0749477e4378754a3bb472c3b951db807a021a8ecc86d0e7d1d7e437875ea3af0fbc27951d59102216a8e9c7350f094746019805e834f1e1404e87350eb5067e0cf8013034d473e0b581aca39b02743d391cb90da1d4a8e4c03b010d471e0b681bca38b1b2438691c3a2161b428e0c253227d46fe00a801b033944a601c9128a37b030c03151bb8e1a1cf643f873d10e321c4377411d80ea0472886c6c9221946e6363837f0ab213828cdd19b0f791b7e36386de82ef05dc0bc86b8a36f1b0c31e86da8dab134c40886d50e771cec43451b58a8e05342c651b3822a04ba8d8c6c9233d46be43087b390ea1eca8d6c265061546ae361872505621b7a8d4d1610039469e01e81a0a34b055418651a3901621d441851a182a20c328cfc6e50e1d1ed63da830d0e731ce43ea519d90fe466e44087b0a3330a548b1c6ef22c61ed28cbc6bb0da946563b6880d90ca203240ec81d11021da23b2c73b0ec9464e02081a0a323208c41b87c2a31f220440e518d8eda462e43287b4a31309640fa51878ab219cc1c5845a8e570dac00787dd10da1caa419c66f0aa6106422d44b590c6219441944ab8956028c25a46dd8e3a1b728c2c17102de0b428c1c0cd00bd44de1a89136a30331143118c40a2ff2ea43158a52a2fb45f473483c91cb545f68b78e6b079a39628bdc26f0efa45e643687a6a2ef0b5c16847c790da1f1a8bac72122e70b643825171814605728b7c3df078e397a8b6c0cb00c145ae1dd86050d7145a6053801ca2cf1af42ea91658dde20fc8b1c86510ed45860b881730d71457e57c915d85ae2eaa8adc0cb02b5456624780aaa2af155c230515588d212628a9c5610b1d4546065815ca29f032c02f482790da209a8a6c55708c9452e1fc80628dc71b0c37151498d861b7a8a3c599228b12042595143819a018a8a0c3f700c544fe068832b050144f624a87e7227721b4400513984aa1a5289bc079090a107a89ac59d0b361c122cbc5970b261c12899c15b02ba1c9c2ca8704a24f01e41a59126a26311fc1f3912f86920eea892c47f224944b62cc84810afd44ae23f83ef077544a606783f500c1449e21f847d083d44961f784b2a2471bbc185887310ea1f4a890c5130dde20744408870a23f05d40fa511d8d761b4c2e7911b90c220f643a883ca2331bbc3d0885910f1445e3578677222b155c38251138a761452888c4a1095202aa887c6bb0d921b9430d861f0c4219e4886c6d30e1a442e42f9109910221fa883c6bb0c6a140436b510589820072368c6bb0da1) (ReplayFast.packedGroup 6 0x38060b5823d1a9e1e4c3ca920f24a606b40df81c51c024afc7224e01838a06fc973830722b6380491a92dca2fb483c9484d4f83c6077c15b81fb1db51d0e3e692150e86428c7d290851c5e091415b816b03c61e4c90781ad0382407c01e8d4f1fbe047c0788f449a9f38bc842816b214609147d282b703c61e4c90781ad0382407c01e92c88e8748543e687431f4238946a78fdd023e3cec96b81c5047a47140d6816722f9471605c91d30e8e49648bed1c52021353e6a7917d02ce404401e92c688ab12cc22a84aea2fb353c9038f3b038a08f40d691d30e8e4b548be520780764b2a8bec0b9038a353c029801f25951d0e3e6823d242a05ac8be87431c8a3fac0e2877d25223d7c3bf920103be07e48e2902e8e8705ac11e8743038a37ac6ed830923f70adc97391f383c6476e90087c88e8705ac11e92910efe48040f181df056e07e46ed8f8f1f2e1d0c77f91c5807a03c28bec16b047a45f472281c525221dfc8e992010e8e077c0fb921d1ebe4b8c966517da2fa06fc0e28e01198600f4965517d82d608f4948877f23a648043a381e303be0adc0fb8ddb243a3bfc966916f82023eea826d1f5074d1f367ce9065208e413415b82450f9a3b0496d81fb016607843ca920124a61ea4973830706123f548ad8e17246a402c0e5826e8f9b3e74832813d208e091415b904d00e61f347ea830905d2047c3e48f31240200ec0f181e102ca05a40fb801d2016476c04780c922dd1f367ce813d056e0314122815b23b60c1c3e687948f1f08ec3c7516f802a4aea889c06b23f5069e02481a68e670124399470f8dca1c3a39bc4710e6d1cb6025872c8f0301243c041dd80de0772886c0bb24f52206236925490fb08fc92b441180e2104243dc47b24c521e6025921090eb1b9488648738c4245f2437c0d102c121b6035927290cb090c8f9485d8dd2481a42cc0410339215e37291c490ab0f848b74057808e015a029c04700a50166023805880ab011c02a405b808e016a28dc6e70a35145e37385168a271b9c28945d18d7a17422e9c6bd0ba506b602481ac80ff01ac03f41df80de077a1d4c04b07510e9e02583a6881b01c420643a580960e921d6c04b07590eae02583aa836301240d841b5809206d20d7c049035d06ce02481b2881701c4205440f80e2103a14bc6c1052d0a56360829485331b0414c44d58d7e135226cc6bf09b1135e35f84d689a71afc26942938d820a4a0f1c06f03c51b4e35d86d28e171b9438542bb8dd20aea28cc6e70a311456373851490a71b9c88942c18dd20b0215fc6e9057d0af637482bc8daf1aec36b44d18d7e1342386c6e50e19078603781e08bab1af42ea45cd8d7a17322e7c6bd0b9d1d8e4328762907f219441f484f90ea21ca3fdc8750ff51e7643a879c8ed721d43b5400f90ba003a40cc85d10311de642e8778906f21b492e47f390da213a3edc86d0fe51f663ed87d88f8b1f6c3e247bb8fb61eea3d2c7db0f491dc63ed87708ecf1f6c3b34835906e20d2411c8371045204641b88108fff20dc3ff476f906e1dba425c85910951ff642c87fc9083216442046ab91021aaa423c881108d1f463e88856909b1f4442648098fa220223f2c7d10fc920be41788548ef720bc3bd482d90a620b240dc85310351dde42987768e5f21bc39747df90de1f7a377c87d0ddd21de43d86ee90e721cc377485b90f21bba398c8770ddd1aae42d86aa801f1cc4007472f8e5e003a973c2b7027a0914174529180924a4290fc6c1243d462603b91888dbb1b0c36e5125819e44928a3c0d3228d107e03c841e811f01cc047408b80e6022a2f3c6c50bcd07d603b81f4a23f01dc88f46db8d861b6a271c6c709c502260398088810f01cc043408d80e602322f2c6c50bc917b636285ec8bd31b142f445eb8d8a17aa274c6c709d1139636384e489c31b1c27044e78d8e139a370c6c30dc1046e03a811a823301d408c5143806e450a8a5c0cf22954b9638f87048f1f1e3c0ef51d58206436a3bec1c5017a08f402480fd0efa4752971c10121b54b866f592df824236ca96ecdc9024636ca96dcec102463cc296cc5bd00394b5e0819092a5ab040484952d38f6e1e8642c87a0a5a3040c7dd4743838a02e411f80fd23aa1d0c42e87ab24ad4b3e0819078a59b02e48ea445588aa44d2965c0c500e60224043815b258e19dc16c822ea59303140398089010e05740ad86770e4e155c16c87050d5a1982963c0c500e60224043815d02b619dc114872722294b169628121023e3a1a962ceb102463c5a961c23f017a0c2413652c183f607e475d52bfa54640ba95ec67708b54aee00d81a5230e03e28edc06f00e6078c0f0816903ee476c80552b9807603c295bc4c30a694ad606984ae8f9f20bc3e751cf8dea1c0c19a4781849204f415b91cf05e21e0442e87ca867742740e28e3a86670cec37b83328ff31f443fc52b3846a4ac606382808eb305b40d1409d813a1d64429882d0acd474606691d08f231e440f15183806e460a957c03700c54ab6245861ea55703140ad52a9806a017a953c75901394a96019914ea54700dc8a752a187d613ca94fc3f100c54a7606a847f01554a6e06a9280a3f747ec03f5299891a13ca90ac03324291fae12a82808eaf02743ab885d0fd6499a94bd1e30e7d1cde02380710e6e49aa94ac26124354a4e21084aea523)) (q (ReplayFast.packedGroup 6 0x479c81c8f5f0076022c98d902f10b205cc991c66f0cc14c6e97a9258a073008c97f5033848605ac0378049056e078c3c99201245a4824907875524b2014c02d91fd08ce009c1de83a30bde40cc8979038a3cf07dc110901f205d4196118906523ce4c6c6ed53218d1a1c4a98dc0cd04a60a0418c8fa8a3cf479c06692e8a3cf479c98c8e3aa3cf479c2ce82a323fd4bc69788ff4a5c316c42f251ff82423f928f3d1d125f541961189065019a031c06892e11bb5419611890651bb6479c7c791d11d3e049c9548efea3cf456c1958fa8a0cb1154832907900f6048496292a91bd541ee12a827ca0f3090c0b5812320f241ec91f8f5ea0f7090c0b582b703c61e549298f3122b541e67229077856e078c3ca92531e62056a832c455048605ac037804920ca41dc83e907b1c8a36cc15b9078a0f7485483d5077a0ca1154121816b00de012483b8e451b660adc09e907980e6078c90091e70ea941de22a824302d601bc0248231242a3b6c15b813d03c648043aa846722b602ac44c8329059d419622a823104aa41dc8328db3238241e2832d07d04aa090c0b5806f0092419498d8edb1dda4b1415b803503c648043aa847923fe3b8a832c255048605ac024931b20ca3b9a98dc25503224706113865ea0fb04f409b8feaa0f74aa496250798322021c6f5803b023e372283bc23102b609d41958ed3032238ea832c06f1db63bb415b813d08de1e42823c25324713e76068859c9d83091c8fc44559f3a1154760823102423f54068928320b1402e2cc81609e630c1c973486f8e421c522cec2530b2f0c7c14044558462031c82c93190462031c7ce84551faa047c798803b010e089c11281f725b6385c05b8137245a402c012904702d201cc023806d20ca09140ee8793240248243aa805508ce0ef405584671a82095483e846f08f641dc83d85970965115696d8e17046241648238f9d1a820cac2ce9077017611548e0906488ab48b48058169048a0adc0f18793241211522cec0c710de0a0c2ce859b044a089c3824455a45a402c012805508aa41e483b53178ab21c1222ac3bd018e35041958281050602a41128454a5b73e7498b92db26363f5298fc25304464c4a98ec28d05a14c6e0908ec0a6330c6498c52dba47e4b6a98cc25305014c5e8e88230a62b094c94d53138d2a4c462db8660a37312f48dc509d8b1212527efc341074908c67ef823121394c3e2f783ba84633f7c1189088a61b0d3c1cc530b835e00341d35309891e4c22964c2a90d71456611e85f30cfd432e13091589a9f16c4330433ba3ea0eaa118cfdf1f520cec090823086773f7c7d48fdf1da608c46a78fdf242a38ec19d877d8206432a19dc77d038a02f411e92c9038a05ac01d833aa593032486492c921951df63be8f52a6131c443c75307850e0aea849cf3b01fe424a982c55909c54c0e00d81a2a6031f4c18552ffa5ea014a976d1e5252112b623f84ac88ab031422a44538192114c044431d863a1c12964c3e125914b761a48394a4d320dc3ae873f0fe249a2964c05b257e1cfa934c057000a0e92906c1af238b1e1c3f883a89d9720dc934478f84c21a5219dd2c9017a3b2a138d1d3035908c66a78271046206fc3c791c5038a483491f82a30675483690692cb9da6048c7a9520da41a4b723c7c1c525964bb4952833a84631e3c1188d4f04e202e40b582a31da607ec76552fd80a6008476952bf82d64afa97dc2a31da51e3e3c7827105463f926b6cff508de11b47fd87111fed1e3e11880b91a9e05ac0378271018a35b497692f9243a07dc0ad83070f1d4be67a9810121954bde8b081a4a5eb476494852cda412015a903c48d225d1ea605c83e10f5135b6976816b047635b490392cd1ea54bb6062831b02b54b3696692c18e7e4afe8f281ac8463353c0b5823b25da4afc11880b31b6605ac11d92a325824972979c03700bd4bc62358feea5df45f43c952ed84e24bae90a92e9854638ea96ac341074d4b2e90a8deaa59307dc04352c7a26a058a95fd2bf1d6108c60b5823b046236cc95fc1fb24b908c69518230a4bb077c92e8792a577098493dc48d015508c60b592c11d9508b61188701045949ce0ce81730cc149b61a483e90731498e3378704a4bb483c0d64ecb84763b2a908d1650ba547b62f0819ea1470324228808aa0f30f8483c508586920e6280fc169004a077c93680529fbf0a8c1384fad8ce208ca7d2c06f03f205a43c74f45847605a4765d1ed03bd38be3778e018fb20c326a7c271054641621a7c34f069a1ae2115c03d0456116404547cd827e20da3d4c46f092d1e1638e91488e871c7c2ba871284e31f343a182711f4a4214765878502423f7a3c2d0a302d6048c7a28245056e078c3c9920f035a48fc71781c1246a407a138c7430f0a09c47638fdd02423e82138c7850f9a08f43a1816b1a9e48043d48e011f5a3e3c74f8309016207ec1384e018f9a05ac11e87431a9e1e4c90781ad037e1e5492987851c02484492bc1211fd548469738309238b4b1491a8fc89c033ac476d830925cd353e0ef8d4f03f63a7a3c2c7cd1c021e140df81c520224a8c71247858f9a38047d087431d8e48448e280b323ca1e9c11e8784a4ab1ffc43b5211847a06b40b391c5a022048c91a8f3a9c031f3411e874302d6380474f81fb03be1e4c90781ad037e07147cb92a31bb5) (q (ReplayFast.packedGroup 6 0x1df23cac24302d648f46f58153054647ec722477d8122399475d877d25a23e3a3becebb1cca02443be8231012208ac7328ebb1e2e3cec3ca4f3181aa09f270bc02500ad1e5670b810321b6090c0b582b703c61e54929814b25cd385e83e80d5048605ac0248feb1fee024c70b847b1e613cee75d8231012208ac7328f3b1e2d3d7e2df92d89e7741f4121816b009213c479d810321b643cc0498e1708f243f412a8aac9e7741f406a824302d601247f58fef0126385c23c8f318fd63fea78bcf170efb0a8c3be8fe48c1f183c35c4f17a0fa05ac0248f311e76090c0b58049056e024c0f1879524a64b9c0a58f169e6341f42788f3101263cee8ea8fea9e634bc408190fb08d643ca78bcff508da3fda771c25501553aee1188fb1046208ac6b6824302d60c7c1958e17216d3ac6068921d0076089c04480fb0ab21b1c1944e67a5c63d7a732c22b04621e447588deb1c76376c73280d51cce4c647224e679cca090c09b816b00920adc04981e30f261e54907925325be05ac1218e6708ce035403980aa9ccf095473381b50cf60bc2732ce3b1cc639941518e449ccb04dc0b58049012611b42358e6509e2395a758c231247a3ac47c78eff23a2049c74f4eb1a42a4b123c8c23101a208ac121816b0f2248fc6ed815b063e391470bc2b723e63cc2432c5750b3d1e4611892871c7608c49438fa904624a1c90a92ca8457024496d8e1704564b3c7ea422b845641621d1c7f1074908ae9438230812701bc12282b70f210246118822b015a02440498e25016e0e8c7ee4455a3b206ba1d1d2832111024e048822b0462024c7ee80b123a23b1a049c0910456025404980ad08aa08c49528ec7016a424443283a322da460c89483bd07de0fe4808908b211e42540b385f5068241340d74865a546404403381c307f242521d1c0911f424a941d14091845602b41188865016e02447c792831f5102461158865015e02dc04980ad08aa08c40488eb120663aec97d8eda9d7705ac15b81e30f26483c94881c1246a3aea048d2b901210e860b5921d03ee4972048c22b10ca08c404880bb016e0e847fa8fe50b3b094c18c8aac874302b42ce4331869e0e52048c22b10ca02ec05b845502d60244049804904620cc47f58f171fea0adc06c802303c61e4c904920f001e48b419f8fc9038201648fe83bd074217bc7cb8fee8663219422a822b015a08c419881c11dc50cc611588650176024404980ad08aa08c479d8ff91ea603640118fbd216d0ca619883290e093ef60b58049056e078c3c99209241e003c02c91fd067e0ef41d085ef1f2e43027dac16b1dd70adc7754f9788fe0eea79dd28321912196115845504623cec6ed80ad23a23a7c05a80b11f723e3c95180671f2e0fbc1fc81ff1f6a3ef42fa81c310c93cee115823120523cea817c4bd09c140a697592e9205240bc76980b11fc940be18f915aa0530c6412992329e7708ac79d9029205e407c6d980b11bd540be8148f3b08aa08ac04980ad0462407c6f580bf1cc605ac72282b703c61e5492992e7060e2ab41418255238140a679d823104563fe491f8e3aa03f02b49544f3b88aa08ac0568f3b04613fe605692829e773cec6e4d2c523a2372279dd07925063b4c9528e3a9dd74bbc0f14dc99b92047c6f54ee78972144a6b6c0d102b508ae1159089045608c47d08d6d1d8e04849438fdc9adb3e8406392831fba047c95c8f3a8b2f048c0908f3b247e3f7219dc33b03610e8e79d81231d8d08ae22a823102d6090c832822b04a60e8c2cb8e9f00423ea418c8aad205e015439f92171dcd2ab606a82808b2f0e8c129859703823e5c7d483192461165e1d18fa9018e094c18c92311f2e094c1219251203d0e8e12983a3026e0a8c7f280d10b2d0e8e121816b00920e8c55681c1039235b47698eeb01a247fa776c3e907753bae1298281063e47fa6b6cd6d0632094c037875b0f2e3b9e77581de9adb4c6406a80a306323b9c0908d6c9dd707dc13d4d6d81aa034405182531ff23fd46b6846f08d63fec7f786090d293b9e1298ebb1dce09ec237846d1dda3bac388931e9dc311b441b4aad87460a8c12192bf0e7e4bf21d1c253074607049588319245a40a21d1c24307461cfc0b5921703be07dc7708aad20723d4a556c0c715593b861d1873f048605ac90b81df03ee031c129831904f10e8e063825324b24ac418c9229205108ae83283a3046211541158fb11dc140be7dc83e11f753b8677081c11f2e48d47c78e9f024e3bfa7d8d2871f513b867708e9e845708ac0e0922d1f2d08ae97a80c724b2014c7cb801f004e08847d8822b24e53c96192870490b31c7c2ba87168747419422a823110b2031c06883a324ae3b6a1d1d07d048605ac15b81e3074607048f34859a0ca115442c81c104623c9483b902f1db6048c91a8f5ea0ef08c422a906510b20704792907723cf4b1491a8ebb02423f2283bc455048605ac83b5033a5064b2a792cee3245a40a47e48d2b023e3c9401d8087011203cc11382250ab21c14196828104aa197a771d22d250640a242cd06508aa08c442c813d1dc604f483e824323ce487481c8f5e90b31154832824302d621641d181e3056e3b8e76d8ee180424bfa1d1c24300de01243c992012412483c3aa805300b647f4233802700420ef41d185ef1dc244bc77148598462115483290330486) (ReplayFast.packedGroup 6 0x4f9480f93e118814f9636589790d3615542ab8c65188210b4214813109a2050c27d85a1222230429f1c6870e854f8625385a51e2e455a80fc42d203e04c29efc159094e16929eec0d30b454f6615a85750a9e4f629edc2b50a72183c9eb857527b30464814460f8aea1d0c42c871f0b3e0aa425e86c709e613843079130a7af15042a58c4ea5c70b5497153d5a7aa039407689f8a7ab26e40738b3ca7a706f400b80aaa7a3218441e85cca79f207409853cd85aa1c129e5c6cb0da14f2625e86b8a2e71c9c8b953c7806a01929e2c6450db54f0e3538296a7831a6c34e937ea77f0be49b953bd8d921b429ddc41908c54e9e2d793a6a4bb179c2f2804524b94ee62d881e70cb94ede29d85610a254ed61bb838900394ece334818b04d208429d8c03f011d458e3609162a75f1c9436d53ad8b5e4eae1da861aa7531cc48c5829288ab115402b53a78c7617929d2c18b0ba94e8e39286dea7430d1c8ef539f894616a29c9c07900ee08ac0398019002219bc9c9539d902213429cdc6950cc54e6633c870ca72f3c3c77c81211cfd3aa62a78ea8a72b21843d99178a727118c23084a307314e4614a938f8f7621ac8cb538d80e601dc119822d0cea4da29c5c5cf271321043db53879e0e048473b53858a9e05728b1d163243d4e0e43088f98f66487a45dc8f9030e064c45d48f99156062c47c4ea980f201d42b885329d2f01dc74b8ea90242048c7854ea99d2e01cc03b8e7b023e3aa29c0c4f926f312e4269489d80f201d42a89378912b4e0444a80ed11394e0607380e511dd4dfe269937d852a4dee3dd8812a6f312fc29a53778022005c0ce53758042014a9b9c7210e2d4dc6140822c8c07180c35c4f8785b201cc0088077002e45d473382349def216c42085cc9d2f01cc03b80751d2e3e1c0938ef6a6df08cc9b6c0a5013e0a029b5c5af0d714da6008801703453d86374884e9dbb3d840918edc9f571eec7d553678aea168a9b2c28723314d8e2b08514a6c3008402a924510d94d7e39d84d29d43049c08f8ea0a0fb41f4398535da4b213427d5c86b0da53ad60918eb49daf3d5c7d581231dad4d6e12b817503794d6612891c6a6af1b043d9884f04120a629aac17b02fa1ae29a9c06f04761d6a776c3491dd94d462fd83aaa69f0744830534d849205048fc408b818e085c045534b858e04629a4d0bf07ae43329a3c24f04f94d1623f84aea687093c109934182de07d299fc62f18214cf63148623181521fe43f885ea6770ebc00e533984b202ac03a82d0a66f109c2118e829bb7376c1d25335891a1c4a999c0d3018a3a22998c04101ed4cbe9308496a65b20d443b425980ee0964055532b8cde1972994c3db099e1422993c72f0e814c963e9830ca63f01142f081a2a637011400e52ff82d207fc92152fd8e3e1c4a97dc5b90d714be613b82d90cee020c11952f5847605a40fc81dea5e311e42f883a6a5d702a405181bd0026018a1cec48507394ba616391888507031c045427b8506028413d52e7a3161f52971c2f3051a0b2a96fcb6925b729143188b5ca5b316b42e752d78b1a20d444352d18e4a1c12967c55509c14b2e31f86daa58b138435985e4a57f12fc2705283819212c21cec35107750e4e1c9801507394a0601f844724bb0d2c1ca5259902221da92bc5610a761632928c551097e138a919c6a70b9948c6405883d0b9a1a9426852298a920d9c21e51ff897e139a8fdc2e3057d45be2a986c90b621064297916f0cb547ce1c584e6a3cf0e148eac4bd09c947461c284e8a3831c9c2cf516f8cf21574385516d8d66179c2f28045069a0e528a0c55521fb12f427150fb871617aa879c4190741436e3e090d9a31645e2860c1ed22ed42de2ae8530a12b16c432d50938aa6106429750918ede21da847c5b50039422e2b08516a113208483ec80d09a541e63649196a0ef09641825039a0720a52832c5b50b6600727d4c5471f5140e634e9196a06712fc2975029898614c280fc1430b45402e16b87049f1f14f47c74ffba4560c327fcc0ed02653fde16e830c9feb1ef43b44fef83da19727f5c6ef0d2e465a7eec871050e1ef41604fbda44a1b427dcc1ed05953ed614382c09f6348948cb4fa980da01ac7d0c15102613e3e25c85189e8b01243f791f723a647e400481ae9e7701c423a88369e2f01cc06280aa9dff154c29a4eeb807e022276dc0d320153b1e1d3929700ad3aee06992809d6308fc18482e89ccf1b140d14e65804e02e40e883dd00ad39162db865a9c7702cc215802b00fd389601383c5074e376e94b80549b93153c08d4d4f806602222bcc5790f2b130c29747918cee118a2d3c529023516862d386f50b411df60668597807245021d0c4c30a9e15b42974231816a00ac218807e845719b46a7422783f23d12048c2310122089c1158e2507424b5c7ee43a1a50e4222115c22b1fba48f4849422b9f424a942cb8ec6844f0244118822b0efa1e4402780b7017602bc1138ff51fca3e3c1d0859d1fd50e861218fb4844f1e541d08dc91da63ac490e803b044e08940af80fb0d8e44d26e4d2f90743372474f83a122de3bfa6e4c24302d637241d082a31dd63b6a1d0c2430741372612182a31f6a399a3cad0c91f72090c1518fb521b11e463be82310f221e546ed8f8f0162474474f47958f221df41158091046237243ca8e3b203e)))) (q (q (ReplayFast.packedGroup 6 0x4f229a8c47926a14cfe311933ea77303549a2539384a64a229b3c71f26cd422e29d908a83bb09140ee4881817e220243ec0bd10f9104623a841090f7050443d4879848e21e243ac6bb10e9454e29d9152a53f0114a5251a788d2526a88fc0c72919425612a913ea02b19c49dc50118aae4e4a7cac0cd253d21b6057886c9a5b1c84a634ce58cda4252303c6072921336638e86da929b1c8c8a444538076114a3d1c71d0e291e6e12b911e8ca323fc360866500e201ac03786710cda23744b78193041e1e94328879b19ca1bba3cdc6510cda25bc47f94cd00e201bc33888dd032610843cd9011007a023a3cdc6510cda25bc47f806b00e21994037867111ba064c107879b0f7a536c48f87a50d8207cc8d38d2d0ddd1946336896f11fe01ac332806f0ce223740c9820f0f4a1b0432887a319b21bba3d1c6510cda25bc47f806b00e21994037867111ba064c107879b0f7a536c48f918f0e0201b43d1855d0a2e25742958f95230a469a3d1c07100d61994a66806f11ba083c3d187ff087612443b7842129b22534036806b00de023c098803d0b0e4052a6fc6f30e2553762fd872ca9b701b40378fb4a9b31bfc379859ea9af123ca6ac25b0155534e37286e712c153460c9820e929b533437f866500e201ac03786710cda23544b18193041e1e7c3cd87a32316463c3ff843d06b60d9c4a694d109ce036c14c54d180da01c425b84bf0a32255aa67c8630da553363378946a9970a3415754c985ea1c52a63c2f90e295316313818b0cd24b62a61c627031619a493fc1d525b220f43c440ef899e03ba6edd27f0002002c6ed54c185a605dca5fc4c3023552f600583a49d8f3b1c0d854bb8b6219b42f354b986820ea2a5bc0c901191cb6763872ca7cf05ac9f354b5898615ec2794faf8af640a276ec71f0e2d3ad676e8fae9d473a8c75a8f92a967155427154b18a8227d2a57ca1313e20d9c4fe54ad81aa03442d05459879651ca99ec5af0c2d21ce99e8872a89f03341404855a67a39ac42a8e6ca67b5164a274c09981a4cf460454ab8186432aa54c3e10b12126a6a7c0c31a9d529e38186ff03d608d2a52c2130bc206860b781a0a94712fc29854a1816a11bc88951b38a8246caa4fc6b9069e52762dd801ca3871b248e1870aa9370d0c211840aa93318249f8546f8a5a0472804d009038a51baa4bc66f0b7a105c32d5385a70a046aa4ac01501e1524e0f6822ea9231ab4359948f82ee09440de548d842e00fc043548b87a610c401580b508d60d04a0187e923ee1f7c402836b09f21252a44c34108d608c43a79487a3ee0e92a42c15d22e6056aa41c6670b994f4636585ad27a21b4a9ffc5fb27fd1de63a78779032d52062ac84e6a8ff14f425c84d0a8ef14f425c9476a8fb1c2c8859196a8f7036c8a0532da65a1642a3cc52b02354d4e921879726a551de40584d09d47049c08f8ea2a8eb10fc8939251072951cea3983d707ba43daa39d0e107c64392a38c3dd1afd51be0e0901ca8db086c043546b8d66139aa26c55909d13c961e4944c9ba3080c03f47359b7a17ec6e844d590161352196c32d1e49126639a8498a8d3059c0d6473b8e761b5aa33c7bb053142e68a084b29c6f38dc71c83db217138de1e783c11c6d519636991af0529518e1e683d91c9951861e590cca8bf0f84861545da8ba438c1f290e4a8bb0f6c1ee90f8a8b70f141e883cf21d951661e783cb07a243fa7cfc16b034d3b0e7cf81211d8547f612191fca8af080c39e54559cbe0f0472a4325864a2ab2731c4bd259d36d6731842b1b694de629e9378a71f4e3c8bc54538ab240baa28c69d0529513ea2783e107c643e2a27d0f507ca43daa26c3c31ca1512e2d785e69c6b38d470e54498c9619242d785ea9f1b1ecc14c4eaf8ab243f274ece9d1f1a048c7574e9d824e047c74e51f3897a15648f954478d921c2aa22c4190cb5510e17191b0a8830d1c205543f90c250f63d98292a877063c90f5395a72a1b5a6d2cda5287336e46d181211b6d36966d28da70246374a6d2c127023e3692a1bc7b522f150d62a1858c9d8f00340018ec6a867009c02a943186da50be3ef8740a74b19a49d2542d8e7e478c1d2542b8cea45d2a14c6750e09509e0748dcc9c4b0d0471254258e8a206c2855009a012072c8255423837e07047195421a7120a4aa0fc7df06d550762db861aa8371f644444e35837e38d2a0cc7b30529505e0e38df6a82b3d2c6df81c91e59504e9bd9178a82307140e09016a81f16bc30d540d8bf638b2a05c7450fda0f2c1d2800500a9502632b86590c2d3ac609c8eb08e5b1cb40d75407851a501616b82cca8070d041e083a4a803059c9ffc24b035d4ff605784730a220d0c215840b0fee1fe490487e10ea2015c1b6818b00fd026e1d3809b035d4b3624a92cd10094fee00a801900364fe688284e4a7ef11a4211840b06d64fd63f087f6a7e745a41dd53f1891a0eea9f7c44727db0d2c20f53eb848202cc8fc45298a52047292fc141049a497a9f4c4c506ae1ae29f3c2430369104e2a984130af14f961c880410bd54f667fd86d692f31b2c3a1897927b64f629f0c6530d714f6e17f8858a7b31a1c5d4501fa222167a4bcc8590e86098436593e312f21a3405593d918fa4f6c16e85750e3e1a7434d86970d76045415e87c10f861f14406876f10461bbc28c8665080e) (q (ReplayFast.packedGroup 6 0x162e248855d0b15590e0749380ac830ed4201559f89fe567ab1fc5af0bd158f61da8616ac771454b1cc55d0e2d58de0aa8310901f13d41b0849309a210e43fe880eac6b12e4429563385e6532ab18c01300360e52b17c4ed0d714dae362936aa6c712e49b14c05980a27a2b16ca910c6a300ab15d47f1699301627c84fd180958a662e850117e952963658b6696b309a41854b2198ee12e462d4a0f941e2c945ac84f51685283e50794a50a022c7a507cb2109f62cea4f4ca0f13d213d44ff55058a865412b13d6190595589624384892be5588e5228635164558863158b62ac3f1aeca54561d859a0b3c03b9618ac3701d403b82ceac330a4400e56178b6a05fa8ccc6c12331585617a8336ac270b7438b4feb90d63faab08c463019212cab07c6f30e29583616586550d71582e36282910b6a1ae2b04c69b0a31581e8dc84b2a65b140c99654c7a98e1452a97c4b70d5254bab02c18705255476339951caa5f54bc2735603a2c20672b00c28d05fe0b32affc28d05fe0b2aad2c6e72b4957f642795fb8fa60c42afcc1512bca04d2afbc20305314afe2a892beabeb0e2c27055f38e3a1c4aaf8c4bd09e533fe67f86970d464e42af7c38b28a557b6910943da23a2184353943ca8431a74a1055eb90e61b5aaf4c0db21f9579e0a6812eabcb1b043b6877123161bbc3518294abc74e2496c54e58a8e5392af0c193031e28baaefd18b278557762dd86b8abb7064c0c78a34abb3151c2a08c76abab1accaea4b478a8e15045a34cff8d7633fa63ccc790a7615146184fb18d763ec263ccc390a7e31e2aebc4930b1557560dc861e9f7b1aec7de550b82a2542aae9c3df07b20f3487055d18d6a0b2aaa1c28d279133feaa187310d3a33faae7d197030221caae6c1e90469310e36486cb1885572e0c38a8ca7174e2c14c55c9851a0bf416555c78a9a151c61b55c38a8e570aae2c0db24a1570e2a68c32ab83151c2a68b2cab7f153459755bd8aa212fcaddc0450082139aadcc6c3051a1ae2625c5410a8e312aadbc28d05a556d6334884ea73b4e74421559b8e06566a513c193031e289aad9c53d0a9230b2ad8c53d0a922caaad7c82f0fdd56b607484d2ab571eecad055a989ea0d94268483f907e1f52ad3c0450731569625c935cab470d9c91855a18d3a0a4aacfc0e92a3556763f49402ab37046c168556b8a9655aaaccc0e71381565e3568616a7531b049d45595830e29eaac9c86101ca3e32ac8d37d09b1554eaa98842ab1f063c51b558d8a92216a423c84710bd562e1ad94e6a11f17b42f3838f211d46b616e91acab13063c5155587831628faac2d3890531560e37286c92a854cb60aa932cab031f643c5557f8faa1d8c084557d898613caabdc52d0d714d7635f935caaf34b9c14c5577aa320a5aabac07b026955ce085812eaae30ed4279556f82a2052c4db554b8d96552aa33d4670ddd55b625b84f2aad75584645556983260a62ab3c2d5051a0bcc16655658912187aab1d119041d558627b80ed2a35557e2a585470a9a307aaaec03d0111556e2a68bb6aab3054471753bd908621143dd8811277a0a5aaabc4f72a35555623e859eaa374f04a8d430f8ee21f640a882d722ee0b2c08582dd1f420c3c03d826504654ef635484d6a237520c88d93bcaaa7204426c51afa35e1b42aa8c1810525553e0c792d8aa9b01ec11b554b8c461b4aaa4c7b90f76204437786a109ad4f4633393d0aa8f0bfc38b5545a98e135aaa1c6c11f6155061fd8039080538067008888a63b046c98e553f823645daa9ed1650b9d2a4e31a8629152554ee0a8814b141154e64399196a5a30b6496855378d761af45af55358e3a1c5aa99c01501ed54c627b86d6aa5f036c14a44a5894a02aaa96c6c30e461c12924d249232d54ae17f871aaa5303b4a7b5527a3364c1aa92c6e926cb1b049b255239022210aa7bd179235e4882442d4f71109548627b84fb1805547e35984f2aa3b0e049d3551ba32e533643087b310165332a8cc6a909a5545e06984b2a87f50fc36b537385ea4dcaa79c6e529e55146427873110c2462ca2886d2aa2b054409a551381da0a6292cd25909ad21ce7c6886090ab21cc42a5511808a068aa87d2e7062154360608ecaaa170c4491586d2a6934d2471f46d581ce1b52a84c0150345541e1da94b4aa0b13dc26c52d18d864b42a81c4b50dad54067da919b243d21fe43f9196a9ff12941c18464a9fb0e3ca7dc19b0bd553e67a68f5d0e123d62a7bc863244134160768c6a99ff462c14a4cf599fe33d43848d04a9eb1aec35f8b42a9e7213c4309220a38717d48e154f185c62172a77c6e5109e21849de4c0d89ea13dc60654ed849e0a02a75c8610da127660a689d8a9d303b4a73c4d926f60a62a72c151025d538e27a94e181da054478d54d982a22f726cbc47b2225345e6cb85830b12345aa66c4d3298f1aa414a4fdd8dd23f72a55c6e50d923ec2a54d2250dad365e68a85871b2d529627a84f71649526e27b84f9137d4b3605d92cca7fb00949fe516f8cde45ba049c13d012503be01780eea92702eca5453d18c464f42a05c0bb28154fde1a193f6a7d701ac9f55491818209ca9a6c0492699496e122925a8e6f02ec39b545989225162a46c0732955517633894929ba300a46e84f2587a23c92a2dd45b28b94e0629e9380a777154c9dd53c98d8e) (ReplayFast.packedGroup 6 0x5e0e20c8efeaf03153c2b88530aaab15bcaaa852eaeff13fc2a58fb0aefb46348d9543d8aa23ebaa10d43d0d325082a1ed43d0da55dee07697798a96546abbbc469092d5dd602281a4aee703a427c80f71e915dc60dc819caedf16e41dc861aaedb101c33c81db0cbd5dae243841e95b32b644d084f7133d2b6628284ff15b1215e33c8856aed3130c8b757678d761534a7954a98d761534a545765808a3b32941c44525055d8e39186daaec3464428a575f9d7611fc279575d82ba056c2ab8328aeb713ac9aa5265808e4992bacc07700e608b4453575788ee500abaac46b28055d4e06585a8aea301dc12b80aaae9f11c41a383a482fb07d40be865a86470c8c18b8704ae9b0d041e0974b899e0daaba4c0c908fa11140448015083d5d1e2d8865cae675ccc3e954a38aa2528aba2c2dd2c715d0e05c8056ae831f841b6573f8b6e3fbab9ec5432aad5cee12482e8ae734634097519da33a45e2a0dd41b2da95cde23c816727fd5cd6203865aae671efcb98c28705795c3e282970ea38717ec8e1572f878a43aab96c7bf05795cae8b29482ae53152c26c57278dd20a1c3555327a64e015a9afd35f0da13ee616b8fb8addf3fbc0f695d09fdf19c47f7540b88d6502aa48c2412921496e09e925aac2b1c84b0a568f8aae5a3a625c54b189553f633b94fca1f719cc87d545d85ae51726e8c0b31ba14eee33793baa7730fb49dc50298a9e40a2a9bc6752ddd421e3729086a9831b04a9b445f8522530222ec45f0dfe1172b92c02d079a0d042e484cf06dd47d68fa81b2a7ff17ec82693feae470f5c0138054abf71e0c3a28053000606baafbd3572bed543ea879178a6af1bac10393572bf557de42787310fa6462cafb8310ab6b1af4ada572184ee09d4055571f8a7e1cc2307c5550c1d5c760a59194ae3700d403046938d261c52b8cc0ed22f15c5e0218394ae2b034c90d5713a3665c468c691789ff73fec369570f81ca4e428cac5410972039c269919523655c3619a970b84aa4a22b84c2fb0155585616a9614accb5994b6a570782a2151c2c65705a5c60bcc1098338ae0700e403257018cba5bfe3cd861eadfb5b8413e56fb80e601e423156d1a8b6394cb688e6cadf30a1c17187b4adef16cc1be85e4adeb3b3429a49438a7a15244a155a58a7a5692b79c0a500395bc625c84d6addf16d40cc85e6adbb410c73681c1210540a62b69028ab6356c459c853f16514c1e14396eca4ab1ba458650878dce1ba45cf50138d3a467a466c1db260d203e03a807705a110e62498543101e10e43509254911f223c453805111993b3603c96dc9d933b248438ecd03fe408a764d01303f2080c76450139d7a07ec80956ed85c60af2b75c5430b215ba62ae9028adcf027c0528278adcb0acc15756e3a2065912b70c24f04aa1972b5ac5b10bce5ad4b6fc0450bc9596635a81712cb15b761a5801ca9df1aeca77435586aa107a3dac7b505255b6e71f909f038a4172a7ac6c129e95b6612e81bcadaf122c1dd56d585c60c32b69c41d19c95b461e18e5aad9f440c35c56cd80460152a08c66b04214cb62a2932ca20344046fc9411200d5b2e0c3826904155b260c3921ead8f028418256c187920f8c71c56b58b62198492585e6a2070a3c00e50a3807e428a880d6c12d69437e88190df0e124402b62c25f03792faeb6289e10a0a2faab62c4ff09ee2792885c6c922155b0e84b90df056e3efaa3ec6c928f959562a284930b21301682e902b038238fa4f4cc0513d2595462d56c1839606fc70756b99c8242840e29060ac5315744424c1b98365ae4b1456bf972a487c5a256bd89e65aee35b82ae9fbb1b047ee4c1b983631bc27a8c94ad7313ec27b8c06ad6f0b8c15d56b5a09250447134ddb8096376ab59c04301ed5ac60518162ad4f5a9c82481c91c4d5abe2628358ad5b487c1719526ad574e0c91056a989f62d12a52c6d324425292b53c1c703a2383a442c885288d4e2e56484fd13492b1e0c9938a93372b1c27d84ff13352b1e5638507133d5a962218704aa83100caa0805ead47188c5b155ed832657b2b4dd69b15a55a863128c9ead3f18bc3188a64ad3b1b24640558983265622b4dc18b14e5219638f8864ad332be40c98b68ad2f15d4aa356958f3a083aac3d587154d59aeb358210ad27506c38656918e4646dab47c723273d127e253849f01555a3627b8c5ea84350842e7568b8d7252762dc949cad130de427356878d521452b41c0db2d055a1627b8b4090ff1b2443f568386b613a297bc04525ed5a060608496acff463cb1a567d8afa1c4ab3dc50513f94d4e11d9352acf30304120873cacef188c3188a8e841b076c1065675a6f6135ab26d64d0f6159ce1b3836517c959c6536853f150559be03c80aaab1f064cac7566d8c421b6a96bd2d7233d563eac78ab290a71a6c429551989f203a43989199101a5462387c6cd0e1d59ae3d28844acd3062c4c4566782aa57f2b32d2e70529598e38e87a3091e1c5ab30c01301ed129624e84a4acbf188466c565d8196019ab2dc03b01ed59662f280450339595e31f8cd8a217465c885870cacab140c5f9565384b621bab28c4c5075e0d62a55c6bb295556060aa95810ddd593e26286b8ac9b463c28a537d81d24df49c0532d89264cb2b25d3b50bc955461429550ac930a841655647871217a2b22c4c30d71))) (q (ReplayFast.packedGroup 6 0x236e008801700ee01d41469177034a4b8c052809f12d623ec46d8193037a22f413c94171be5245e05380a500f201dc9cd48998c422264156941c9133597c44c8980921747dc1d349098fe25f12472c6f70db5226603a80772b6e18849d7809f0022005c0d18dad124a22bc48c88ad113223944848633031e242cb48891702c605546ee48af8022005c0d1807700ea0b8c49888e91c4222ba492c011002e068c03b807512ea249446489051c43063cbf24dad8022005c0d1807700e636b47108dfb03fe5d646fd80a5013e07341408e28aeb3029404f82812eb15f966ea82b71be95b9e03b80752dcd0b3e03b807505ae0b3ab73c2d5059d597eb2f89809c4716dcbf24db1930201cc052809f002201dc00b8621275e068c6ff937100e636c403b8e2303fe5b9c45381cd1c5960f64b886271189423e339908eb07718c40c78873244160e633985e4a8d715641c5946b21f560de12980aab06b1bb4befc6312fbd60ce2a0854b17192e5e2a08547172d60c62a38541178960be16b801d03d2589ac16c07700f208aaa7dc675072253eac15c1ed05ae5174c14c235018e0222c13c2c90d7160962bd8712ad270b8cb4996d4b0474d6c303865cb0430b8cb9996d4b03f1b143638d5924da356ac0ecccb1b2a0f2c6c55803ad462d72af0c0bb0172357a0d8c167038206c25a9c4f107f92aae5218b5303162aaa981c04526060e62ae5d5e12b962b9ac00c6a705255ff636286c30c855e661f6864aab0f5e6402a4d2f8d8a1b0c3254b1fa3c6205253cd7fd0df61bf437886c3303a03fc080980309fe141458f8d0f1a3232c415982a30672460c0668d0900ce29e41fc85a8963f6074bfe980309fe1414c0086c50dfa1b1c37c8b1f242a4a8c06580671a5e29e49ea901f02b602a4ac39721046d561e36380e52b0d29e636286c718aa29e40c78b3a9a5f032c0338d2f303d2c7ebfe981d0202332c65c980309fe141c28286fb0de21b1c357982109e6039459d8b1f07da167ac10c6c305661b1c0728b3b0ada2ce408d9567195e0454581581f80be4a8c01c8d269a5f48549518cd11a660fe41f88d2f291634a2c01c0e7300560764de86c701da27f2c0dd2972e9d5f9e22280c908fa12ba912d2252a955c5633497e6a6cf21643a1886590ca4d9c1309714b03307b4971483b9076173280fc6fb0de2407c055581790b21d0c432936705f65c52c0ac167302708f40d74d93a52e0162689cd171b26344ac08d1e30fb9603e235913da27a5d3a6c9c5850b12364ac06c44707355fee20084032ff6602e2288eea96bf1b143618b5e991316b477b4c6181765c8a606cc61181a3222c03c4fb300d60265ff8c0d17d9601e2808c54b00b00e4842501f8ae6407a62bcc570a0a27ea50ac9bf03262852c01c6c30d8e2d0c07289fe941713dc27f8a0ab0031b1c44a57ff89ee13fc50657fdafee1b1436180ed25bd2d7e0768b5eaff703240618402aff31b1436197b6afef1b1436397f718be1b0c363863118d55fde3638a7eae9b00bcba651cd81824732bfac3b50c955fce33897f18b6e1972bf7c18f2d55598e2bd811aac2b0bd4b3187a305aa1c84b0a570d8592169cb065615ae1a5852bf6c5b72fd71a1c32e57e98a96466277fc1191dfd5f9e0c99420a46348c4a7557e58d0e185abf1ce03079e40eabf0c03b011d217608a885caaf755ec87e57df831e5082beec675237d5f6e3438d2cafb319d42f355f58ab257d2b85c48f2e1557ce34395f2afaf123c2438e44a01f1a1c30c4e3589860d52703d00f1c6a381a807d00f038a0704813500fa01e072c82857d585120a52af6c6c90cd257b2be9c6c70aa21c12a23c561288d4fd637f870304652a861a1840d27ea0db2512cab91542063c51257d1897a5f3e87e97b109c15f268a085552af7010c2704f89aaf60b4274cd7c91f123a628bdc203016645eabe6c6730bd95f2e03b825b2e295f260938e989d2b049c08f8e94a9bb11e4a6e5431804e0d0c21594312f8f02bc02b57c5827202fc3ae57c3af8640b485081bf20c15f0ebe181cd03864122be1d017038e401a429c5612212463c429870aaf831c84b848716a7bb0d8ca414f8ba7ba167a756c6bf0a96213a74dce9b0246047c7564e9b9d36049c7c54efd9dfa3a1277acef51cf15efe00a80629e273a2c78181211e353bee77d81211e253bf678a81211df93bd677a81211e115ef67418e791d0a11e40b3834107824ffa74cceab023e3a627c4c1231f115edebdc97b71535291e54b8a47032628d2bddc18703162d7abdcd7b9152a188c54c57b98c5618c464b57b79936189c64f57b58c66326a3bcc02904061de46e8579b804a5e6abd9c68b03de1972bd8c04301e15ebe9aa81f4af5b121c29593ecaf573de41e58f6caf53121c9f657a782ea182c0de57a58a1e046abd1c1fb047609b2bbac5e12ee95e869aa9188af3f1b3c32551dd847e4772bced1610bcd5e6e0e58052af331d1440d8508af2f0d1c23883a6af2b008402a57938aaa16a2bc8c28505793b9623784791dc952462ed9774a39b09048e69490af1f44a42d4578d82ce06babc5c7e50ea15e2601b81a3033a19d42f24a118e4616a2426c0cd245d18de2f994010f0e213431b400b801600340d349df94222f540a689de942305440a58a10af0f09549379138a13b0f1c84e5785ab5e19faba3c66d2e8d) (q (ReplayFast.packedGroup 6 0x39ec0c080a30196033c0668e7d045a07e451783f107d63a3c2f488a72b3307345184a2f82ea39ec0fc8e8b1d1239d42c4801b199e0eecacc860d0b423a3c0e68a2eaeab61b473c823d0196165c7458e832546019c73b83f902ce06fc744975504e309c43f7586db07a3a4412f860b037a004c8a7583db0da60f473e586d8efa3a0c23c8e8b28061fbc8e991831cee61c4128986cb0e339e412585fb02ce06d2c1ec0cb00be032c2cb8e8308f200dc73b983d1cf2019c74583bd07f2500c74487e923ee03049008805092e126ca3985831d1a121cba892f51cf560f60df983d0bf61fbc8e99400b0df0fe4033586da4725ef61958e7e9dcb49f49458e792f7a3b9473d586b8176015ac34c62101960e7c248986907f6019ac34c039229d619e060849ab0cb0f1c74558639cf261861528e7eb0bf11e41d5585d854239fac2dc3eb1be93e7e0378f9eb0b301bc0388e7b1d0e11f412c58578bf611e406098531b464a8c7458e75282e0f1cc2ad8411009614e060824b038a610e1e594dc801302f409d8008a4b716dc30c40098be6071c11e925b001206bc3c387d10cfd496e11e804930861d6a22ac5f308aa496ac28d84d1d01613e2788e8cb09b0a8c73f44558002002422a584b80e211a43a95849826e51e47395847855a3a02c22c2410be20f2423597850755610e417867eb08347dc1d5583f9b4641361e78e8a9dcb3b9474781c3230639da772cdd5077a1df474183f107f23a1477285fb0682413443c583d8bf60d0423c83acb01b436cb9857e987d25262bf2d7e51ca60f2c87457e5877e0f1473449e993d22fae5f595212ef3141c28089f6aeb3268cb5cc66b13dd5996334866715a9597e333899ca72f13fc2828c549d333a649cb563d83a2072c821559989d605da57ecafd15da13dc57055599d3a28024cfc99f01ca039c553499f933e03b44cb5473a8e63dbc2158e88a8e710c42118e86a8730d04978541da55246468c88d728eb31b143ac541788d616241e3849aa82b00541dd5361815e4d8266ec6c3056633729c3c03f0d8a1b1c9c353a188464c049cdc8030fea10329c3c34b30194c062119776a4b7092c0e48752a3bf1b0c1598cf2a3b702ec1f0849b24c201528c8ca7919e545de53c8d98a1131ab4b1e4f37998e29e46564ecb848a3b2a789d35b26b208d277ecdf9205a41840e08e409bf33bf40e481c31bf13bf680381cf1c1d3bceb5396b89d47147c08e4e9d81da5662714d659033d26364c8898c9c431ae416186609c0f12e48448512932305340a58a5c931b26440a8898c9b6350546d88dcf038a3cda6d8cdb1038e36f246dce071c52236c7108e071c52236c6fb4e97819e5c6a730c4cf0782278252fca3b144e297a714ce07039a073c0e18e0c9c43071c6f94e118cd6083a705c3cb077e39526fdc0cd1beb00e40314dd787aa43d26eac0cd00cd2616009801b073125a60a891b292a70f9c2f2494b81da5fa213cc279120124860a588770ede04ba46fcea31e2522660728cfe84f309e400888a512a622642828969115703c48a04899929609e44a98899113a15044af489984f2254c44e895f0dce22ac3d887b90f761ef43b7886b20f2261444c8921050e22744af88a5022a46cc15e814d05ba21644b448ab814a027c008807700ea45e414c829512420604142869d1b5645dc13f88df1f6203c410488aa92a722944a98dad89fe03a4bbc494b81ca22924a1c55523a124fe143937c91f7250c4a5853f127d23961c2902e84f3260405380a500f201dc31082790db6336437986950cbd09e63108279111f1b6c37a97d084f323ec04f80a5050223ec6d6801101e622546eb8279013e058400b8621111e0674472938c9b6307240e88f2c911f004404f806100e601dc1168dd5111e36c44554dd7813e058474b4dd580e601d4a1c4279876a09e26d8c1ff03f63c826d6c6212ec626026d5c2d5101d25ee17c885892eb464428c49718a8e55624b5d3130cbd246614396648dbb18841e8947284f31b74052809f130223ec4b5827911870a049c64279918623ec04f80a504f2073c0e88011002e067448c82a5202d25ae37b966c9267052c0728f0c92634e1c77949259d4a3e0c0918f069237052c0728f069233029404f8011002e09e40ce88da91f718849d748db839207440e7900491b311c49d04111a3ee5d3a086c10d0222477a464c5f51cc1231603b8075051a45da45dc1231d4d1b76c1686dc915f488c90f48ad9d3a3bf2455c07300ee39ec73b81f91cf9229e73b85c91d051b7636e809f0022017a44cc07700ea226236ec07700ea229c36e889985fe56da36ec8a7113236c4455983d0bea1c1c0528073002201dc00b80750c421b740de81a31be6382c6eb8dab02d207fc1518e1124b6476c0ee48ab814a004403b801700ea18844b5897b12364ebc49981bd117a068c47d818f243e37546fa8df30f660adc0e39300914f22640528621114e22ac4bd897d12364ebc182893305c602940088017037a22f40d18e11038637ea455c8a7113236c431085f51156189c46280a5002e4ebc18281bd119222b44578e109157029400b897112ea24649d7830512620b8c0de8e10914f22646d880a5002201dc00b8075051a45dc0d288db0bea229c46c88bb037a37ca453cdb10bea004400b81a51132189c0528017037a22ac45381931be5) (ReplayFast.packedGroup 6 0x17bc45880cf1b46077473e84831cfe16741528e79038a08f473a989302064254c3a805a931f22c40678da303ba39f474784831cfe16741528e79038a028473a98930d2a1c1c9338e8b0206016c3a387ad131e0fb41f98e851d0621f474093091d1a4fcc09d85852575499e84a8e8a9163120c74792ed1d163a3c73f81dd1cfa499cc378da3047a01242ce8e753126120c081909500b61d143a387770f5a22c41f98e83004e4c3443e8e8101565d4403a81371ce55d4624180ab30b20eb48f4530d84c2625a458d893090612cc45885810156098474081393135499e24190b91cf207149338da28b3b120c31b80d31b4616740e292ed9cf242e612f860b27a5167674580d33126120cbe590b91cf61cfc90b92ed1cf2097c2ce50b98c6e368c0698483199e425402b801f004e00947418e77053e0fcc2f090b9261942561ed83cf1d063a143048eec8b3b182cba891c71cf64bd473b432586925fa20eece8f0906333c06a8255064a077425798c71cfe0354556832d0cee09f20eec60b1cf261a46d185ef077a0fcc7458e83004e39fc84a859d1cea3a0482382490e7e07748f2978d1ced0c9612a80d51d1e120c667913927a639e473f9095155a0c9473a827d0ce245d474598c7077a0fe41f98da31d0602dc081802700aa07749458234b18f12bc2ab84b2a6a35ef473a525f9b46624c73e825504a2093c7488e791cf617cc0e491fd0f0e1fc492f8e8507a24d4292fcda3312639f41288e790392095474885f3049e39ec8fe8783105a494c1298e8110f713c4746870924be21ec3c082b50a1e632290dc0ad31223a2413c98931cfa486c748929d01563a1423e98c7068e3a1ac64c11d1ce5631e1e892f0b1370c240ab53f388ee3a141f6989a9e8b035490d43ad802e004400c807904f23a1c74784711d0a18241f693f280173d1400583acb18b49ac74340038006015ac61c1c53162000e00181acb12f21f474047538ea64994c4b85ef004e3a3c7768e82b183167473f58bf838e072473e987d1b454a3e1258e9109064a3ac5ec14131770a8c74058b9a4c2619ac5bc14130a162ae2c1846d23b54e6e023858308da624441b8801221a62ac21091370a1e027289dc46f09223a1ca3998ab06864e6a3e8c13b227515962f9824b039206bc3c388090fa21592c5ac28f2baa5772c59c46f049a47e2943c0491cf601bc39f88371cfe3cc67408139250e39d20eec73f23c60ef42ce83ed07e63a047428e8304920d04c4c8e7b02d6077412a8e9108f217ec1d341ddb13239ec2ce8e810e7e485c79881f724860774c3c5899849e6262c58c1c52e8562be7418e85068211ac0258079077a624424398af1d2262c473a98b3019a61f493e928b04a639e473d8e810bf604e44859876b16712441fe58b1892218dc1fe58af890e124412a987d07f962b624a8421314e44dac55d89109223a1ca398469092962a6246825530fa004413c8f951d1d629e2878566b0d30fe406a8066a437095490d5267837e071c73b914b1d1d411e05b810300a91d5e3ab814102763a0473a986d208d1d5e1e5989108f2012c123806f106e1cfc93387570bf639e49ac8e77004a61a402b475780de091c23c804b31221d5a933c04b31221d743f89266b14b091c0ef4f138bde629473c8251050209f416c8f130cea190c1588e7eb14b17bc2359891009617ec748848f04aa4c24740928b015639ec03a816b012639cac51c239048261f473e58a18386071c73b91431cf9627e8e993e6b13b20244405891817602fcc484fdf877e3f7ac4dc4771d0a11ec2398e911d0e0d44a4c589984263cc2c4bc1c904961152c4ac43f095d624e05e80b9312339d431b8da284e70904139579b81725e6a95dd7570ad220b43f65159842609f26c9c2790156096411c825d04a639ec73c8e7d02d64aec0d787870fa245622b2c24b0392119c245847f090a1a0c7468e891d0e0f8c05d984b0aca126a1d5c5f107a2364c1d5588d81764992763c3d1039217d476352678bde499ac39c4871d1961a69ac98731ced60f623497bf86861032baac6371cea02fc1fb8e8b1d06505ca01c46b100a47dca014637b0c218da895c3ef2f7e44aa906c7870fe252e231bce792eaa3a3c065983d1d22483473e918300ce017c73b83bd0072070c31b520da41a3a14baa8e8f038e032c03392a3077a0fac73b8637914e18dac1ece792eaa3a3cc1e8e7d038e483474298911cf64a8c73b822d03f228ca906d7551d1e071c74598691d1244a47418341079a17d411e92a31cee059c906583d84aa032cbde8280aeab624c742983d1d225d54c46589387e25972c48c48d0196623e03b94d4b11b39fc84a8e7ca57709e42fa85f31d0a4aec748578d83825e32c23c139308d622e11d826f83f209bac44c0d51d1211ac236984f1d0947668ec8056a27711b489d58878c261ae2c42c0371cee06fc6ea8e7cb1070fc4033588187e2183497583bab0ff004403c809f04f23a1c747806307f23a241f898711d0961f606680aab0f704e411f8836b0f339cc15a8118b0ef01bc12291f8b0eb47640d9528f847a090c73e928f1cf561ce0e09862a6370d3c98d5871b0ca02fc0888805282e3a2abd3c239047608f41208e7b1cf25e9c7484271837e059c11e84891d0e6194138974eb0db0c6473f55999cf639dc73e822d03f25662517c17902ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac13c8f451d1200246d184891d0e1234742926b0fde474c233989130c600247638da280130d4c2f7863700121ebc73e40098c6e0d4c2f781b31d0a002474887e71d1e09e41378e89090644a40558e8304be096c1e183411cf239ec0e391c523f909be31b83530bde06cc74280091d221f9c747827908d60f24137825f015612241388e87100a0d1c485463786a61f9c74780cd1cfa033c74481b31d0a0f2423585ef2ea26154c33435383663a143f38e8f04f20d4c73c86370142028c06680cf317e39f474497511f2918de0d98e850fce3a3c1a98e790bea002474882790c6e39d4137873d1cf909be73c81b300123a443f38e8f04f2071c13780ab0906000c744426f8fce3a3c0e381b31d0a17d40048e910c6e39d412d82611cf63a0413791fc8f5f06cc74280091d221f9c74782790c6e39d439ecf4504aa5e9c74480ab1d0e624423583c9091e0d1c74683a70b0e47dc4028495266e187601c805e86a7002474886371cea097c9ad96c5238e611c73d80131cee017c03781b31d0a012c3f38e8f015a03340678e7d1d1208ec0fc81cd08d61cf20d9c0091d2206cc1a987af1cee187473c8a2f2d8918763f38e8f00123a44c54861d1cf91ebe1a987e71d1e002474898a91cfa06cc05091c71cf218760e3861d100e1eb496a461d86a61f9c74780091d2262a473e81b3019e3a24c49848d0c6e39d430e83bb077a2204c2743538fce3a3c0048e91315239f40d980cf1d12624c13c85ef0c2a39e411e81c706a61eac3d7920f101206bc0b281671cee00dc00e861d86920d447418e8707aa4c021a9c0091d2262a473e87e71d1e185473c81c725a906ce0048e91091a1f9c7478279036602aa137d20f0f5621f20d9c6371cea002474882611d02096c73d98a91cfa1f9c747825f1cf2071c43e917d0f5500263f38e8f04f200242f785f30be239e474281b31d126244237826f1cee00dc0b691c7003a028419f834906a2070c7418e87077a4e82137c7e71d1e00242f88e850be639e42f7826f014228bc0de426f8fce3a3c00485ef0be23a140d98e8908de62442f98e7926b639ec12382790c6e39d40e183bd07d63a0c7458589093644ec40384850f5a49f473e81cd04dd070e03192eb282906ce067912a80130d4c74480091d0a11e43f38e8f22523a0c1e18341074e1fbc8e9861d1cf2092c06787e71d1e06cc9f381c7038639ec3d3ce7d1cee1d7612791588c3b18744bb80091d0a11e43f38e8f06a63a248948e8307860d041d387f1019e012c31b8e7526b639ec12398470eba624c73e825126b206f43d3953704f9187633c87e70012618430e48a7848247e23d3c7e71d1e0d4c7449129114e39dc0048e8508f23a0c1e18341074e1fa490080cf1cf656640b48251076709f40fb98a486a73a2c0048e850fce3a3c1e4989108f218dc73a9855282d089ec398e8680131f9c7478009014611fc2428e891d0e089c73e83530766450c6fa8e8308ba4cdcb1f88a707aa2f8a1a9c00908fe3a2431b8e7509163a342c385a11919089e00484851d0e01c431b8e7509163a3409d847f1d12161cc488467014609041138a99117e0ecc24c8df5266d089e13280a301521f9c74781c7039a39e473b822707664aba004c7e71d1e09e400487a71cfa071c0e68e791cee00dc0b6801d06920d4cbc447a780121f9c7478279314618dc73a80cd251661f493e8e7b04a639e4037816b1d020124c50813907de3a240da9891241e62ca004c7e71d1e09e40048e790f4e39f4066927c8f4f002473c86371cea6174740813906122304744846f0f4d230606783ef00cd1e9e74488c1117e4732004c7e71d1e09e4c5186371cea13c4746813b00123a0479d8e7d31261e9c43e4f3b89e23a340048e810e1218dc73a813b08f61f9c7478279314603349458e7b23fa3e7c3c19891105a3a241f792710965002623d87e71d1e09e431b8e75001239f4129987c8f4f01243f38e8f04f21eac3d3920f1e7606bca008e8702ca39dc1a8803700394b5631b8e7510fa61427cac23d08d60f242fa9867100a47dc907930a8fcf1f9c7448ee587f2298e06780668fcf18dc73a87e702763a342788e8530e2612474347e78c6e39d496a8e7d0efa0334c3f8a632f4e1f9c7488e8d090e13c474598af1dca450c73b4a638c6e39d474398712f1a3a123f3c55d25aa39f43be8e830c6e5d4424887e707e23e541a88e8b0b4262041e98a63310a39e23f3c46d25aa39f43be8e832ea2624474283bf06821f9c1d257a789120954c3e578da5aa39f40669882a5ab333c96a8e851cfe0fc40338065014613bc14f801522d54b5696a8e832eab00e41fb8064aea318dc73a85891d154b561a083bf08d65e9cc488e7f009618dc73a82a31d020e943f691f724a647e4758806d30f1478623583bf25a909c631b8e7508d6123c74698650b0e619a001ce85014639e40018e7704e23a44c2998451b463a3cbaa8066800708f4025989108ce615c7488489091e3a1c7468071068e61948f0813b1cea18dc6d1974f0fde1fc48e987490005089e73e9893037a05b40ba8e771cf6073411353f387b63a2a986c025015a411c02b8e750396034473e52ed847a482490798c2a4cf624c24d5095879e0f6c7428e8308fe3bb24c7c5b10bd522c673d813930ed16763048eed293219041a9866d0bd507764c78e8b1d1e) (q (ReplayFast.packedGroup 6 0x3a1423f81b30012368c00c98611cf2071412c8d931cf63a3c1f6839d0bde1e0c8fe8e8323ca009c39f93f3316106ce0018e850012368c00c98611cf2071466784ef09e23a2c746846d08f611cc7448e911d0e07741d6835123d60f9412d8e7b2522479439f98b11cca007c7419103293e44c2001c1b330c239e40018e89043e006411e80091b460714c49904d0e59089e23e8782843f17ec10f41b388e206cc743421f8bea077474841b380063a240048da323d641340018e890032618473c823d0012368c0e2989329ba3a440ee825b0bea39ec8fe878723ca1fc439f83a9000a62c2001c39f0032618473c80091b460714c2980031d2206ccc478e7a8367618473c816b08d600246d183cb0032618473c823d038a06b43c391e50e7e62c400283a2834f00940e580570e8e1eb4c454019b0c6089c7448e7d0366006423784691d223a1c12a966e8033087c0d38e7b048601bc0048da3044e3a24c488e7d0032011c39b91f8843f39fc73e93191e6106ce0d38e7b02d6090c0048da31cfe089c74498911cfa087c02380a908ce122c2468e8d1d2262f4037875b0f2e0eca0d3c0091b46069c0e087a6834f089c74498911cfa087c00c8e7f03664a2c1278467091612142468e771d1a3a1c748816700e2092cc5e81a6836739fc1138e89312239f410f801903663a3c0048da3008e39ec037824323fa483c8e9844f04de02ac233848b0eb662f4746426f80f209bc45e444f9cf601bcc4880091b46011c12a82531d223a0479898b284df18143048662849f1d7473e42279cfa06cc747821f08fe093c73c8227251639ec0b581dd1d22006413d81f727ce1dfc90098a4849f094430693d2844f06cc747821f08fe0fb40ee8e91251639ecc6393b9084200642b28443089e3a1c74184750686103439b87f6843f00640d98e8f1d0a089c30381dd1d22087c12784af318e09bc21084790012368c2b28443089e3a1c74183c5081a4a341d3426f868e0d0474387831d05093e1f98e83068200246d183f31d06009c74583bd08f20e9c3f8874904dd087e39e81b31d1e181c1138e850012368c3bd8e870f063a0c1e28e8503663a3c11386070ef63a1c3c18e83068207747488479003200246d18047074e1d5c8fb98c1043e0a047408e75049e02dc458478387e6625210fc6070012368c66781c104f639dc111821f258d1dee74281b30c0e0774748847900320d1c31b83a70fd24804140827b049e07dc73d816b31491d5e23c93ff2e6e05ac73b98991cf518de004983e8c0f089c303928b1cf5181e74280190012368c74486371d0e49ac3f791d30c0e4f9c73c460783b618dc11381b31d1e181c85c86628e7b48bc73c46379d0a3a2423580091b460f2cc4882270032011c31b928b1cf60a0473f82531d023cc4c2098768c6f089c03c927d1cf23a1431b8ee31d211cde90793e68c6f11ac0048da33122011c125873d038239dc73f832b063239d474081390eba39ecc3b920f10f1089e74280a9050249dc2338019036600246d198611cf25ef473a80b70ef63a241138e91091e122431b8e8d1d0e47dc038934d30da3a02113c0091b46092c39e81c11cee39fc10983191cf63cc43ab8737044d1dee0048da32f7a39d405b84670152029c02381dd253611f49478e911d1a3a1c09d807123e11cf60048da33122610a31bc0091b46077424498c51d111596667832d1cfd09c61e5986a8033618473c85ef03663a3c00c87eb1d2217ec7428271073a159474493b9226211fc13d98c70f2115960d98e8f00321fac74898611cf217ec74285ef04e20e7474380091b4615947418eed01520a022b2c49108ea009c1eb9473154217043224271b0c239e40d98e8f00321fac748824b07da3a24138928b09e239ec746806f0c6d09c624584851d1a3a1c03886368033618473c85ef03663a3c0048da3003241ec13e8e91015208e4129824f0bf63a147768e83004e09c432283bb073a0cfc74385651d124ee4c63867308c5159623a80091b4662441eb93a084e306cc74780091b460ef41f68e891d166244237928704df411c9a84019b0c239e40d98e8f04ea09bc744801904e23a142b28e7b00de090cc27863787d23a0c74583bd0012368cc5b939a8acb0ec4945427180320ef40d998611cf209d41378e89312207dc74780091b4617ec2358f131d2209c473d865704263a1c73b81c106a70094177d81b00ad09c674698910012368c023806f048605acc368e810282486200cc1b330c239e413a826f1d1207dc2f78e8f0012368c32486450b82006474285fb07963c4c74881971cee084cc3695352272122411541978382059c012986b032e1dec3a34019836617bcc308e7904de3a241ce8019091609c42468e9084e33a34743846900e2624418380091b46011c125986d1d021c240a0875b0f9e0bba00cc019015509be2f78e8f03ba3a442fd8e8508fe4a741f6801980320eea0d9d863036609e42f985f51d223a1412a927a836306c401291d8836700246d181b30392618a0d9d86303663a4413c80091b46092c137928b015639ec92f825323fa3a043c19253105a21ec742847904e109be12582790012368c054846704de09c4742929d091612147448e8d1d0e0f8cc258565027e05040b58e731d0239ec163934302ce39da138c3d10e5909be0048da323ea486a0d9c27904aa) (ReplayFast.packedGroup 6 0xa34a4f839ca09b1f4c9204fcd83e605fa7cfc287052d3e56ac292d89e7717743224f318d7e41f2789c56123690cd619a87169dff1aec9134ee385ea0cd49b9498f8cda263a770c18f1d1921be437865d0f0f0b743c34ec78af63a4626190929d1b1b0442d86ef10821eec7464e8f8cd2064c41e87b31d1b60042e74e8b8b561a649cc865c820f011c0834e898a0a41e2743d38320f13a16444919e9d07150c36095189d03140483c424f849e186273fd67317e20d8c6124e7d8a8a575a73dc4191dfd39e6068975c9cef16c41cf8673131e09ce9dd803d043609ca348c5770d221c4a311c6230d96481273ad33b09e50cd63908337066a5c2c38a4e73a362220c3df881f2d0e0af2732c4752f7d393e72884271c9d37d600d9631211e0e624fdc9fb01ce03b44dd49fb93f6039459f4de18a9653a26edc7272799368e23b8585074a2c7c2844d938fd21d041d2809500a9333e38186f70b450dbe0e785c900b250bc1b74c5788fa107a604c4730b0a159a46cc07111b11a7e398869f0b992a4e0f6953e945f19c49684a0b82324ada4efd0912365242e06288c18076022245fc9df02be3fa245ec66b0cce2b8a458c661046a12249f741ad835a22c43178a9291635a8464d48a78cde5112445c01b03ea096ca4b4783831e1e0c14c487d90fa222c6f081c11f99222e0e581bf1bbd21f67e18ddd038a3f0243dc03700c921e6b3585ce90a319c40f682d704691fae41e87b32786173a3f3c6c122451ebe1b394828f570e34a4047a78d3e44723cbc5af0c76591a3c3c1db05751e0e9c485d08b7316e41dc86168eeb1dd4b4e477b8d2e587a3bbc54b01ce41f23bac97918e91d7607380e516811d5e07380e516711d4e5058c568e7b01e424380aa8e6f03945b4473389464532396cc2f0cce31ea341c2d5066d18deb62865c8c0f5f941eb8e5a8c0b16dc2d886408beb16f4b2745658a9603b4a0984d888ab19ac03e854d2ac5113e10592d305250dfe1bf944c881f19d42f543b38ce207b433043ada7760de41d1c01d0b7e07cc1cfc419264509ce04380c9106509be0648086849f1ad4157421f88da050441b41e3817a229a0eec0bf1dc106b6604933f182d045e34a84890cc100660638217268d002e20a866f1c8900260b6931a8007000c0048da30016034473a801902063a2a00cd8611cf2078c08b80030016034473a80ad0012368c0238019038239dc73f82a31d0204e4124883700de39ec9a181dd060e06b20f1c0033112002a0eed8611cf200246d18019038239dc00581b3842609ea00cd8611cf2045c8f280030016034473a80d51d1202b40048da3008e00644459291241239ecc268e8102720924c5988371d2211a432b8e86835f161c2b441adb0c239e408b87c70006002c0688e75056a0bcc74081392e75045ec3188150e7e000c00580d11cea035474480ad0012368c00c81c903823a3c73b8e7f1d160f840818589208e5c8c284801f1d06132494f85e11cf649b41218e8508d6376c1518f308033000c00580d11cea035474480ad0012368c74583e10206016a005ce8b1cfa618473c823d0012368c0e28003015a002c1f083e51d124ccc74780191cea42543bb81030bde57ea005c00b1d0a13c47468e8b0012368c73e98611cf2000c05692ed0eea201400c8e8908da160c24d401980163a142788e8d1d1639f40048da3000602b40698e75020604ec2c281571cfe0c24c5d400b9cfa618473c823d0012368c0e2800b0e7e478c8f286370032087c0d7800d07510066005873f23c618dc73e98611cf208f40048da3038a4794744846b074a00340d6400b8012368c73e98611cf2071400180ad013e333c0058e8d09da3a2c1e7930d00ae39dc013826f22c24c6c741400b847a00246d181c5000611dc005813b1cea4cccc328271318600141d187868017000c05680091b46011c005821f1d120f2c934800104e1000e08b8e890366000c74298611cf200640048da309e23a2c74683e10b064bb44029266822f06cc0018e850032618473c823d0012368c0e29893008e11fc08b81dd04f202ac12d8e7b00de078c8fc8f9f241217bc73291311d05078e08b80031d0a11fc0ee8279015609841cf411780063a1423f80091b460064c308e79038a0eb41cf82591cf6045c8be87f6822f09cc0018e8508fe045c2f783bb067e093c74381b32526103208bc24f1d0e000c742847f04e60eb41cf82591cf6618473c816b0366006411e80091b4607148fe877f24021fd40f182b5095e1084207850f022e63221d6c24f1d0e01c41d9801930c239e411e9893049e3a1c03880091b4606cc74880031d0a11fc0e28753075a3a3c2f790951d150ece0d9801930c239e411e80091b460714c498732875b093c74380711d22000c742847f03660064c308e79047a00246d181c5312617cc6c98733073f0eb47404273849e3a1c0388e9100063a1423f81b30032618473c823d0012368c0e29893077a0fb497687531d1e1eac42885f31b2609cc34182e71d01093e74881b300063a1400c98611cf208f40048da3038a624c1278e81073e0e741de83ed1d1e11541d6c4f102823a321cfc0031d0a0ed4c3080031d0a0064748824f1d0206cc73c823d0012368c0e2989309e23a2c7468141073e3a3c1f28454873f000c74284ef06a211fc667916b04df0a7c73f424f8006))) (q (ReplayFast.packedGroup 6 0x27d45e0850718620a548cc8bb102861ec43dc9301231e1dbc5db8517085a04ca4fac0e50e061bdcbb18c310286040c2d48ee51b6d20865b984b90a7a2082491c1151245208658c81151041274e2a081150972248eb269178912b045473948218a2a03b486c88208eef0454618414585ae5342087c0450bc249b2086cbcb163a2f0c88c941281c301b42888473013903760579374805b22ac087870729ba0b5c38186f703ee03d4ad48573023a13c40168f031ed601b402580dd0b52237c78d9749043a08a41129347026e3dc479f8f291e923d942388347047605a401880bd021a4d4a06ec04b05ae047478182d90e061bf438081f724261664a42915b1e2e0c147ba80ad01a2373475a800308d63d24010813d047e049488987771ee100b616b811d01ea1c1c16c94d10eae04547db802d0286484c78b8923060a3ad2016c04b05ae53443ab8115112a047407a82d90e061bdc2d488df2e9208741148225019202ac11c8f931f763e9c7d18f99017a00b40b480e1028a037446c40e18096274c4d689b3028e038446c49d3809603b406f89d5028e23623abc75713ea03b44da4923a9a20b8c49180e529a9248e58989ad232a2c423bbc42108624fb47b24125884e59ba087c2d90e061bdcaf8964729ba0b5c16c87030dee15d408e810f0b5204943bb8923140e04544e98e6301ea566478149d3a68e5ec446f4923829603945e581152cd63c0a3bbc1250e06043c16b94dd023a15d4b238f93022a281c07295fb1e35049608782d70aea591c16c8b7713a6052c072966b1e35043ea6e82d70aea421c08e855d2c8e0b6438186fd0e0207dc0a192130b32521418280ad0196031406881251246274c5cf80e51862043cb3591411eea373475a80031e922e54010823f09721ddc70384352cdf11a4889566b81ea594e9a680f0a98f0ef402b4c318a8204bc3b687692316463ca6341258aea1664843811d050e050c45580f52b323dd40018f032e26049462991990aca10d41ad914d1861591ea6e82d705b256a42ba8b1d16a22704586814b232a22ac5a255fbafa203d2455d34d115557c67c5815b0b4521964328716951304240288a88abbb45e40a5977ca0730c343e987d50f66218c81c55d796a25c744e05413a8264de2ad4c7030dfa1bdc3808f8b290a168aad1c54b01da57948cf559ba2f2052cb9c4b43ab36039c0728b42ab3727fc07689beab330394aac5013a0265bb239bc737143953ce058807ea9bb0b5ca1494dd05b20b5c38194f2aad70544b6a55559e3a36e40e88f0ca9e75f44a7953658a9603b49b254f3aaaa276c4fe9481139e287ca7989bcaaab057c07a875d2ad655540a68f1aaad7324c5ab8bd11742558e0a58918aaab1d7427c8b9118da2efc5a0814d1231538627c94e0aa931ad4b25553fa76a4e9aa8ccc9109f231aaa81c29f2c8953fe14f93e8a9e703b448c54f1898639eaa1cd43916c130e661c92d5185153a60c794f0a9bb1c0c7d750f5a1ea41e2a6cd711233d535607689d4975f2e5496a8baea9a32e44a4fc0ed161150f6076943ca92309241229044a91316c4b715481941a05444ed5443a9b232428ced19d2885515e329852ea88b047cb6a544187120ddcb71537ba6f60a5a43fc2e310fd3ebe08c8faea87b054448c5439aad6318aa17d27d24a150a608c9028a16f042c85b5417823250f299ac57d26694ffe08c8534a25716dc89552198cce4862744c1551d114fd605f9416a7e7150cad44e078a7a381a705c3c91c154f7e05997a2a7bb18c4bf753d38a9e55529e6c46f2d013fe62a58ff89f43151c7d0534f838a4d3a9e1c47128814ee6211983c86430f8c190539f81aa45627efc46b1fbd4e6e2c08774a7331564b44500f8b6e403a9c4c5bb2f654e0e0b99490a6c702bcbca535f80425f1a941c47d25054b4e2ab92d28d231c7c34850338aa240ca9a8c66d25c14d3625e97c8a68f0324c0544398d7e10e299fc3bf29114cee23796789fd71aec7f553378d7e552222fc17508bd4cce16c9704a63319a4a68530d85f6594a985c54f2b354c062ab939ea5db14f49b152eb851e577296ac54b2ac14b4e39393de81030204a7f52b78cb6198424694d4a53f067c0d1816f27e94a3e0628eeaa51b1aec3608b4e895b0f9c2565287808246a293ec0f101ea010c95f45f580ee05bc020801d23120b0c2fa527788fa6252938c0b328ad0c8601281cf30d50c5618a83210e0943861e194388c0f181cbf283cf078e0f0472846078c0e43841ed83d31cb1438687083e11c99181e30390e2a4d31c8c2cf52318a8a0d9c27b9230a4cf1414a8191b49d135b549158e88a4bf170432143358e420cd241fd4c5107e1e2a929c15509f250d2917c1b902fd489e2ab92e4a437052cb6a52198a92568a3bbc6bf0eed47d61da95f0a3e3039c9af51eb8d7653ca8ecc6772015459636294288c4b1af431285ad0cce45949ee50f5a4565b52303c60721e9474e7c584af0b3d47360769728a38b1adc146828f02325bd28cfc0ed0a9604ba8bec393073200fc8ab45cf8b9e4e247cf517b822a32028acc483096544ee0df917aa23303b45e1421180fa153488c8210a273061c0c58b5ca2571a1c72286630ce21e6a5f6c6bd0d7e2fb288ec6610cb642e612d8694a12b1564270509180de486283ec4bf113a1b1c2b6902907425f2408c84f320f7) (q (ReplayFast.packedGroup 6 0x1e1e14393070f0e324a479c107000e0a1c3748145005a5374479952528ca15043ba48f38c62466462588f30a822fda479d1b92ce1224e6e891ef2391224635d9450800f0b5c0168007174120e61c09350800f0b5c5d894dd028a041c0168b971072001c27b8b90800f054400348399762537416b802d172e041c0a282d92aae2dc22e3c14d0209001e0038425862249243e9869d2831001e0a8903905ba0b5c37b8425000e54e414c86c90f7220d4b83855d0e2e2eb2003ccff02a240e411f85c7039a20e48cb869d052a1ee43b78835025e04d47d497070b2204f4236843524e2001c3bc483990c221a43b587b3106a04d4bea8591086a1de2212c151207208fc67f82d703ee1b5caf5886110d21dac41a812f026a5c1c2c8813d005202cc2368435123a444a170c66717110b7e38b88350aba5c1a083c02d29ba2d1c16c81450d760b5c37b81071356224444989b5136e26b4374811502a253944ef87690ee21dbc8c788390fae55ac186831113820b7417082df0e2e1574b8385170b1e140421284692a19041e4e4802d16ae00b4a6e8b47028a2d340a685050dd21aec08a91b313be1db43b4877110c61d8c8c787bd1072465c36b8107021246d42c8869b0d3a0f8c05d85630abe146415e82c100e2109476548ef89ee4de2474c6871c89222606592ae828b222401694dd1b862d1c16c81450dd21c0c38089b304f223d447488f311de054427b811513ea26ea4d9c889005a53746e181450d9e0b5c16c89b3141e04740af8b3b112a3e4c0a68151135926eeb0f86d710c21dac405881f28fe3e3c976835b0852101c58e8b371f4201ec23149b3911253744d989bb0ead26ce0168dc311122ceca6e8b47028a0b6458889b302aa3a242828b4513ea22246e192db167e28fa4ddc02d1b86222459d94dd168e051436782d92936039c4d68a0702a2575c4fa898925b618ac6db89ba96772cec07389b69d6b1a9c2fe4b3f8c5636dc59f4e9da20600742df93c89cf31b2c31586d29ce718eca254dc381ca03b406d8dc29c0f0b8c0404dc38e0643f44fe4db78c7636da4e9c8310fa605544e991a49b6f1c04a9b953e97971924a5d47878dee1a1c38a87872fe52f0e042801c940f158443f49f58dae21a441a86f727b2274eba2858c824b02d409249cbae660c320a2c70301b643f40a249c985ae2c224dfc0db15fe03b487e8b7092370e044c748898e0657a2443cb1901ca276a410d1270cb51dde08a8a7683c3122420f4129904a208c3e2888720250206186922b244100b60408821005a537416c87030dee07844558129111257c42ae85750eee281c50089d313811dde0a5877709fe320c5ca8b6c8eef2d143bb8c52911356a42ba82159d3a55640728b4482535374410808103c222ac10a8b432b52157417191b111121f64b6a8757023e04a47394895822a1d5a10ac08110420b64a6e81e111561c0c37b82150aba57c210ac2e31392085448d89b3136a152c44a4215969e26fc0a5821493934674ab189ff140a152c08a84b92ec24c1a48dc2e3029608545a7941b23610856171811523661da488487bd2025078638197d105ae537437b870305b200b4af8811d0aea157404080f503c2287c8bd8b6b13ea32020f0c2d729ba0b6401680811042078410a875d2ac608765a084fd164508564fe89bd14060a1c08a971923365bb20f0c6f7259607844de8a03132a284c08a94e883c31bdc07a87032be204742ae894d2ec607845a08c4f022a27d20f0c1e102965b543e9876b01ce052c8d98b4c83c30b8c38186f701d224640a181030b523b941518dc281030b5c37b870305b257c42ba8bad05ae2c2441086e505ae1bdc0f08703005a5d8cbe894d129ba0b64af898330c421c040408219042a08744e4891b08c2294c4e78b8913964b2c5d286671dc1246e37b87032fa2534407a976317863b9452989cf0296246c49981cb1b7127260f089c91299272e5c884fd16f9272637e84ed053e196435c40818e0e1bdc0f0894d05b21c0c37e89c92be20204276829f0d7216dc2d893c481031bdc38182d92be215cc37b91b725962534a6e82d90e061bf438089cb2602484c73c815b0d2a3c5c11680810cba05cc0d149cb8dfa53fcbb549c990420784bb186f705ae0b64381870103ee27244e54bc39db657c24e5c7010cbd272638389c90b3e16a42b992132625272638384832626028411c921304aa097cc3795fb139e052c4998db91e163c240e2816b2522480c92141e185b20acc0f042299712199c5d241e191561bdc38182d9005a57c42ba82d729ba047441086fd0e0207dc07a94d11df201b45e18dc1008e08a42d48f55290a02ecb6380c501a23d340018f41027a08fc01081251ea6272410c8f3903c248043aa846b09e23d424e4cf41008e07dc791822d0396195c99d8f5c8453011c03682d729a203d42cc8f0f029e052c09089c913a2272c00184fb02265d2410e8229044a4d1c7a98f391e463d047a7834302d200c40e59326978703d416b94dd023a534477c8bc3179600cc00181211e1d2f2e38186f70b52033c02f4bc38e061bf438080cb29092ec638197d090431c0cbe88820973f1dd4a324821904256a25cac11516ef03b4a6c49d5aa6e592a4a9c3ed12a5208601694dd05ae0b642ae8575023a2f1c07a90870dee20845b88b1113aa0454143854101ca) (ReplayFast.packedGroup 6 0xb2a5a3c26915f12cfe2348427092a48dc03f4b3b8aaa13a2590d64f00392a86263801c938b13dc53f4613806e017c05091c7154205b4309860b0c225e22309c9c50386184a4e2c03700be02848e3816d138a068a309c03700be02848e38aa102da184cbc44ad38cee1cca568c46f09352a8601b816d00be027c9da81a2951f00dc0d148398c7e20e2541c54f0e4615b4af848658e3e2192510d3312d6617aa507c3b309123fba503c03d034527deb8c8c5e93eb199c7ee49e382d6090c0ef49df8ce216fc0f5865c93af0b5c0f68fac93a31b042a580ed28cd272e08d82d2939315342a38c34938b18ec99e41c387e26204306801b038602840de49c380ee535a3e6c06d0f990b161628118885316b40c784288b1720cc2c5909293831b1c98b49bfab1e29244ddc18b031e2aca4dbc039073526d63ae80ed137926ce237950c935b1c54b8587169357008c05b80fd00a5262e037823b23f1256606a84b2925f488c0ec48798cd209a40c58878902715241b395530f5d1e1e3c38c3d0cd62bc23c3c6690cce2b4a3b3c6690cce2b422e3cb2516fe304c5338569831e50ec31395e28a2b15c476e44298c4e174215ed5f50d6643ea0a2c1810f6904360f585bf02fd041ea5d83810c9100b6016800729ba0514086892f05ae10a45d195d90e06145408380db0579145663b81150dee132407697190f621ee48c787bd0ede1e1a214c00729ba051463f8429022a001c0a2915c885324bc28a80ed099204340a8802d000e53740a295d90d820b5c37b919f0eda1da43b8876f231620348c787d7061a0b742b486e72c6a4bb4377855d08521c5c5d7442988523e7a2b4d719173914560868151005a001c0a2892f05ae0b6438185150ad2057c4e882b301ca3c3c0788043205d15a60a2800729ba31fc497810d0abe04540a88007028a1c0c37b89cb30420b7451087170aba57a46184515800e31ac0a2c6f705b20b5ca6e802d125e043438197d1028a14540fb8c4b0ad21c044fe8151172a03b425c856902a21b9c36085c70f721eec3b788110dde04d49bc84d700f613d41ad84370db64d840af80f5138e36e477284648b8f03b414c815f01ea262c0c789cd2596538c4e2456981ca157c5c8964309f2204c3b385c68abf03942af45158e065f44a6e8c4f028a0434a6e802d125e0b6407681510e065f440af80f51e3613e45014145a9ba00b438182d72fa2312c086892f03ee31d438197d1174204540a2851501ca27da28ad59b13ed051608a84b901da2e54b8c81470f621ee48c787bd0ede20447c78515260e3fe426b8473085600aca798569104e1d2a086c02d05b22f4408694dd05b22f1a086c70305b2051416c892f05ae04345b98115172a5c642c2967f0f61043616c82d729ba00b4497810d0e0604544df937910261d9c4ac410db0621c0c37b810d0ec225664ac88130f7603b48bc85c7138525660769378821b12e426487bf1016207c9bc851525da26fc2ae810d2c265cc2497c2d9125e2c6248ec14d123924be38182d72fa200b4a6e8b0916ae2d345a08151137a247627c919491eb1b9c3748b048abf5c444b44107820e31da214c4b926f258d47c784d709ea157c21485cb00622a823c3d731260e539416e8c9518ee2c84b1d42bda1fa316a0a2d7d1177d041e8bc87b90ede46cc0a58a0c800f23d43c38107000e051415e8501272a18d416c8a60857b23d43c38007020e051401694dd05b22f1408a82bd0c6a297215ecbc53062247415e850713ad0af614386f722f224bc3d8869b231e1ef428a9745057924be8d79178923b53dc5ea48f58f0e041c0038287028a00b4a6e86f70e0245e43d8918f0f7a23d448e94f728ca1a6c36587750a82045415e8fb50a2a146416e81db0aba101c38b9311191d247637b94dd028a041c003878711ea00b431a8a9091eb45e43d987d30f7621ac3dc88350ede140474094e523425c1c16e855d0e2e45ea3c8c4fb0dad1e1e0838007028a53743c3879111ea45e43d987d30f7220d43b782870dd21bdc2a38151234255ac4b4919905ba24745fe87170aba163428289e2923b1c0c47291b90e5923d60a281070f0e1e44a6e802d1896555c00391790f721dbc4b48c4e8f231e1c0838145005a537416c98312aae2ed45df8703205e0e1c07890fc8f0f00b416c87870f222ecc16c802d000e24bc08381451b6e2f3c365828705b251943158a5c8f231e1c0168107000e0514a6e91790f7621ac3c8811517ee25646db8c731cf22a0a3c8c791005a537463a4791820e051400391790f621ef414382bd05ba4c1c7da87b90ede463c3c386e9005a1c0c37b8541233204cc03d88f511ca1e442168f8f0a2e58e462e48f583b6301c38b855d0a2e23ce203822a8f23041c0a2800722f21ec43de8287057a0b74983918f005a1c0c37b88e50f22307c61c84b92c751e46381870107024b843c88621080e5824a324787820e001c14386e9028a00b4a6e82d90dee1e1c5e68bff18e2150408a917923321ec43dc918f0f7a1dbc15e930702660b7464587170aba145428b84b9085a31548dc8c328f0f00b416c8bd111e6199c3768107000e0a1c0a2802d29ba07dc8bc87b70f621ee43dd878d0f7a1dbc435954b0f0e31cc8d981152cee2a3c0a582bd0266063c184936103b11e1e0838145000e45e43d887bd005a53743c3811518e9)))) (q (q (ReplayFast.packedGroup 6 0xa9c2708ea916fa302c60189e71646151c2af828701ca2fe48cc84bf1cf630c285ec28728c942ee25f81192f0142363328c1318620b5c4e04ed3ac1a1c52768c6870e35056e051815a97c747bc6188be29c9f4d6c330457d8afa02aa6dad08d1b6a109c2118ed09b6b42ec2188ed29b67393c6da8423086236ca846ced5219210ac85e483b883220ea807cc030a0a279a759d2b3045d3aa630782a7854e3acc17a8ea92dce0ac4b0a4ea99d522fc27ddc11b2acd3ede0ac85a89f6715c49b94fb188da050411f950c97e719a45f94eb397e22ed4754871d0d860a9c759854b1816300c59180ed1f62279a644c2d719113ec62708e8309f2304c61889d305ae45ec405938117f13ebe2ab93669f27052c1884eb3854e3aa438e96969d53305c75493db054d3aa660192d5164532260f695fe9863199c5f24c138cd22b225f9c19313a12fb60a580e5286d0a9e1538bed0aa63eba5f7c2dd22312dee7548b7a97db0a9c2708bf117ca47bc6cd8c0313ce3a0c591469ba6ba1a6c7d84be98af64efa5bfc67725a12dee2a7981696f315241b38eb30d321a6c9ce9482964b4864a75486f8a7a12e4074937b2b59219616e97308e2313acbd742b98b6e5c02153cbf10e220ae41538c0b17f22df44328ac90cd21c744f38b23050e03a40c986db052e18843d885cf0f7a16ac2d68c110cde1a1c43748658d860b6433b9227180624744f3471197e21c445be483b8cde23a2388cbf9176a2c8c4f385f982962e5215ccbf117f2302c5be82b917ee305c59182870bf2548436b943f10c2172ca3b45f992f203b4a3242b997ee14f425c8bed054e302c5be866f09c21bbc3e282b90e22304c2db88e90d0e197420381db1f6e157438d82dd0bf20aea388c53d09722fb427085c70e225484b0f4711a92e19bc38f855720221c5438983030aba127c7db840722fa116a2e3c68718210ae62f782b90b8d17e61438b24857314f42709224854f047415386af05721c741ab87112be61a1c474922b0bf23e4c338975b23111c467dd82b98572192c711900f226e44aa15ccbe5035a47bc15c8be917e62fbc365853f23fd102608a807d02650d5e1aa852726410ae62a481ad23de2fb4605836709c2322460842a7881244dc15c9625083e0d5c7dd86c30d721a1c30f82a70f450ae65f28409226e0ae43258e228d0b0b6419e42b988122fe40d691ef09c214fc91186850c8206b48f7839317da138425c8b7d182e30446058e7f0d9616b47d9908d057220ea342c53f035a47bc2708659244619040d691ef07262fb427084b9182e30446058e7f0b5a1b2c6c1883b0cc70a1435c4409986210242fc8fba881330c45f285f9072610245fc45f98b6e1a1c33144098a7e47bc5f684e1035a190460592230e0e138425c8367211a43bc7d990e70812219415b82b921a61c4433190f10b5616f4123883b2dae43942fc86852f2d21965bf8b7b0d963acc2ba8b788e8721943a1522b8d0e583c474522397e62fbc3658efe8d0b56bc34251ff89c23bfa618c1db17ca2fe48f7854d16fa30c459150efa1de439c2888fb2a3df199c60543a386f20e341d151af83da57441d9519f87224f9427343ad875a0e349dd408f811e4ec401e898ea2bb5b8492350d9a1b20b1cbc150d98cde10641cf865f0b6e4c22710d0930d66467a270c6e5183245742bd84e10e3a1b6c8d786390b6219b48ae86c321b254d426194b5073a38828d7d15d09c215ec38e86db2be619128cfc55308320e7c9a585329b37153c8d744e1a2ba13842bd919e89c345742bd84e10b621b148ae90d9098652d435c839d0a6e0b2411544e1a3de13844f4915d0af6366c8cfc687233e1c6a6cdc1ad0c82366a8f7d15d0e3e15c4aa390d887470e8c1cb507b9ebe1ae2270c4e124a24572270d15d09c24362819c6572bfd13862a8857b2066227425f86c709c252d4021907aa393154425f85710e3e3e2c9e992cf206662542cf51af8ae23aa4432919aa33f0bfc86c519d8d0e5cfa8cdc57125f945ee2a99262a2bb1b9c5fc51218d0e1c4a88cc57b2a6943663748b7ca07319c438250138b6e1a1ca6f865c9fdf19cc8a64fbb8c8a33627dbc6e722413e9e1bc90949f470b1c08e4f9f81a253b27ccc1b90c313e4e2db86712dfe198a727ce4f1b5d3dc61a0836a9ed703a49c74f65837e32d27aec6710cb9204e27f80e710253cb67968dbf03823c827a9c55123fd3d3e31f97629e7311ac1d24f038a1e107a77cc6e72e3d3b8e2d687829db719dc11b4ecb8e3e1c52759c66724613a7e33385ad2e553a263338efe9d0316dc343861e9c17229c35990929baf072c70d4dc383e60b426dbc6b905925eba67fc2d505ea586c7714c7798ee39acb9790f6992b196c330825b2f5d31dea2c8e0b1cbd31ce99b82950d461aa492c4c718c7e0e1436d86f30dea4b1262ec109039e0a6262dc5b502da179a555c42710d924c6ae58aaa924b24944984c5598aa048c0908f1898ab000c08f8eb2987b353c0c88557257930c608a8fdc983f01d40554925924a049c08f8e92980f1bc437d859e97ff2fdc6ba4bfd8e4e168a5fbcbf72d3e302c31a8a9497ef305cbda8a9a97ab01f40014bcf87d65c0a5e2c02d046d2ece309887a97630f0c6eb4bafa1da43e41df90fe975b1d341184ba380d601c474f45278a4e121c1aa4b9795f609a45ef4b7185ae) (q (ReplayFast.packedGroup 6 0x4b4cb8453118d421342970c54f27fd4b2e0ad85a0a4db1acc2b8945723353dae1bd983895335d1c115868d083d18ae9ad8a988c234b2ca0745b994fe18ac6324489ae42056416c8338800f001c2449621148912262dc848889ab13b48b04489ac46001e00384d504f24b841c483770702440c310866d091116e626a82790c4216bc1da940f03724ed4b1f97890801001e2dc84d50d8a09e400384bd25d61844711c37d24d918462d786212c7e1794bee8610863b0e2cc1c4007863a13549888e2301d213fcb9e951b2c5a152442c897b12f20bfc7b5800717114c4653f863517e1388e4ca863513cd001e3628673244e001c16d47958af61e524eacb0916d6388c58c48e58cea45ca3cbd7ff2cf6316218ec31d0f2e155426a86c504f2239425e934d0b724b3c2d7837d2d9d1e5e3cb862b13aa31943158b631b5a2862244c4892975275626a866d0f2e135431a89d526222c8a4eac4d50c4216bc3cb863513aa4c4613c8621289616bc2f2804506ee440ca8e848893ab2fc44f38c1909fe03a436489d48f2f13542d8879693ab573c2f3479789aa19b426a87970b724b841c089d50c4212242f352e189aa18849a849d58f2e16e426a82790c420a3caa48665266e26523cbc4d50cda4b843cb84d50b5e09e431089d5274e011498852e1a62e588cbbd8a7e8f2f135413c86212c7e4b843cb8377220616bc36282790c420ed459081b9281d4cde54e8a7f0dca1b24bbf53278a9a29a2970d2e1262f299427d8a7ea5c31354310944b0ce61994b118a71153a29fc2a49582a39318ac6504c11982227164e28a90982318ac3a94613a46a479a18ec4d5063a16e43098385205e479c37f92e08dab176c5904613863a184c3158c8d16c64b5463246138daa184a54cc1bd04a208ba4a9c6cb1941184e3098a7e8dab1b543158c650a86323236aca910a8629fa309ca912ac229122f4c0a1015212c22dcc5b914ca18ac60845b98c6a18a454c431d89aa254c18e85af04f218841da940f03724ed430985e8863b0c7426a86210b5e5f640cd86752a6e09e42dc96f7003916e618e84d50c4216bcbec819b0cea1794a9b86c504f216e41bd91c88c231b1413c86210bca1bfc36a431da62e1354310866d26a25964308431386260c72990c37d27920a3c936531789aa1884a5d526d8b5e0e44936495389aa16bc13c862112a619d44ea86210b5e5f640cd86750bca54dc13c84ab06f600724a9c4d50cda4c5c2d78621289617944a983892ee2503a98bc621095619cc2d79839087e5ad231bd35b0c6d122636282790c4216c49a889d50d720e24b5a924b1c6a122432e5313837a5b1480a5311833a316c9d6530182a25952970c0f100824b8297ed55d04654bee1c892e7a2064f22970c2790c4217b42f3839120c93fa671f8f5701fa3fa2968c87b2e0617b2308c6c504f218849b58009113116e6362839522da5dbc2dc83b90c2213ca965cbb3080127e650484f713f14b162a78704a57b15346104a85ad922a120bec17d0cbd282e2a88a0aa5671acc29752918d8e12fc35c5271aaf60072273c03509cd49b636391052d9d184e30983fea4b314bc37d86b8987330e459b5247807608da91bc2af05fb0bf40555231805a08d2911c22f140e08ca308c611055659142bf49af89fe13ec4d748998d6613bc30d46d5a50e139a26ac6cf2f6e1b5431886cf04f222645fb84d514fe5fdc25e934d1cc60dd4885d1032d15135636a86310c4222643678bf724462a74364899509fe135496f48998daa18c43678bf715222654282910b14fe46e44e48a710cce226496f510b8daa18c436789951522442c96f522ba32e21a43b281049f6f44447db80aa9c03380438644d581d2465ca9c939110c2172435484d498bb4efc2478d2c8dab1b3cbdb86cf17ee317413c8621076a488c8ff8a13193a31ec36486d518be1554817934d06ea0074a4e917ca4470ed442c85752a3e0ab430d51ff8ada55f28f8c37308b50846335821092471504491468385e61a0a8f7d21f25ce49028bec1b90c35442e2a1959e9c470b8c8854c5d98ba321a3b1c15129ca1db43b787630fae04240e8831098bb2a542a38e2316ba45f48f795670216284c28280e5029a04bc3b6918b0ec631728f7c6cf056545f68be86c72f721b3c5fb8e23051a09e48f782f32ace0abc08d81b90aa212fc97d801d070e40ba8f7cb5d152a2f5c0a88a1302be14140728f0f084a48d40e68fc49c471b3c7118bf6a393440c5904e239c46321c5d28c9d16ba1b24143970f142545f62a38c5f2ac22d72711c6212f720ed4711512b85ae5bba878c4c52d1543be27f91f0a1cf14f425c967522f1434e2ab85a89ed713fc7b550c98aba042ca51508d8d121a2c0554fb3846645845034ea98d7a3bda618c6692b010bd617a82d5277e34b4b8692e29827151c77f4be386b6173e06d91d48b8f4f3c28c42a798620a9c49d8c0b13ce2c8c5f180e505620be469693af19fe0cd43108b7d05b22b240c985cf0b5a171a153cc31054e304c2a3854118062fe47d990ba9827302c5f182a7182e3aa45914be39862304c16c8be29d53279c44c860f201d2f8e6188721054e19944e08be298630a9c8648ea919b21884153871d186213846058b2314ca423477050c98a8e150460191c917f13aa65918c17181630c45fb97151cf732245644c31976a) (ReplayFast.packedGroup 6 0x3056a28803b10a12f6e6438667186909c60128270848b091412190668e33107cbd4871894371aeca778fbd0d96310c50d8bdb182a4cb4647560f9542583a61fd665187d222e7af888b0039589634c953cac47123c88e56218a96150456b561ba1ee19a427b8adcac2b2e943348abaac27052c0974dcf958a19a45eb49cd8cce1bba4e3c9c70cce273261fcc3f0cd62bca641d7ab1b9d30b637286e719052ebe398869b175d22f645e8c2caba7199c3348abe82ff16c40bf94608827104c20c911ca40f0e74903865aab1f563c57c51bb8ab2498a87bc66915d543ae1f985a8a1d3583464d50e58b7a222e445959aa1c71a648dd4c538142028c34a4c21976638f2606d809300e30325d7c6e50dce314a1e4c3c92ba643dc87583c721c90f261e48bae97633084333866915990f265d890e90792438a87bc3d3078243dab07c41d06b158363338c44ac1360a41174c2195b619ac61055fb8a961504628504f8cde4c8c827865aabef19a4b5c50dd93e2199c50950d7a1ba39241e590d6985715042a38c2aaa7b1af4a9e417d87764fc41ce80a902f957ce2a8841d27fd578e305865c8e331a3438c55d98d1a59f25cec6e70dd22e72aebc9a515762b74575891d15c9574637386e91731573e37386e91735572e27b8c62ab6731b427b8c92ab5f30d427b8c24ab5307d408b54b18a9652c248bc9171641566e20b9322aa33546450e4579883615e25d3c6e9174d56663b38aef0cd630eaac0d5811349563e3348c9aab0319a45095411a8222492a31d20710a9516e2b985a0a8ab105c11549c993923ef270cce192b015046a2a83989cab01f4a0848bb91763692492ce55124a0f941ec83df1ca13906b68945b28c63902878d0f1003943fe1ce93f119c940369f6911c9cd316dc9e44dbd9b7606fc6de4e55924a39541ed83d31cd5395672a83e121d5266e4cd8adf09fa269a249ca91092629c2492d00d124a0f541eb8e6c924b39a41ee90fe917724940e088baab0719bc85f50c59c724312a11d4231c1d0e5e0228396a17f15642314ed58aaa45ca71bce37217d387ec469265015e3b522f9c5f31c2a17c470f5461931e3b341154e19a8c238641ed906ca8c30f841e98e12a18b4314a308e3ea847415c1e5905a822f045c32e50ed81a25bf2827c25b03e9403687690e907c6394a6ebcdd7284638140e290229baf413c6eb900c9193381481f83cb207917ce2f988c8ab03386c83783d720fd556e8038ebf03fe4112838d0711c320f1c70a5071879e0f8483850739c3641cc1e5907ea8bf426c84c83c51c4d51561a48854a18753bc5404c778046008400146dd8dba31da720d45b28a938f68618e409c73517c71e83c71c71517e1e7945e9c83390486783cb218d42feaad90beaafb19dca42556189263112aadce3f078a4312aacc78903b1555e83292e6908f211c36955538a9a2b32a1bc54d286d2b3e2a68541159d2ee62a68541177155262a58541167154fe17f8514aa77152c2a08c4ca88b045463d4ee9884610c47745307a60e51148bc55218cce47aa919d2bf01b60d6c9199464896b1404b2a84b5220d546e08a82f0aa1b1b4c34fc86110c620f434f536f80ee01cc9b754ff8d4a135aa79c4f72dd553b603b8073046953ae8de8e0ea0fb46e483e8e62a9d30e3c00e50b7ae0e42dca7254e38a822d32a24c67328925f32a6fd3b5081d537699c89e6a9b301040d054d78dae21ac3ec88670f1a09a43c5818703b203f4af54ac1829a2b02a6ac9b51e1d2a8e2a3961e944f289c52f818b154526d64da875d13f92f3608594e493b354ec4ec8bcca8b302a4a2c54b58d825c9a5bcc4f716f12b460608ad08f4f1a5c3d34df5802e37d20d7c46d035d427605f909ca11f3dac84753ad8c764eb27ccc5bb1f3146be16b91ae981f0a9c6074f6b8b663daa5d1c06d17454e662609398a44b1b04912549b858e5c32a41c6c12bed44ee11e913a916322c432e469f8d7a1a7a8f4c04723d14e8623493a0861f151c187436f804a0dba46cc04b11b11676246859c875711e41d549b3848226caa3bc073306d5166053975e88730d8421c47a78dd61e9a6fac0131be9302609d8c08a8af02f4c3d41dd827607720d7c13b035d4aee23b92ba836307040d843ad913a0eb2a28c67130554276235909ca2c71ba48b1544b8cda5ad2167c2cf305d50feb0d9626a86f1504595541b87725aba2b8c6b70ae25e02a0cc0430735280627d85071401169624f85a4a67313ec28389fc86030c0499c53d38e525f4a8e4c3851cc515d68e48a9c85070884141431b8aea216418d85a0a79f169c35c53378a9a4cda9ddc4c30ada55c29d7c54114d54e762a5854d16513a562a58e94a72f153453753918a96151c62c4ef5ad0a2d5a74ac54d184922ee77a8e9511763e129c7d5b3184214fc62652bd8a964af2634cc6909fe286a9c0cc8f0a0a286a9bdcc6909ee323a4fcd39713f14dd62a5854d18514dce2a5955a94db15342a38a6ca6bb02840ae53278a964c9a936c54f24d94bf697e822ea6a7152c0769590a67b4d1c11b4f258a9a2f924e0c67713813b762a68541185d15c62b882c51db939662d7831c9c9b141c2808a0c8dbb1b747928e4d07aa3962861d6c11c7a0f44861533b8192557299bc54118591c36364870ca6231b1433992268d374c4434d531781ea000a969c8590aea))) (q (ReplayFast.packedGroup 6 0x7d4ba38ec90c16267cb6d8f491eea3ca479f80c11f490cd6c16833301ae46248469746863f0a34179956729961ae4305852d0cb50c4e18982d9131e19b4362831f065a08dc01f829f06610c7e189898f03ae52ec36786492d6619b436286f5063e0cac13b8eeb066a0a7c9b543358ab6148c46f431f85b2323a189c66d0d8a0c7c189832d29760c6c4c797030d9e075c1ad85b1000e557c19a9673067a48f43bd8fbc867b16c43628dd7053a591219ac28d2ace1ae49e784b70dae21844059460863f075c2d886c52a06156a18dc6cf1795075e4c788b103ae19b436287270b62263cc1694bb122e0c6c16c9173112a2934528877d04ee59c419a863b29ba5acc4f5833d226a165418f908d29f238e45f880ed135d0cf63938fb7066d0cd6367962c8637245c367866d0d8a16c44c794bb06360cd419e863b19750cf636287270b6260b4367864907120ddc2cf91032c5d0cd6362866d0b62245c36781d70636263cc1694bb000e1c0c2a796731ce60fa419a854f0a721c0c393900d210e49e419e85952ada27ca48bc66d0d8a16c44c7982d2976447c739838906ee440c97391cf0e0643bcb388895122d43be362866d2976263c88f91cf12f643ba8e7c727239e1c12877c66d223e39cc36781d70b62263c36294bb25ce4034054811726b60e24c16837722060fcc1f480070a72516c2ca84f3164a12dc84389f3acf631a43659685185243bc4f956859dfe5a063358afaacf748848f588612c8e533453887b32e314b9e3938a510a9e473e19390eaa23f2e1c0eb4ed79162263a0ebc98f03ae22c62d88391305a0df49734683936a136218dc7270d06376a0ebc31b03ae19b44c787270d8a293416c85b114a222c488f8d3b2d66047476b4fb7a11a0ab430f4a4d85b208dc947833c912b1c9c17c8d2d18ba1224b2541d78cda1b1418d85b105b2263c5289671305a4ed433686c506360b644c785b114a222c40ed91730a7234ec1ad80071f6e09dc0eb86d710c21efc4058a45149a0a1c9ca88950581075e132898f29761b3c32494dd06b616c4c1680070dae2184433880b0f1a473c0d4829d03ae4dac25b84d117e201444fe51cfa11a187a7dbc2d90e4e323e11b928f007e0ce414d833086371c9cc16831b0e060b548e782f91a5a317428a8c8f0d1e3eda8e7c31b05aa50a452a431b863619b436287270b6260b452887050d06295419ac2f906691a0e179868321da473a18dc727131e52ec367831b0e060b5419390eb197750a4b39431b8cda1b144c794bb0d9e294465d967307e60c6c52ac66d0d9e52ec4c796731ce60d6c2d88007201a02a408b879b14a959ce2d8866d0c9258c4b3986890d164fb40fa8660997719b43628a511f752956b3d8cba94474c9c36b8a5510c2202c5114a49a3d629225d7c861101658aa29dc53b247a218440588630d762ebab3fd4cd169a3be4599459f87e6167ab3ecb9b28fe2e42b3dc649201a0fdc93c8dd6ac5758ac5a05679ac3e5336557866b16651b4607693c1299a1b428cdc6a12c3d2c0e7b08b028d231a4434388e923364fb2b1fc63b2c7d40ae06682369c7f40ac71f81cb213d592633a823694ab47acb0f86e914a951465a093791699403e726900e91f723eca7750c396ae1404591499d933a03945524d7185ae07b4458441f83d6277c1158689083d355e38182369a775144692c03f10a1337e2a6843c8d371b5c430880b247a1a6a65dc6d710c2202c53f947f239a290234dd3270d36430a511c6ed197613443549353147a19ac5114cbb945619ac53441979aae349466f8d3b1976065c6b854ef8a724d9aa67c697299d5186268964729de31b20cbc203032d323e336898f0b6258c4b39868f191e07d4a3054dd8c1244dc672451d8aba1474442867919c94ce608d940497eb287c27f8c6c970f537499c84ff17e12c96a5d8fcd2c5928069ad964890af215cba349eb94022fd427f89ea94a31c9c9624a4d949e29345288ab989f651fa409c81309fe1a645924a31970e19ac55c47678ece28c2b3bc6c90dca488477f8861146256d43338a28aceb153c2984a31946219ac5375673ae8e33940fa80a927d929c65388aba8dbb1b741ff82a6ace307ac4584b47968e2a6ab37c4a508c9586eac790f72c365a32461c8c31ebd599690a8ee508b9230e04f88c29887310cb5d537180ee01cc04f80a526e159663439746a407480c4f1514f8072453cbc753cf8b6e4f3c7684a3594e601f451a5655a01238540df8e2c951b264c9338a8c968f2d1c5ee564d86f65122809d0132f423b42b25c68f0d1a02aa141c03d050514ee29d9670ac8f30943358adc94e319ac5c4469394e22a5217dc72105f61a4ab21cc410cce325ab1dc1db11e558e60c5953cac6b199c6124107820e263a74fc3671d3d58b69da864894e3199c538523d946619ac53850b3a4f261f2535d08320865b740df923d216514ee29d854514d53ef63688fbd10c21ba4350880b09a2293ab13c98f07ee375aaa6cc3515f14c36986934098af128c62b50f7a1ee321a8abc49f22ad4c760f6931ca023155c8089366a65b0e3c2f5521184ca5532633c6bd24211a9643b885b102221042e986a50b5a135c6334efb95320d2c1154c2795be01f46134e9b9d363bec001506786b64b3a647c01500261a3c34681f5083e1982621c4ed05461c5a61ac66b1889) (q (ReplayFast.packedGroup 6 0x1e9ebef932723d51dee1b38b448a3b2dac0cb86cf25be14741a6877b16665704a90477b8ef6124e36384928ef74e74a908b328a3b065c5ae44938ce23b521a6c19709260d3428e8c3f000e5c54bef8a368d371e9cb128efe8a3b2dac1a6c493069a1a6c0cb877b000e57b428e87eb133a60ea3f5c0070cce13423bdd599000e57b4519922110c2063ca3d87ea8d37124c1a68a45155e001c9108861107a218c35d93a506b64afcb3f434d8926065c003869b0ef657b41a688b1976203b4c1d477b8b3a001c91088610dca56d45528aa70cce3ab2249c197193a065c5778007244221843d986c90dca1aec3bd959909263bfc9cb88bf2b7d1dee458877a917f061ca3d82989163488443087b30d921b9495e8eff176219ac59781872a251dee5378a7b0a9259da34dd3272ced1a461b38b408b3b60d49ce451d94da59da268d1eb2fbe5702249d5c3109d107e48483a4869b5f7c8f5854d15490a066998d470382332a130c2610671075ebac95f72cbd065e0eb819709260a042d7840f26e21b142d794fb06fa134420f8e228503065c24981d7050219d473985af081e1a1cbf588e9202a4a04016834d046e49bc9f6434d8d0e6094261857b0dea3b449a5853085ef06ec30f42818d22065c24986751ce616bc20781d72fb2001c3678281069a537415989eb13d20bdc9f68ce50cf2182c44288750aba0b74b5e434d8cea39cc367942913d10a06003849305021b5c430880b0ef50a060cb85af0926103c33a8e732d661b3c0eb82b30d225f6428e96e105020344063834c8a3b130c0168675000e1b3c11b928119ca4b849ff859d09e6147445f4691832e16bc249840f0cea39cc362828d1a4a0cc2249c197092616bcc169321131d1366362889d097e4afc9758e2289a3227425f96ce8927065c249863b2975124e0eb84d10d9e065c336898f0d2212ac4f4827b05665c0c8668e3f09262992268c1970cda39cc5c381d70d9e065c33682b3131e39ccb81827b06b652ec2d780070d8a1a6c880860d0c160ae4268828d09b259149b9939d2962535cb1044d98dae2184405919b28c113461ad86c50d9e1bb4b2394cd247a1b5c43087b30f7e202c26884b70d524dacb02828d2ce629c456284d9112a15ec8094895ad022b5242bc187202d208605a8b3e8efb19e4b9a46838cd630ba2b9c551282e15ec3ca95430ca654aa13bcb89260e2cca0cbc5b1032e60b413b898e89b35adc17181db10ad065e0cb86830f2d0bde0ad85730b42120c4104197832e19d40eb80070d9e263c69d835b0d06557c17b86d710c2202c3be8baf09b22e444da93948efb16c4c1686c50af6130cb22828f276a481c2794683931e065c69d85b1305a52ec01686750d9e50a4341477b800e263c69d835b2c5626d49ca967c89b31364a3f875685ef16c44c7982d297600b4362872922ca0bdc2ad4683ace258b218dc2e31751065e0eb86c50d9e19b4a5d982d131e16c4047819702be03d4341831b06660e241bb83f304f60acc88180d70d721dec17f964b0cb651bc74c477bac960d5a341c0f503ae065c0af898f06b6023c2d8982d000e1b14367868307120ddc15996e302363a62341c6cf2abe27a436b8861101651843508a1b0d06591a2cfc5270cb50d5e32d85270e35065e04785b1131e60b4a5d866d03ae1b142e086cf0d760c6c1de833307120ddc1f9827b22060acc3bd82dd0b3e1c7c17f8d9b29de1ae477d835726b633940cb9101261248f42d081431c5e292c52d8a59172a28ea3bdc8590b3f0c6c0eb982d131e0e241bb910329760fcc2d8866d0d8a5914b1792cb2019165605483048aff4024b2a8dfe867b1b4c9108952866b1b4c91086cb27010cce2f583f70bcd0c9e1469338863f0e441be9556862f0a3c9174313851a59147dd41d7b05a263c2d881d704ef0df497d41d783ae1e5c13b42f7a882192213bc2f705b2263c13b8389305a0ddc881866d0b621b14b0481eb16410bde4c78277071260b41bb91030cda39cc2d886c505ee49e4193831320190bde4c78277071260b41bb91030b621b1417b8313ac5e4efa17bc66d131e16c4a5d82771ce60e24c16837722060c4c18f82d505ee0c5c19983f706790cce31b82ae863f0c4c4c7827729760fdc33681d70d8a0c7c2ad87050e420cd2193c6c5305a522217bc313131e52ec13b83f70cda39cc2d8833305ee0bcc17c833d2b510c4e4c78277071260b41bb866d03ae16c43628313065a5b8c2ad431383ae19b4362831f0ab60c4c19783270e090c4e18f808f131e09dcc1694bb07ee0fcc06b831305aa295429dcd2d18ba1a3c055431f863e09da19ec98f06b616c4336800706790c7e362982d0b6251044c74313931e52ec13b83f70cda39cc1ad85b1305a001c36793b506260c7c19c8721067b288c6eb879b036f06dc08b431f84ee52ec4c7835b000e0be4150962714450c4e4c78389305a0ddc881866d1ce616c45008b2484ef0c7c336898f0626075c2d8982d1a760cf413b8eeb2d665b841a6917101550d3608c8e98867b263c0eb82d90cda1b1411b8a4d007e4a0437a8721072a0cc4672834d069247142bf84f2866b263c1ad80071c7e14ec36b431f8626263cb1881d70b6252ec33686c50d9e5acc047831b09560cf418f833521da046446f433d9f7659ca19ac6c50cda52ec2d8831f131e0c1cb81833526ba) (ReplayFast.packedGroup 6 0x14765dc8b0f16de5714a7b435d832a065c1ae841b922e56621aec097032a001c910886b0fb221843df87b3069a09dc91088610f66217c3648b0f16de53dc15dd21f01b6170ca5a84b72965065615d955f012e001c0cb819518720d7414682ff1f7214721aec2bb2abe025c003835d08362ca4596869f2a610d7615d8007032e254c56741958576557c04b8007069a065c91091eb10d619a43ec835d244221ac3ec88610f7e1ecc0ca856f260e2e0496a8b848adf2cb4ab58b0088375f7c44880ed14d10aee04b8007069a0aec9ce93732e2a29d420d856f26ea15042a58d9b1839106e146841a8adf488443587d910c21efc3d9854b260e2e0215dc097000e065c15d85cb051a106c28ed5990a3a5c5444880ed159914763188a3c883721448608fb928ba147408d8dc9141e15bc20d92b28b97001c2e585cf112203b46148b810dd248949f18c228b9f1aec59b8a4b10c2552c9f18b308b97001c5678c251712311c4bc80ed21790aee04b8007069a065c8f592210cd221ac3ec82bb06bb0a341ae859d0ece22c4552459d9f7246b4a2e436381da0a642e5954486bb2edc58780ed3076295a15dc007244221ac3ec88610f7e1ecc04b834d04ee06565db8b0f2a522dba0c2c6692ba62ad455240978a9a0614333800716060d6c0ca80970d8e0bfc14684bd205e1bd43818ed2832b15340ca80070cce5c54bef8097030a0bfc1468b0306ce3ee45154195a73a199c0038691160506162a68097051a001c0ca81850cce47ac581835b05763bfc3658e6916cd0aee37392bf16a10656003877b000e199c8f597df16060d9c54041858cce037a04bc54d0b3a199c15d97df1376001c581836706c60d7404b80df800e296204bc197054e001c4489421030a065433881f70d76293c3748eff0dde587c91287c529b6039406f80970b9e29f4bf681db0eee3f722e7d507000e1d4cb0f40978b02366c2848775102e0454900872f1fba025c0ef459d8576153433397df000e2c0c448835b01b64754333800716060d9c8f58a808577173c0038a0113e60aec553859c8577001c2e789bb13e619c433381970d762c0c1ad836706c60a9c5a088f50dd23bfc377869d0ee21f143078a8d0d0e5fb40ed82bb05ba1c5437a902e91eb23d40038eff0d962c1c95f91d523ea23a4a4a976a93e7199c4f9877b0a9a1ba435d91eb16061bbc1ad8771257e398c8ea8b5114922d6a500c007140228fc51c8aa7ab8242eca1b4a398b9e26ec5008007147e28e437486670d762c0c77f86ef06b61a743b887c5257e183c54686872fe6076c160811514812a3695f86cb16aa2d2c8ea8a4981b625a247ad2bf11e928062a68667000e29224ddc667000e2a34bef89bb154e2804ae0943715ff49b42b892909403199cbef8a00954f199c2ce869b1606062c1b38aa69377199c51d89bb0a9a1a6a546c007148a2a342a6866714b12a3600397150cce29d45818367145529665818be3112128fe333939d16060d9c51f4a3b8cce5d9a3bdc667273a47ac3bd8b0293e75d9c58645cf869a065c2e78667000e5f7c57f97670a9a1ba458e8b031dfe0d9c1b186cb16220a9c58b8e69076a0aac74045cf93e60d34003854d0cce2c0c1ad8a3b0b9e22424f9c34d26e6199c0038b0306ce2962318c631154a2a344f94b2f8a1e44da592c1db2d6d2c0e35d950d0d321a5c77b4ad58c1e2cda55ad30715691a7eaaf86bb10c21a7c5814acf946e2d721d0c3a1073a47fa537d22110c220f4537923324a12a363348667154929d62a595529123224434b86a328c9204e5ae8b411666204c4de4a6fa44247ac4308acf1d1e50da52dc5bf1f99295625f95f2862f16ec18b4a4d8d8e46ea4c4c5bd2b3513062608fa692131324bb94489813e1222308c63b0c21171e2a085c681c304fc07047d1817e1f42349c3432741188e376935685eb0bd4ab345cda1b238821b7c3dd06dd069e05c81a68a3b031ca3b434d800e0d340cb86bb1212188c349851d14da29544c48a43149a216c77f961f1122210434c80db0b9a0d6c26791d514fd290e17c828d17d24ce24c4d3bf0aba290c933898894ab4efc2ae8a8c8c470d346968909032e2954c0c86232fbe0d3428e93bf0aba2d5c93389bc8c4728dc1148687031e0a1c311964294ab0d34484819712f6570cc0c8a5514b61a5cb0f8c870a0a284a52dceff0dd22e9252acbdb277e157493390dc949b1ba4529469f8d7657044308a4b16f2570459683670d3d292e7b08b00946f199c5994a1b89f61b42484c19712121474acc8a1b2fbe288eb8a8a3294375704522959914032abc4f9c18b0d3524261a681970a3a242454a81972b32570c5ae8ba522c626be0c38aee92134efc69682d525c6559ca4d86c713f203d49ea8cfc8a3b25ec1a644d18d0e3b2a1a6c00709a20d3428e87a72fbe2a723f5d7df14e91e9e3338c4689a30d340cb8c9c869b14740cb87a7069a1fac4ce84d10cce2424349499da442217c8848861103e1efc3d995c323d62f6c332822922f2036c928872d288a511c7da976d21150d36c0c834c89a347ac2688a6c92a7557c33395af0da2309248bcd3b182a47523d3c34d092614740cb89170f4e26d4c1d4917832e4af436486e51dfe22fe86e959f18bd1fae45f87eb0f4e24269ee8b88917f488443087b3257a47ac4fb82288f4f1a4c3d347eb8cce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c3f091f7068247841b685ef24bd2f6e1a79286962b1884bb14a5f82ce44ec0df981292a7254c52f8b15030e2b0a5e5c14d12612ee60a6814b17a12b6e56d959516792ede039807908c12ec64928f971c812c963538b251d152ebe1c0898f0b625474339911d0456028c24e845d007a51b25d3c6bf2b192e1e0c09162961b1b145864b858d82519a5c0c02d12b208da5bfc7970ada153c5fe4b6f8426067a5b2c86110be207c8848572836f4d6c0db863696b703d47874b5588d2108c8864b5188825a925a2cb45133209a44d24b4b95ba09a45df4b4584d2276a59fc1e704692cde72183c71c8d2cc63c58ac8965b3e7c2d040a9815249ba594c0671dca032c5084b1da42a40ac0334b1780ce033cba94b11ad62545a587c35522392c363399114960f094c3d14b03878e38c2580c4830d2928563368a5a934f28544d34aff891e4ab2573d05708ee417a43ac00710e9090e024824289cf01842cb84e695bf2a541348aee842309a41084ad582a25baa569c5b5151a4b3a566c1e9062d090e0b5824321212afe62a8f9118aa3a847804ab59d36237c1e088ac954f4d6cb6c82ca954b0deca744a9f9ed654dc00e819b211d22f60cc88bc8b6b19d42da81990bd52a3635994fb22092a2ea4a93fa950346f422e4a7d8aa62dfa53ad25723464de2537c483223927ee07a8f7d21f2420c10a91c313f529b620c944a9403130c5004a5b8b62045a500c6c50b62280252cc6cd25ad295e18f92be94ab12fc36395bd2c05293e2d89542949716c4b224a49890a4ada51fc4bf0aa219b42d8929114aa467c8814a3d8bca179c0228b208f3716dc3cd95e294731afc3608b4094630dec1c7910293630b5cb0045d5a77a17521d6ca9f0c4e328a094c2e30ac20eb408a812890cb042c432499781da2b7a0c6c269155d062e0c5818d1465062e0c581931489261e35b97ce8fab26c44c3818f132d1a9608a973086f35a64b0686bd0faa1a94635836723010d662db83b9082e0de41ac4a2b906613ca513c6bd0a923a7a505c28d1f71280620c8c9493e731241b38c6e938f3244ab08c169377153461547d58d7a216c42092d90faa2d924d9c66f2126106441949b1832659a24cec4a507f91f5635e87d492a717045134917a11a4caa487d8111ee1088e33b8223012d243603b8073046523d68de92af11df033c23248bf810a0e0c56948bd862e0a3c0ba810c9163525c00e48a78d6e2c8244ec039073120ceb11865a902f105c00e4813a48a4d7a1b9c41706e616f4b2847eb8986162a3eac7312bbe54f23bec4172835104e33784128ef71a7c9434777a92e4cac3b3c1f300391d4e3258d988d3f006ca84469b833e0d32348c419141518c63349638875b045497643a3897e227436382d50cde46e48498a510746451406483ac8b9f152c5a045cd83020c0633782d703da21440428083131201ccb0c943f0602592c20a865e8b97076cbf643a3874620ca2e1c7272bb24b4a2cec669155d163e16c8727222e4b3a2b9d4470efa4eda2b7c419076646bc35985cc8a3b15042a38c74885b312c5a68b4116ae13dc477856125da047c2c6441b914e424c33c962886bb1b943738a8a84ef2b3c34d4097812e02040cb8c3a84530a4452d419590c221ac3d987bf0fb24c1a040c277032a025c0cb835d2b86106c0408007112247ac11480db085a15cc0728a0902a20c44132851d15de00b448b8671046e08bc9c695d103d62a8c28091d5181e0dd401f801c8a3b1e2c54a442d81ca285a0ebc6e5174d02060ca841b06ba065c04b8277010215ccacc891717b62e94396855f142502060ca82770836065c04b835d2b86020464e8917000e025c0cb899c8103001c3358ae7187e05449108e07010221844348a3105ba1dac3d9881f106a0a340eb94e5052a04d408586a9085a10d416693b70b1e1c0cb7488bc83af03940eb435d84ee450406d8197012e0d7420d8007112250bc99b441b832e025c5ae435d84ee450406d860f032e025c56780072b32327448b94f717490aee146859c84ef001c0cb8097257a4f5413b8891102509de0cb8097257a22fc5ae4195869a065c04b8bd6830b00b416d40df86ce135a04bc19504ee061404b97df14da037a04bc097166508a635d87d30faa533c4274185832a06140cb841a830b025c13b8195030a001c11497df14da2962114c0071602570459686e92c3e14144d84185830a0d3404b8277032a065c15d835d0aa22eec1148bdb0e5a157c86e435d832a025c1a6819717761e9c1ae822917b61cb40a895e92e250d762b981948577065c567418584ee065404b8007069a4884430885f10d221ac3d987bf221220d43ec818505760d742a8851d260e4f7452b451d8d922dbc486890f170a2e0c0a8950b2342511c92b915305ce14044d9435d800e0d74af494f686bb001c91088610ed61b240cb8b6f170a0544a8582650dda1994016823700f604d407289c6857715bc5874277812e065413b82bb0aaa001c56a97df06ba2bfc9d78b032d0622421aec097032a09dc15d87eb15a90aee0cb841b032e2b3c003835d0da6218442f87b304520aec8bc435d92f2311a13bc0070d92065404b834d06ba09dc48b851d14de001c552922110d61f644d8814b0f1628f228ecb0f2e2a2afa13bc00706ba47ac04b8195069a1474910886b0fb221843df87b304ed) (q (ReplayFast.packedGroup 6 0x3d821d1cc5300cd0de6a31892485d3435c1748b36865f182c12f91c6865b03b42ea43138a565daa179c06f1d810bae17582f31bda0f1c6f742f387960f3c7fe42eb9fe237a41f08ff285d30f841e790d485ab41c483941b5932e2ac20c4c1890b6206d2140c8330a5d06d636283128313193c00382d525c607cc146893f154e0de4c0c95672356190c0cf834d031234cc8169263065e1c8408d84c321260e8c2ae84f116fe27ea0c4c3790c9e60640cf834d0cde46ac49f86430502376c16a92630842001c97181f3051a2a9c6d582f3056a0c1cb19832d065e062483490511fb63ac43e587c924121d346e88ec5242a06d470e4189800e06248528fed181e44ec8f28edf0e7e485472581b597965e6a0c4c931000e09240c482e9028204e48018fe109da06fc83d957b138a40020c4c167033e001c3e587c9241e1d34a3481b5181e236c0c486cb1aca3f8490a8ecf016201fc1048c128503193c1a6800705aa4b8c0f9828d127e2a9c0f88dab30320bcc6be8d4704920bac3e5920f28d2303c14090b31ac50bae00382f31afa1ab43579567056a0c1c175841b0235193e49f98192356193c36297b70c86269e0cf8d33127724ec523464faace046c16a92e303e60a3449f8aa72c660de46d598192356591426185b11ebe193cbdb8643033e1c146ed832f2af649f45a18f2b1e3a2f2c4d3493b92765eecaed8ab0927f3eecbed85b725c60a34c0c956705e646ac948893f0832195ca3c852d26d61ae40cf8097168603d46758cf5137e24ea49fc4c3051a16dc948837925c607c46d5981905e60b548d5852f26d61ae437c86f1033e3914beb908d01ea24fc19c80192536118404b8b4319d633e467d80031276109cb4d493f81ea1be406897cb1e2e032c2308097168633ac6778cad0006072c51a4379aace0a347dd851f0a4614941bc85b724b10de649f86fb30323eec2a882d50dea45ec29c91ab0c865edc0cf80f5012e2d0c7958d0306f224ea49fc6fb30323eec17a95670a4a148c37a86ff05e60b5414685b126d6339488e8c5324f24e1419c493b952e5eec57848758d9e59340cb45f99fea3fe22e5c6790e123394203851a89c319e443a42b196460ac460b893b0bf2025c0c0893f14fa13842aa89e701ca0a643dd886b26ce488460c44e194fa0ac460b85f9012e060479286bb09c2172c51fc6ef2b563bfa2e5c2b1182e17e404b818114fa24fc3638be512761994333866b18162b240cc819b0b622a345328c8916fa28fc35c8bf922060454b7b95010b961922532cbe50cd62b2433282b1182e3064b558b7d051a2a4cc0c82d727a524fe1588c1717e2001c1588c170bf2025c0c080ed05321eec43592d51806488460c89790da517e61588c17127617e46058a6517e2152c07692d51806155c53e93671832488443087b31016551414c835b127d29f61588007182d29962fc95ef181528be06d944c9363549c8bc493f83025122386c5b129fa15bc0f694552c322a4a2fcc2b1182e13842e082a7000e3064910971510c2217c5648e1522122fc42fc8c03127e1c348d886790aba124c7058bb5032a33fa49fc4e1056217041538c171832001c91088611c2a2fc4b8a8ac905ba124c505893e8bf30ac42e082a7182e3064003922110be4424b8a8ac90bf20b745058e208bf30ac460b870d236219e42ae85611c162fe2158ca2f0bf20ac460589e7164603940a58a65061a063cabc45f985ba26c45be8a0b23562c8c4f38bb501ca052c2fc49b1936230641718a2fa3562ed249fcbb505c62df2158c2b113cd1b8e33a85b103da263c6b8839f1a750ac659186e316fa0ac460191ab176a05542d88bcc85630ac44a646e38562253414382b113621384601893f176a1c946258bf10dc603a427c85430c7256449be917923322fe43dc87bb0ede28bc564814d14fa04d421b8be4989724fc9d18bb4927f26c471845f994ca2b2462581872af10ac61588bb513ce299459185f9159209a40c38c8e8bf319d4361802d127e300c39185f9258a33fe61c8b7c979b0a344d88c190d86550cb228bf117f203a4598c4f914e924fe4f38b230d8616c4151829f141659149e48b7d17f224fc5f84a2f8d8213842a1937d0dde2fe433585b108262f924d8cb23145e2df45988bb527b626c2598c2b119fd26c64f38c0301ca28bc5be8a651c72055414c87b90f661dbc3e98b31179a26c271cc1871cf5274e2a180e909f2274c692c7b310163492517c9e70bf2300c2a3871d145e2fc427c891d17f22c8cb8c87b317d2274c5da4a2f964617e46018a2f1592151c0a680e52e2645e45fc87b9097e1dbcaf38135021601f4bc18be4945f17e460182b5029a0394b898bf90aa238e41538c19123228bc5da4e39927628fa2fcc94d0bf20ac45da45f993ce2c8c2fc860f1c63388c60c45f99646279c5f88e311832366c2fc8bf89c632c8c4f38e2385c62fb2710cb7d27ba299270ac80b0f663ab41b1c54b06c5381e072814d2e25349614a86a92b5932ee16e8a0a9947001caf64c8f81ca55e47c94adf95be2f5a464c8c92fc60f841e38dfe98ab2b941348a8698972cc45324c3f8fb21eec3e2930698730b5c98e4c2b8336066400e4c29ac320b4a611cc231852397c0e38e14985307440e29074984742bc71681c9209530768b09764982b02dc02d4c0f847a06fca344bfd877e) (ReplayFast.packedGroup 6 0x299c436432181a2412406580dd20b6028c04f8d39084210c432b865320aa41141a593ed06421e4c9048271008a5b8a190c1fb0476077c97a81652eca401a0eec06b0096037482d84a90fa206bc06e905b08da12a40ee8e0f019a412411d904506a220148fb86572e9e41620eec13b01ba416c23684a9015a028c0ee88051056125421084270862416482a98a727d9077601084a9241224e20d7d06303ba41240688fcf009612a406e905b0642220440288010f9a209c33e81ae8f9b12a48fb985e86433f3c03580dd20b612a43e841dd80d6012c06e905b08da12a405680a31a7209941208ad10fa2201440188011f9e48243a6821f0f9a032c13890531f36383c0a3802120b22b24210843120aa38d460e409980ba415c82f809920b2030c70780dd20b6417c19081dd20a90c865aa88030fea4ee20eed059068e03147e7813b018e412402580dd20b611b425480ad03ba4114a43898a83bb00fc82c80c70186037482d81dd04e2086c0d085e1289509c6707910104e2401a0eec34701ba416c23684a928590266063904901ba416c23684a930ce03147e7804b01ba416c23684a9100a20048fb88b7297a077202ed05f00ba0c8482c80991d7e22de06388b68133417c02e832120b2026470780cd116f22dc82440998642416445b904901a2026245bc2410476263483140998642416404c80dd20b611b425480ad116e1cfc3a48827101262b245bcfcf004212a449c432181ba416c23684a9116e201440192090fea1d341909049018e03440668ebf1f9e383c0108939a08e4172190c0dd20b608fc120823b20a641141908ebf084e3744803816f1356415402289389357469c28785111f463e6a49cc09f069200722fad34f26bd0c86822826501ba416c69c80c3018a383c7e7893920c23bcc19089ab200e3cbc10d85f49273418c06e905b064a4ee482a48b78952037482d80ad092a109c75f80c730ce412202ec0dd20b6417c236805d1d7e030c06380c520920d447078fcf01ba416c25480ad151a011c402880124120774000805486a312a406e986720b5017603580dd20b6417c23684a9015a028c050809f00ba3f3c06592891c1e41240238021028e41641a889390f9a087c7cd9053116e62e402b48b79c1e008482484a901ba416c056809f269e44045e593630e821d243a6880915922b4445b4bcb9a7213bc82e928702023cba49cc0210952037482d80ad0e7e200402b849515a24d3c45bc43120c60c9482a41479c1e0084023904900d6037482d846d095202b405084271042125496681f703f6200488090450f9a087c9a08f9b058e414a02ed05f027601ac06e905b08da12a4056805d106e0274400850f092a1084213814680bb050c25480dd013e34e40238e0f019a24e41f8805d0b4222dcbe183af09de46a249cc5a1127112a606e905b014634e41de905d07a60f1c1ef905520ae41841a484a909de45aa598cbcb20b112a606e905b20ba0f4c82a83e11c1e00e41e390570692027c8814147a26e416206ec0ad01aa03240678ebf1c1e00840a39063166212a402a80dd154e5b6a254c14720c6033c70784a920ba2a9e1ed83e5079e4154830832520ad12a63a0874d0e7e485c0678e0f01923afc01080d31f9e035482480ad1a7212a404c813b027204dc82f90531f3604649a59479056a4114564905925fe10ac8038aa720a92dfe27890568953034c7e780c91d7e12a459bc1271e5d12a682e873f23c6051c83180cf01923afc0698fcf01aa41240568b370952415c1588b7f07e64154bab905f179704845dad4791f352dfe9048e0f008e10048938657208a262c57381210a563e6a5bed36114cf07ec4c6c657208912a60a39063019e03541a884a929321b847799061000e299a254c7470f5a051c83180cf01a63f3c0648ebf01aa41241f684a91de6195c82293df060e263259bc7410e9a033c70780c91d7e035482490593036415c15883ed07ce3bcc82a842b1c7650c46e881f703f6170480394d920892cc60678e0f01a63f3c546c10320b9051e82e8a8d20aa03548248241019e383c02380c91d7e008403580d31f9e02b41ed90470e7e051c82f847b027620da0a3c0cf01923afc0698fcf151a4154707802107b6411c0a381211f35051e3a0874d0e7e2a3482a80d52092033c707804701923afc010806b01a63f3c056814728ae414c564842b15e351e482c4ac980fe07ec9a59044828f02b406a80cf01923afc0698fcf151a41540a3809f1a7211e423a905720b20d440938f2f09d64a1a0a3c7470f5a1d043a692092092090470780472202401c6e882030856048413690591f36051c9f5947908f6417a546c0d5209209040678e0f008e032475f802100d6034c7e780ad1a722a3482b847920ba0f3c823873f0e8e515c41b87ad20a604ec82f8aa7200e080c0a3910104d92a9e04f82a909aa4c6a546c4f1019e383c0698fcf20ba03548248241008e032475f806b015a417c2c2847b0276027453ec1210a1e299608d8f9a948f2004a4949fb9a021c121c1c01d070611724f3ce770b620e7c0f5916f071e2a824e2cbb9290126feb8c87b1231e1ef47c7963b1f69265e0a887d90ee20c449089514927f5b8497e46bf8d7e31ca492d0e31d5123ce0a68b3090a70a5c9de87b90ba61f2e40894fe8f930454429464f83b623cc28c45d58d82))) (q (ReplayFast.packedGroup 6 0x3f3c00680dd02f602947ce813f247105ee0618fcf01fa383c218817b03ee08c43a88809221a1604942417b81863f3c7ce905301fa383c0238431016a01ac000817b100620043fa827d047220dc10f813d20be4ee45788f9a82f744342c0815c827f414c03a807700f25b9c7cd904508ba0adc48840dd801a383c8248ebf01ba10c43a787f7100a21b49e681fb20c6411432b983d20b10376707920926be44040ee92351e5d003675f8431005603740088037006a401c797813f20c217240bd90492f8637443bc874f001a5d020bdc4310056030c7e780fd02f61f841b884cf20b905ee21880b501863f3c40284950b02454209fc00100ce0fc482e948b20ad03fe3b0810881fb11bc23690632e16417a06ec00100bd030e5468e0f0002417407f92a91e5d0266033800181323f3c09f8ebf0186383c00080fd00bb4ae47974001827e3afc0618e0f018e4124000905f01323f3c06e905b095205ec822805d0436440460a989d0e9105ee023806f04761f4202ec13f1d7e030c7078047018e4124000905f01323f3c09d80dd20b6161c236805d0d6a1adc05680a11a7205ec0fa8db705863e6c829806d0612477209fc0991f9e06bc0908a648133028c0508f1701a23afc824813f1e5e09c404c82c982463e6a138c2710e9e02840518f171d7e032c7078021035e037482d80ad04622aac03f905520b210849f64271827e3cbc05080a31e2e3afc0658e0f095248249b181dd8202417209fc0a101463c5c75f80cb1c1e008406881af0002417c02e86b70952037482d809f1a72046c7cd813f03ba09c40b89287067e0b2477981a3033a17042f081f720aa10c4118978b06d90b2602e827102e202840518f171d7e01ac0658e0f0042034482480dd20b6000482f846d09524d7c70f8741047e090411d874d20a6418c82282c303ea195c0fb8aab20b109c605080a31e2e3afc03580cb1c1e0084068904901ba416c000905f08da12a4880900726be387c1018741048208ec3a69063208a2aac32b905883bb034482480a101463c5c75f80cb1c1e12a406e905b0082010c880900720aa4d7c1019245046106be000805d0d6e037482d81af1f3614c437f87030aa6077475f812102463f3c79780cb01a24124138804100864404803823720aa080c2188a2884e306bc7cd81dd1d7e048c7978001294603e20eec001035e528c7cd80c51f9e047cb2d8f2e835f099c02e409980ba1ad435b80a11a7207dc0fd81ae8003037482d809920aa00040ee8e0f18c21cfc8f18fdf16fd07765bf809920aa030c75f80dd20b610c47ef81dd0fd1000604c905500ba037482d84f120ae11ac82e82a92916414c0008ebe8133037482d809908d62dfa0d7cdb72089026604c82a900b9026602e80a30142027c82980011d7e02647e780cb2512412411f81af027a3e6c133c28d023106be7078021209201ac02e84a9015a49949a7910102e24c7a04cd0530132383c01c80991c1e0334824823f00023afc035805d0952037482d809f09e2415c881804b067e107a04cc13900023afc035805d095202b4023802120ba411c39f8837292204847cd82c90231000625480dd20b602b406180c7018a383c8248fcf061204e482e80990002099a04cc5890206482c823405d81ba416c02e80991a7211bc235846920c6415c82c84eb27c102660d78ebf20ba0c8470780c51f9e040c06e905b0b12476c04c90550642383c02e809f1a72008c0128f2f200e13b45ed4267808e515c5234099a0ba0c8470781af1d7e03147e7810300ba13c404c41afa0ba017406e905b035e4154133948b16fd099e0d790550626027c05180a104ce3f3c94490490642383c82e84a901ba416c9b193610e7e1d240fd87db101241143d490630cae4ee482c41af8626027c05180a104ce3f3c94490490642383c82e84a901ba416c138936326c21d240fb820303f6202480390450f5201140d090630bc2195c0d7834f88d24162138c313013e028c02e80a104ce3f3c94483211c1e417406e905b1a72040479784f109da0d3c943827120ad0c4e04f80a300ba02841338fcf251241241908e0f00d6011c2ae84a901ba416c0568d370842109c21984350862416482a834b2f520c4c7cd85f520c611bc120835126c61cfc3f988370d0219fc09e870e86a30c84707905d013e34e40808f2f00863d7c1a845f58842017406e905b084e41642938d3927c10d4604f80432dc5099e1908e0f0042417402e84a901ba416c2c490470e9220240908f9b06a241542fa8421084e099a2fac4a901ba416c056849508d22cc21a8c3211c1e417401084a9208e1d2440480dd20b6162402e8b5516610c86190905709e20172190c0c31d7e417402e80dd20b6027c69c832120aa00e41a88421084e4164293907a86a3037482d80cb1f9e417402e909d100607763fa80c31d7e032c7e78a7d03b90c860658fcf01863afc06e905b0862500c84e4271a092401c13892451ba1099ebd6905883bb4f0c59840998186383c82b84a9015a009c02a873f01ba416c8f18fde80bb037482d905f013201720d7c4a901ba416c056932f0be9051e82f80998b06417202ec0dd20b6417c23684a900ba415c04c8ebf03ba3f3c06580d11c1e412401081af20b2109c0a3882104ce4b320d7c0cb1c1e034482481af01ba416c23684a9015a0c8424a88030e9a) (q (ReplayFast.packedGroup 6 0x14c39f8745104e206c113932920a9089e2c08e0f224e143c2ae8079000a3cbc011800d0002089c93b906107ce415c57383ab0ace418c0a0929520a5027670780010626089c93b8ef31dfa0f9c14190571d7e02740ae8f9a8627160482e80051e5e008c006905507b6133cac342c3b036015210fc5550725086e22380011dd503861a5803907ea51d204ec47d0b0201e400081af1f9e307c11c809d02820384829409da0ba01ac23e8079000a000404e80af0166383c8248f4525164e4c83190530e124aec82a834b224e10fc9289747136d027623b804b23f202748fb850f2eae449c82a41af800a2cda0aec00502463cba02ecc6124c22d52002c00500ba044673180f481fb009c823400581fa416c002905720ba44a470783cf01fa416c8948e0f268e3afc021800d26c61d1440d8111099203e2088d05d00ba1604006850881fb001482b905d001a00041e380fd100a4824088905902ba3afc9b192a91c1d057622388c081fb001482b80fd2a6641741e3846b0922010c02e8581001a057470780bb035e125475f842126c65c5c1cd87450806206c2f080970a19044682e83c7022103f682b905d078e11ac02e8581000203f41a584c120b23bac75f80b5043503f626e84c920ae41741e3846b00ba16040068509102a20648f188052e9e4164279856d090e5dac9f784211d7e02d424a40058086000400282c31c1d001602e800520b60f9c4a696b309ba03f4afa821e81fb0f9c23f8001095d00160028ebf0042417402e8581001a03f4210842720b244dc8ed846d0ada417a07ec00d20ba0f849b18749101202bc02e8581092a11b4237846920be418c82c947900f22df47cd9049024203f47e74005a0ba003400088c1268e111c210905b20b211a41898e0f01760f840d78805100648243fa8055000a1032189c04300020b0e1f58062835f4d1c82d80011182417402e858101760f840b1405b888e4164234800d077a0fac1f48e0f20c202ec0b188051002482441b805b04720b0cb5341a187b641720b1c421088e0d3c24a40f387ce4d1202ec05d062600040798445118103ce0798e0f02bb000495440f38626017423e816302ba4cc41de8ebf001a4d8c3a0874d0002401c258842126c23744aad928b2091017602e80f31d7d017602e906104f2000495481af02c61004707905520b20d0c18983bd001a4d8c057842b0e7e4d84a1987db03ee17042e490070082068482281fb1cca412483182552539017600092a91c1e41641898163077a00341f6905700ba03ce01d80f28643383c006805926c63bcc77e922d1d7d017602e8ebe86270c4c0d790548627417482d800d00020c8482f858308da4aa47078c610e922024189910c86430d6c0b1800125522d4a189c001084210c44608ebe858748ec77e421f8c962fdc8304163835e058c82a905d1c1e07761ed82b081e7057407941af82ba5aca0b1c0012e3505760d7905d02c6416c000815d07a60f7c1f0905520c2383c26e84df09cd057682e816320b6057482b81af001a13c482f858313c9057682e816320b600040ae905d02c6416c1e381af001a27920d7c163035e077482b91b9077a417482d84c9001a00044608ebf043e41541fb8e0f2816206c284815d8b1205747e7421f9fbe00ac218890e83bb46e41de905b0992003400083f107d2383c82a92bf004e318489b88c10e8241646da87df03b906be0b191b9035e0e1410f96410dc25edc830421f82c646e410f81afa0ba416c0069055080a4afc1fd913720b2108c4f68589035d099e63084230686507c3a0416382c612ac13382c320b20ef482a83430992003481784531d7e00ac215836b0fba1f948f187492e9e4d8c82b83ef1c1d0b0e0b180010585099e0b1800104ce0b0e23e84b084cf099c1fa8e0f077a058c00084ad20ae417426490590586417c24084b085870d1c0068da301863f3c4858ebe84e32c7c28542678956058e000816320ae11fcb0341dd86860daa0b1d45320ba0034228843f1d7e41648948e0f01870f3c02ec34708e250b49b1400d8002030c7e7800d20b6417402e81dd02c646ac4f484bd28b2545a0eec1dd1c1e4174080966b1e5d0176006905b000209c4250826700ba01d4070c2fd02310176161904901863f3c0ee8e0f001a416c13884a10002099c12c90450476166482f858120ba0404797805d1d7e02bc0238f9b2052038482c949518ad099e006905b01863f3c138859920be128c2c082c320920774707805d1d7e02bc0239053055e5aecb5e823f04cd0b0e0618fcf001a416c0008271094612849458f9d001a416c0618fcf0b32417c2c081dd1c1e017475f80af008e414c15796bb2d7a5244133c2672cea44dc7cd80e120b109c60618fcf000205720eec00d20b6030c7e781dd0b32417c82e912920aa02641fc83ef20c2415cbab87e90fbe48fc9518f2f2e4a401a0eec0c3035f45447e7405da42a01720c8cd4f2afa0642006c00d242a077202ec1af00b9077600680c31f9e06bc797921d0076242c70781dd00024aac079858f02b9077600680c31f9e000469c827103ba3cba138c90b243a115c22c9484843f000430e421b884e44f20d7c1dd1c1d05ee9b4877a801b000400690550c3a383c82e81012f623cba09fc051056103763cb9518801b000400683bd07ae019c707400d9d7e10c41ad84910186) (ReplayFast.packedGroup 6 0x2fc007905908e604ec03880051e5e02248fc87552402047c7cd808d00c641541a48001035e3afc0319055007e021c0fb80730232007416782b5058e05949219044811306bc75f8073000208e4045808d24f6418c120808920910236029905b20ae02341e3905c811b003c82c834723ee014c79c905a8117014c019905b0b0e02fc0079059100a4552044c239035e3afc0319055007e000469c824d048e414c822808b042e116422b831504fd018e02d8053035e3afc019905b0b0e003c82c800d00ba53aa02dc03300a6416c2c380bf001e416423980051e5e0ef402d9055005e0d0c2118495100a1f84ba5905c80b7018c82b8053035e3afc019905b0b0e04ec007905900e200041f58e0f008e016c7754063877a014c0d78ebf0066416c2c380bf001e4164000834700c6415479c91f7100a0382031c00f20b20d1c019805320b6161c05f84730846125440291f71e71014e0028f2f023e3e6cbd2805320aa00cc82e80051e5e133c2c2800d00c6205404483bd0a11022682e8063102a0014797800f20b200cc029905508e6133c2c28343001a0004604850910520f043fa9057081611fc9494063801e416401988271811014e00280d91e5d00ce82f800f20b200cc2388b7e8067417404e906300662a9c70781af011a3afa019c09d20c6014c829813920ba417c007905900e2001479780010066383c01180b7016203ba019c09d20c6014c829905f0002018c04480330163270ca484089a0be012c5bf4063817e02c405e905b1d7e41240398f448067417c04e9063091e014c829813920ba003c82c8071000a3cbc006800123f220dc3f08773035e3afc039803301121084055825520920c240ab85810b12018c82d912507ea415cba69054813b02740d78ebe81df011c09b409d813a415482e80ef01e6023470740f380020f841e7905b20ae11440794137a396411a077c09d20aa014c829824d20ba417c2789057009603bc9a3905a81df003c82c8071000202fc2c497c5101203860b18eea813b014c829824d02724174007905900e2001479784cf013a383c0938ebf011a03842108d4e81c3003c82c8343000a3cbc017836b0fba1f6c205850f023e299204ec04707b602dc8e580fc80a7417482f800f20b20014797800100a6120412c904501c2415401784cf06860274707804707b602dc07e873f0e8248243ed87df06d610ac75f80732196418c1798411026e143c7cd82fd023902760028f2f20be03bc831948d013903be00280e120be0004029848104b2050c077931500ea01cc74c40ef801e416482290550002412407783f92296401c97a87990ff24a4c73240efa08a091c82e905520c20f64077905707de0ac2077d0e10be25e12070c0051e5e014c06cd347013b049c75f4053a0ba0014797800d20b616240298e0f0046476a029c1af1d7e417482d8589017e417c0079059000a3cbc046809d20ae014c82a8423044e0382029d05d20b6000482f81af1d7e01cc8659063011a02fc2c4809d20ae003c82c834701b241841fb805281c3108cba640d981b24bc2029c1af00a503668fb880527e9027600080732196418c0079059091602ac11c825320922b444038693105e415433f834907d64c3a046c3bd2379014e8de8ebe801f038475f800f02ba3e6c0028f2f023e0232007c00f20be038475f905d080e383c02982250172416c8248445013a0a0c82b83cf000a3cbc0069347012e415426782712ead02369528fce801f003c0708ebf011a0014797844b089205747cd80011a72047ca428fce811b001479780e11d7e003c2239055088a416ca26842102ba3e6c06c8001010e0014797905d099e00bc1e9800d006600f4707900718c21d043ef875f06e25624077400f81c23afc000808d000a3cbc0b09055005e05747cd80d900da038475f905d001a00040fb821b006600f47079007008e0f6c39e823903ce41140b481df0f2648240078c6100aa0d0482d809d20ad086e0708ebf000202220b0c0e104363afa0aec16102b9089e3f08805213905860708ebf080e058482d8225006641742c1846d00f2001479780011a9e10842239055005e133c1e98227092a20148fb87e12eae0dac82b833f090a04648819236844f058482d8407044a02fc1138fce844b383c05d805282c3038475f8407000234e4222816120be0bb42928d4f296e383c02980b9016e41247e786710652089496342ed81c25d2475f41618a565d22070c0e1035e3f3a0aed47920bd038620380e102c2417c0ae8bb481c30384176809987de02621a7c00130b5038682b80e1062741740028f2f001a0004030803920aa475473040e1a0ae41740028f2f001a0ef417680e107f2415483084cf0626417cbab87ed10360c8e003850a862716648a842ed800a3cbc0918f9b044f51e48ad91511b9247020b0ce0f015e014a04ed05d000a3cbc222913724a25f9c1f383ed07de415483093511c1e133c05c90490506401c6fc85c914f5014e82e9059000a3cbc7078023001a014cc55905a80a74174707800108fa014c258847d000a3cbc011800d000234e42108445088210fc2218ebf20aa0f6c02a873f024e048c3e38fcf1f36307c0b08239060e0ca419181192092414c15a8b7d02820bb4384906280a741747078053094610fc0ee905480a7160482e80051e5e383c011800d013a)))) (q (q (ReplayFast.packedGroup 6 0x1c5bc86d7166603841ad8869106a021c5a0854309ee19bcbed85b716d6038c3f58b4c81c712e45b240e1810e2d0427b8b5d000e1b5c430880b16f22cccb1584c317d216dc04ec41b16d5021e04e8b33010e2d5c2a280970302001c070827716b9038604e809701c2184c15840e1810e2d5c04e8b33148a12d4060c14d1379021e0438e690aaa261a043cb63013a2ccc4808087257e0d6c9e88a5716b9021e0608b4d010e472459185071379021e04e8b330a7e1b9c3678b630d962b3c0438efe818303045a680e109b2038c5b586e5000e02740708197166603bc0cc94cd295103be0608b4d01c603843368555097e16c4140841d013a065cade89010039038e00380c1169a12fc93697810a2a54fc36b810b05ba4a445848861050a5cb2070cb5d01822d3425f800701c22c6436b88610f7e038c5b5926d2f021454a9f810b05ba4a44bc88b0881c7001c0608b4d097e027459980e30b561a9c948828d161221fc86496ec81c7419c88d40e1813a2b3c0608b4d16662dec5b5854d295503063078b6b20f2218c287809d0d760304249967e8183183c5b5907910d61f64431809d0a1e1aec58c967f137a052c87a830d19762c2204ec09d11562d5a04ed5ef16ba03045a686e7000e027436b8aa310d2167441a802d149a02ec5b58f131379030e08582dd280d0306060859d0ade1a42060c0c316d603045f48b188187030c5ab907d29c6036600391ea8187151c04e94aa818303043078b56818302ec04e91b91646026431786290c422d7472c8b6281771aec21088fd11fe1c1c38f872116ae2c6405d809d000e1b5c430886910d61dac41a87d90a8e0544b8393d90b220c440a0823f08da03043ad92a70eaa1f3c416874d05e23d840a8856b236604544de80e31f42081c03f40bb8e0e1bcc37a87210e3e2d5c9c88ef501762c6426180070dae2184434876b106a26d485b40bb963205445a088fd11fe2d3400386d727b22184434886b0ed6202c41a87d92c562b54b83831106b6124423680c10ac608fc232875b00f61f3ca8d813081630634522409d8b0246e4861409982a24f6436b82dd05be21a2046c66d2cb21c4415c408b8d96211c2ff4089802e01dc0088079034a19c43304087b0062da2040c5572a59018e43d8b1c80bb268c4dc81871325016e0cf805b15de2d74159806280b7020402e819f0316016c043864b056640b2043caaf2842566404388611f1a036c1bf80ed15b9021eacc92210da61b5c57d89792372586a02dc05d0102021c0c5819f04f6022458c818d00b5022602e80812e29021e5118a448103001c02e406384f62b7c42b8a9480bb067c49d8b4704f6016e159901680a71c84a6440339e463d040e58dc0801f003ca5d402f805a5922011c48d09060fea007d351006e017c04f906501422ecc9d6838106ee4ed42f1817102de296c36296451531001637082a50dc2336436d86f3001e008c9d686f70e4a1b14017803700be027c05180cf20ca0fec14f838106ee0014b228b0e805f17b42f383890c3a027c8324023801e100c9d68cd92ec610041c085e916021b6c379802309e6130c8938ce4804710041c4838108061b1424084b1013e4ed483284ed2f39003e00786e10d8a0a7c525400f8db6336437983b1076a4d442d88839201900364da8db0800b1b141c485db0d7238a49b79102800300cc7e780050842000482a805d00b60f9c82d800f00a64162002c00d005e383c02d83bd000a3cbc011805d000241541f3905b017601543a48809001e5ddc82c4001a0ba016c1de80051e5e00bc707802300ba003c82c800d099e099c82d83ed00021d041904001800a3cbc82e84cf001a00bc707800f20b20d0c02e805b00460ef4133905b07da41841b7900700021f7c1b584210856557475f405b805e383c02d905503420034002805b23aa3cbc82a905d099e278202dc06320b6003c82c805d01020c948318475005e383c82e83e1010e417c2c1805a810f13c402e406380ba000423f84af000201740448ebf001e0014797844d09e213bc297806281030204043905a811311449a2408780ba44c423f906104f20014797802f1c1e008c007905900e2003400084f10156417c11c8473010e414c0a0824f1e8a412477980b923d1021e830827900024a5492d4081a0c20014797802f1c1e008c02e800f20b2003423480bb07c601543a4880909e2051c24d402f80ba0d3c82e808120b601740079059000a3cbc0069055005e0d0c1e98423099e0dac3f1881b010e0fc41919060810f00147979055001e4164040905b0846417426783d3010e2a045f04087800a4752040c09900b9018e08d82c880bb415c0198fcf001e41640028f2f001a017482d806322a2383ca11802301760b0a031c05d20b600cc7e79057001e41640008d390b02018c0408ebf016a109cc0783bd062502066a7819108ae30f2031c05d20b6003c82c905708e2383ca11805a80bb00cc7e7805d000a166c79790fd136901760198fcf001e416482b8347000a3cbc006800122a2383c011905d01860f3c75f974f1b264d1c3f687df20aa206cba684cf0842142caae808080b700cc7e7800f20b20014797800d004602ec02e805520aa1d2440484950842014e213928f1d7d00ce00081af1d7e018c82a803308423baa019c1af1d7e016c019804729d500ce019805320b6) (q (ReplayFast.packedGroup 6 0x3b821fac50309fa31621f5d10102590f8e87e86f50dbd0f7e2d8831c858f60b416340e781ce23ca1d5c671167d0dee1c28ad286b312f41ac40df8a92037a1b8d7552cc90dbe393848881fb0f6c07e436d8a7a3b9a1b0c5bb22f90d7629e96f086a303045b4400b8d12002a1a7d6fb2cdd0cfe33896708653006cb074323877a266a18ac6112c7d081607684b9022a248cba2980c825b2654522812d14c20394102412d932a46ac096430986c20ac2102c309040a22ac53f42058612052c1028a5312322e5454e8d9b150d08160a5830906461f4c18682dd0a960c1c096820505321ee454188590ede0d740978135051a0c52191c54b025a1ecc40582950d461aa470a84d32ec62a5427e863f056108162a5830902960c1c0968311061a0b74541885906ba0a3410295e52b4604d418ac10b29065014519420584ca06041028314864303d4a7043099522151c183815f02960c24529828d06420a643dc87b30ede1f4ca729515234a042c16e94051466520c3738ce924fa2a1a190c28d0a8e0c8418887d30ed61ecca729515052a042c3519483218228ca190c18104ca0bf418ad45d14650c260a5812d1232157c5f68a9d17de2a1a17ec54704060814afc412d9536291407282fd14fe001c1848a61029604b454885470a0a1b5c44893952bd610944358665040a294c0c08a3305ae265a096ca9b025a218491086d312f22a72096ca61148a2a6c3b587b305320a540c0869d012e1b4c7fd842110d61f64188823f112604d4096854102162a1c25f978286132a6c52280e505fa29fc0038309153a0b7ca7b886114a61dacab3810b062622ac548431381ca151caf3430995360bf453f8007277e1574933860f15210bf65228dad15350bee2d786c50cea54dc10b828d21e10bce87e86f50db50bc61718b24826f0a3409b8a9285db1aec51f42df800e4882167d39114363162046c11512ea47ea029c68700a60232165c6c528550b262d39826858f04dc37142738b620e7c0b78a6d2eea09ca161cb9715390a5e5a28994850707cc18b4125808e0492140d1bd00ce5c0c477427f925e487a13bc18f04d23a3caac4271994a0b8c5ee42679996362c1e28d82849f0b6481c424da1f6065a123c71d2b720bfc62140058c7e0012120c55723b108e6b7092b0844f48d44a1422581da1afa10dca0518a213f45fd4217adbe179a104c5b30bd506be2a681a58cd61cc20d0c115137d064649d8d2280bb1f5402e41718e0a1ac41654169898249c20b1c54b0da10586104829682bb2d0c98b41578a5a046a046c7210d8a1a1c17d808d2241051e3678107032d03ce00386d28183021c5a08147018103be48d81968183001c04380c10dae218440580ee81b31b1447240c1813a038406c80f316d61b2404386c50cda055c16c8a511dea465c430880b16822ccc2a494ab01822d5c4da95048183021c5a080e1166603cc5b5809d01b21b14336815705b229445ab8ef50d92465c4348835085e0304a7940d9810e2d040708b330a9203cc06c8b6a82af03cc5b5808716820384599854902ae0366a6680d882af03cc5b5809d01c2065c48081371612055c58c80870aba21fc2b68ef482af240404e80e1032e06640cd8aa1010e2d040ab84fb1cea0ac20abc901013a03840cb8137033603cc2d886c513aa19e4b6996e281e7027436280f30b6215c4b2240f3813a19b407081970302021c59989011dea03cc09b94cd155e055c11588e903b62d8c00393cb10c201f4b4a415792020274070819701e604dc55794cd010e3bd45ab85b10cda06045a08b330a92101c0ab8013008a00dc01e8007148a01f4b0f8feb087232ac3d282b11caa4e9c0e2863719a9055e20e8901013a03cc2d886c52c32591209bc5b1076606640cd841d003903ce04e85b101c2065c362890101e61bd4261857b2c8a1c5c89082c516c614dc365841d026e066cb71413796121ba40438ef5299a001c4e440f3813a2c243748007010e3bd45a080e1166615240cb89010f2a1074615967881c302742d886c5120239dc1c7837b2dc502765ae809d16ae4b6c07982b101c22d8caa58087168204dc0a3c4ff137904de4808b5d013a2d5c96d80f30562021c5a080e116c616b4430883d0f5e2ccc2ab936716d61b94251886b0fb2207c405885f0d961aec8798b4d2c5612e429e835b0d560a14337845b080e3e3c289810b0aba16848e0814316325b54ada8b0921822aba079c087168213ec1b286d710c2202c90c962b21e62cca070d2db013a2d5c0438b41076a26f427f86d710c2202c8ff80ee81770b8c584409d813a02ec5ae808716825a8c5bc8b3316c6552c434883510c2207c40584f701c22dac5f480ef937a1d74a2840e18312021c5a084f701c20d6ca78962a81772d745b1954b10d220d4430881f1016021c5a096a316f22ccc2a184f70b021b3c05d8b6b0e521b94ada8aaf005a03841ad962b098626cc356917a81c3021c5a0854309ee16043f5842c81772c640438b412d462de459984f70176026204ec0e1000e021c5a084f716ba2de436b8b3310c2202c2db80ef06b658ac261883b013903be0438b4109ee2d7436b8869106a21844058b791666150c07793f306ca12dc2c5962a81df021c5a084f716ba1b5c43587d910d220d45bc8b1911fa23fc0a8970715aa4f647d8831081c3021c5a084f716ba) (ReplayFast.packedGroup 6 0x5ee03c8816811301843388043008200ec9a680892372156485f8465082a2e02044c061006a010c044902f0dea0a7c36f4089806a0a340308043008219c435a93e5257e025c5ce934d13760a1406d90e923322da2030d251011200d414680610d6a53ec25e87ab228219c44dd91370cb619e48ea8045070e481c192809711d20bcc5ce90e9298221c46488c7f194a1f245d5408980c2022402291d481130184044803f23a9049632e81e10cc1022603080350ce200b41d5823723aa004425e838700720ac4279829f25364312030c035051e00b4338808929da0074092834906ea1ad4766865b02f64e648a0809705d6057c158944300c10dd614f83e285d700d4147802d0ce20224a76801d024a0d240bd93991dae45048d5837480c319c41d8806105d50ec69cf933c80c346f4815806086eb025c15884ab00ca2fdc32587371905049601a828f005a19c404494ed27f1022601a86b5011204920bdc37523a90226c168088824b00d41478125063e068a092c035051e4fe2089d5bd023500d6092803522824f242de85b10b7e39a4338802d097a475498290fd0dea5444a768097003a0e1c0af85b109564f14a218605035a044a092c035279216c42df91d52a2200d48ea84bd0ce200b436394ed024a0e1c83d4125a35600d48a08e69279219c401684bd0d8e53b483d87ab0b6216fc338862b0c8e06b41a68c9f024a488c11b8655237a00fc69688db1ea60ac4ae38c2d14e6189454b4125869a37544e384ab208239ac84081c10259044e4e38ffe806b0ec49e485bf0b7a137c27385b11cd219c401684bd03ee1b1c0bd862b29da41ec00f8043006a00ecabd934d212a0eac91886f502be046432a865908561b7c55682a3025a271409281131bda07047eb4113897a42542858e191fa23a9c089933f1fa5142e02481c11b4e37c46e98db31bca092c09e94a0824b3e0c7e38ea51bba3f247e08fcb027a0924092442b812e057c159944300023f8c7e28de31fca3aac0e0842b14e5137e01684bd0d8e137a1d8d1ab279216f42d88e690ce200b425e86c7076205ec9e3864729da41ec021850997620ac21d8ce690ce200b425e86c702f653b483d8387006a137cb90864307621002273c671005a12f4363880f03da4ae4943923089bf19c49c69495250e491c07843af83162bba19fc6c514621b52154c5b32d5d09be0e0903482e760b404fc09f131e0cfc17f82a90d8a004c0b9801b2dc6047417c809f0b6a458430982a309de4cc40af8e99242a09bc1fe42a9867e027c15443038d961b4c43088670f66212c75a829285531b142d883af06060bfc15492c9164213bc01b899d09bd109e2138b5689bf00540cd81f515310ebe26192c8867f16c419f438597ba5454648433f813e0cfc0098037008247541c287211a5a4efc5f4855d2cae0604362800f2d8a310c35c8285075e0d4406e8a1d18d621bc63f43af850a4e4400387970dae218443487b3106a0a4c4de8b570b1a050c14f8fe8870b01048ea819b00261b140c09657001e0ebc00384df0f2e0e1226fd6e52c5e5b1438d43af84f6010401b8b470566427c84c8f411c4e133c08089fe870b1b5c43087b307030a1426e433facae0cfc04f83af2d5e131400d8381070a13ca26ec29301810e16362809f075e5abcb27828d2cae15ec08e94950566057c1c292151d310e161fe92831d310e066968657033a31749df87210d8a0b64b90867504660ce40629132867f1b14881801d0d7205b4b7284ed277d027e19f809e86af0e241bb91030d8a0ed431d836121e1027e1c4837722060e04b2b86c50b6219b4b7186b916422a641ab81750d0e027cb72433f87120ddc8819657070a53d49c883810d8a0b7417c82ff09ba5b8c590833f153205bc0f58197173a55345a3912313ba2f045e9890916350cfe36284dd07120ddc8818b212dc60be419f8c2b04f50cfe13d802d067d13762ed85d72975027e39087191c9e310a007c3b5062a18eca8e837707120d840079169276a590404f84b0896b011401b83fc895b16b43138630895333cc382449b82da281a24ac931029a0172245c5571e9e19cc140448987260e6401f8eda88eb063c239c6271f2911b6313927e82271324367846d08e612240a68475022512265ab818f1865044e5d18de71bbe374c6f68da71bd600ac024816727ee0d0c089872a88eb070423a8fd11d4e3e147ea93fd09e23f6223ac1031d8511ce4de818f13dd11b66d981c1004a11b42398103284a411a239cfd11d4e10ac7ea446da0de3ba483f446b923a2d5a1f0c3e1056111a61e782b088bb019c03280a32829116e2a4818f0cce0d9c4294023804642e222cd21525e608da229c237006e4a7a225c18f2b0911169c989ac888745e45d044419e5a36f40e581c51e3d10e612a8b06886b236c0964433886626640a889a08867052c560442faeaa4f1c8ea442d8dde319c3dd9800884f487c5d042458b623d7452d8c53127d048e134805102aa076439c878a80e701d40398fbf1dde09140918f7c848b434403b9097054a0a8c12280752d8601cc77792352106410c53592ef25fd109619f801c88471a74079441f934a1b0c2ab8723005a40e220dc54b01da10460c782990f061f2c3dc440b880626f2202c6c10fce458c377826503021f14466822e8807063c09642bd857a065a1fdc6670a8a))) (q (ReplayFast.packedGroup 6 0xf8c003885f221210ac43587d9129223b440f87b3057e01b403882bb03020a4ca1086a90a171bb428c43e3826e207c3b5806d00d6142c0708ff907c5142e036876b00d6158a15dc4df0576110a070c50b01c20afa215c55f085606042b5850d0ae306043ce84df00d601bc105c43b041515ae3ce84df00d601bc468820b04d222ca2afc79d09be01ac4b7855f11a24ecc459455f92de1e7426f806b00de143498c93b31151143628588ca88571dac036806b08561e7426f806b00de143447696cb1165143615f8197103e01b40388f8f0a1a3b1c4ae450d930601c4036881f1f1e0afc0cb976912b904de15f84210a1a157c09b856b032e25ba2b5c06d0f3a1dac03581810a263fe44654137884204dc2b3c097057d04de2b3881f0f7e01a4036806f11ee0f8c36285b10336066409b8aa111c6198c16045678a16157e21087bf0f3a0afc034894f032e060428988d111da536c09b89128a2701ac0378e108a1b1fec28986670842218c15f80070ace23b44aa855f2e2a4e442868c8911a1159e15f80071475157e15f86bb12aa366c77c89488a8714fc28c452d8302025a292c2df1305147e450850512c5137e26f896f11fe100c49a88ff00da01bca808189123d137e28f84df057e0b7c07989791305147e09684df057e259c8838e790562003c4bb44df89be24d228dd4db11d9144e038806b0cce48a2285c76b00da01ac7fc4443903e1efc036807107c6142ca6d84428a17207c3df891329b60f8a26fc189123e21843df94db01820afa221cf8f12290f8e036807107c510f60f6870d048910ae4658ff911a10f8e4768f8f11e10afe215893507c60afc46e43e387c623fc0c3812c87c723fc1f1843b84d204b21f1c06b00de082c3cf918b0532039445142bf80c210ec15f842b00da01c403583e311e2239c5ab88ed097205442e343e3887625fc1f1871d057e10ac037815f01ea10f44a48c591252226c0a880e51c0e3c2c0f68912887b10f44ab892b13a6227a21ec06d00e201ac26f443b857e10ec221843d0a82152c4a444438a8223c221ec06912fe0f8c21d85390e86157438e82bf0d8610f422191d91db9110e2a08914887b01b403894db08861f0c06d8823296612dc28d80e5113d10ee4bf83e30e3a0afc361806900da01c40358651087a155480587430aba10ec412851711e22454a6d84430f86036c3b781310286149221dc3e3087a25fc38e82bf0ee201b403581310266050c21d443d92fe0f8c0368071087a1da48c787bd0a163e3c28b88ed0aba536ca9a82ff1225142e1f182bf11e2536c9ed8914887b2544036806b0a590f8e15f806d00e201ac1f1896100c225547c788250ee2142a21dc0db0a490f8e21e8967057e10ac036807100d60f8c49585131f1e20943b88ff911cd0f8e21d806d00e201ac03783e30a82147c2a191fb011a1f0c25b876f0266036ca5989508a8725fc39186c300d200b481c8555122604dc371451f87c601b4038806b0abd10ee15f94d3085601b4037843b1256256c28f82d711e224548fd87c1231650ec45a451f857e19c44bf87230d8640e404085551282150c4a4443b92fe1c8c15f94d30d8601b4038806b0a3e10ec01690390aaa253c2afcf8f104a1dc4296cff911fd10ee2a0806d00e201ac35e86670abe21c443b8771231e1ffc09885170876050c2ae84910b41147e29688250ee200b4338897f00da01ac040851f0ac73fe4475452d80da01c47c7802d0a3f19c44bf87230d8640e404085551279144e2158061125110f621582bf00da01c4035843d12c224dc0a885c7097201844aa443d80da01c42968fa90ed2463c84583e392ba0afe21e82bf12060afc4bf842b1b36239c5ab8fa902a21dbc3eb8ff722310afe21e8983057e25fc6cd83e317420bfc88c43e380c225fc38e82bf08560f8c483891313a6225a1f1c5470ca225fc38e86c305ae402cb00851f2a8d0afe21e82bf07c6158c92880db0a25158e6cd8b572b8a110a1f1c2bf00da01ac1f18d9b16ae158c62c43e3887a01b4035895507c61f0c3b7850b9ff2240a1f1c43d0a150afe21e83e312fe01b40378fa90ed21ef4a6d82bf05ba446448143e38a1e10ac036806b07c6151c47394db0f861dbc7fc81332b8a24a221ec42b087a24d22b1c5f929b5150e038806b0cce0d9c5d387fd19bd10f621e86e500da01bc2a38fa90ed21dc43de91fb0a86251c2af891f058e25ba2afc6bd1399150e036806f087a3ea43b487bd23f615bc48f443d8ce225fc361842b00da01ac21e892d0e46153c805890711ce536c3e1876f1ff224a4928869101b6249c2a68132887b19c4372897f0a860b5c2b782c70abe25144b186670a9a1af4036807100d6216c37787fd0ee210f4099835b06ce036c7a98c588abf153ca96454392fe10ac2a18a831741150e17188ff17da228a296c42b126914962aa9793167652cc9a391270b46169c5d143f587ea0ac228ac0e918b1144e22189028a1b01b4037893d122627d4476450ba9b6240a273c1871165137e7c7881d1ff1110e86d94da885746ac4bf44158c165b121f1c92b126e366c49643b18d9e016a1d5c6cf000e5c541a84387937a45e44e7437588862d5a052c07700f20294053896a85d30ba415842eb9f6608ba16ac8c905aa06fc0e08dd7160615fa0f0d24f046d022637f81a329d9018604480f100c1) (q (ReplayFast.packedGroup 6 0x139400386d724421b3c285803b120a016c1da83570629143607986970d761cc48c584f7000e03cc34e922115f65814096450b800e529227bc0f312f2139400386d70d9e2fac0b9805a89cf25e4079449998364dec57e800f0756572c24c44e589ca001c3cb86d689cb001c910897b09c32fd436b44df826e069224ccc8b07562bb21f5c8d707562592176c6c722c24bdc8c984e4826f462c431813683c70bb434b86a3240900d601a81e2877f00d493242d3806a1262161c0350e5d01d614682af05ba001c2d7818904f601d431d90a10c3213841614075851a4dac44c818904f601d40cb94492eaa0faa03ac2b1031209ec14682af05ba4dac2d785e109de443c161909b2132517c1df83c1229642c2004c2b100120a3426f807500ee0ab416944df8c96137c0cb9449071e21d40dc801c80131834697828d26ee2ecc0048e3689bf0ac457c828d03120d445a3805b0d8a09ec4c0812d030e137c80b8c9f02da2ecc98d8e2728be42641ed860d07ba434226fc5ef0c5a1924850445b81d23e320ded6f30379037e1b3818f0cce116c35386a90ba6548c06f44d18a821ef48c781150c9e3ed2257c417175d113e0679129095e4abca2443018cd23a32031cb290e06018a091d1ab178e32045a6871d150e0c045728187140608342218c752cda048a221c94d05462162180cb4d1406083454380510602018462784fd085703a4163876102960422180c51d0a960c04627442398aa2f1a180c60f19010836640820d18fe0c04158438b85321bb43db884100e10c061808b4d2d2231f4b2b8c7b150e257c9ed8b9b0ad23ebc39643018602595c63d4301a35631d41c58c4f178e1c741808b4c871733643108b4d150e063c5e385c123720184617827b033e315469083fa8603274c501420d860208321bfcc75064f4b546274301a77e001c2ae897b18ea499c501420d841a0c9c5a68b9b05620c049cd838b084631ec1bf8b4c8847065c0c0842287174e6c4af8c2f0e5a19ac0cb8ae503020dec003831686032e6c5a6838b0e5a065c0c083010847487c3dd886b01e50e2e6178c750a8a458c0c0819718f60dfebef812c864f08341938b4d17360bcc143800700c2313c96a80ed173d0c9e1068b4d17360ac4a8e8c7d000e1b2c36988610f66487c0c080ee841b083417f8326841b0834179c00707c5083610682b1169a547463e86cb000e1b4c43087b301de060414c82f301b60dfc627420d87160ac41d8819703020bfc1468ae5185e2f1c3358173273603cc430879d18aa08344e543e3969a2b94b8a8c7a87170ac41c593db000e31ec63a8c2f16f20184627438ba7b605ca18bc6d310c21ecc90f82f317190c3e96a8a7686172704a9d4301a73605ca179c0ed25aa0a643ba8faa85bf036c17942c781d234920ffc02d087907ee0fd81ff040635220fdcd1d03f6347a155c2c700ce033485080a3237a3b646ba806510f6005481683bb0bde297c00082ab09de621a163d0c700ce033c86790d1078e0ac2160c3c105610afe1df82b0849b078454742119c3a397c2fd8e70841f5f64a6f86488417190c32485e107f9038627e82b081170d6c1ae40718c4e553a037cfb903da0b741878e8480db1b94108406b966a01f45584069a6ba3aea01dd6a9164d00d615f86cf06a200ec15f803510c2137c07986cb12ee01a43e9807106160b74268806d000e1b5c34e806b00de113c0c08187057a22e427b88b280e3137c21d806880db01a415f803510c2137c079869905be001c035806d12e621e4463406d80d20afc01a886101e61b2c4bb80070dae4f8c1d5851e80d30afc01a886101e61b2c4bb80070dae0b7c03488e127c62354282888c80d300ec15f803510c203cc365897700c24f8c15f803510c2001c36b896709ee254201dc2bf006a2184292403580d200ec15f8071030201b40458c8905be0a3401a8954811701c40c0806d00d21efc04594db00c2244a045c06111d901c6038806900761ecc15f8c8905be03ccad0890280e300ec15f808b01e501b6038806d103e3e3c01d82bf0ace038410582df12c1082e264806906020384221406980760afc034820f0416157c2b58571000e03bc126420f80d2083c46884e711d9083e15f8181041e03bc003803b049b1e44158420f8abe01a6034820f11ba23fc0c9896e841f01a43ce806b00de082c107866912dd01a63ce82bf0b6209340c08068841700ec3d982bf119604de211829281171efc3d9806d00de1a74160829311c501a626f806b00de082c46e403b91fe1efca6d891f026e207c3d9879d00da01c4035806f058e00ec034808b03020a6414980db0d523d4c18b8513041e142c4a0431780da01c4467854311a5022e01d856680d300ec16382bf026e025c9c1954280770b1c09b803b00d20e2c0cf4069826e1ecc01d8181145e0a6201dc1370ab20b1c3d98069071a263ca97803b0832207c3ce806d00e201ac037808a807715643d9838d2a5e207c3ce806d00e201ac037958300763d4c045c3172632022c469431780da01c44ad808b8a821462034c13709820f8c03487670d4e01a400e82bf000e01a411485bf062e1ddc0d489770cf2022a1f1c2c709be0afc09b87b3060e1b3c14a80db28d6016a163c061026d0aee1638a92826f217c88487bf00d204dc21583e3127a146c489856f05761c344a742bb857e) (ReplayFast.packedGroup 6 0x4cc48c8408381061b1436181810c960ab437e82530de20a9419b80d104a21b0c36386f904fa53b480f80dd1ae5020e15286fb0d8a1bf437886c30d8e1be46ba800725be31ac50e80e90105064636286c3033e064213ac6c50d5a1b0c31093ab17ed094e35886c304ea094c12896e484eb48e400c86c50d86016c55692b103ee09d436186c7076a0acc66e8d0f1ade35ac99f8d692d66049c8ef42758c962fdc24240198d8a1b0c321801884971b1436389f907562b62041c0f50951006636286c32f6e13dc125850d04ea35d41958d190632139c37d86ad0d621bc437c97210106045c7dc85790032339c08e81218242341a286c6c50d86269a27bc6c50d865edc242c2b31ae9092e12597f9090a329c363803b0d860cf443083511c2a3192242c24b0d8a325a125c6c50d865edc35686c700761be4b70811709ce13dc32b8da1090a4d6c6a385fb1b160e7493a86571b42092c6ca83bd0032339c05a850d1a66142cc3e8cca8a1b1b145b7450b82ce07049608e16890b12146c585fb1a8e14161528d7489ef1b1c01d86ad0df21abc419911d2532196a273c6ad0df201e603b80790cc1135649d8cea8983079cb708fac892b0b8c71741ff814a07fa037c28d00dd10960c78c8e86e716c424c800f10be442443087b3305a1b140168425030206641b944258b621264c16898f032e21d44f38424844b152c11242cf859e2d5a244c00f10c21ecc060921f2c290cd633685b10d9e051c324833480771b3c01d805301ea0acc0af89c529a9120e03b807926450fae1488dc287072b741d58c5e86e70a4c1428b2085eb13ecbbc41e3801e21843d98007032e06040f142cbac425524b8a953a8077014c16586cf00764f6c16d931100b500ee06093db1b3623ec00382cb012e06040f187bb10d600ea0f1c4e503c50b2e8088c89012e003c43087b30d9e0d44130c181020f487ca688298813f0d4442e8baa80e7067c21a405392f6027c039805305962fa4030855a813f01cc02986cf02e660b4bed8649153d014e03980530d9e098408393bf305a16c433986c50b86027c3249839042e135419f42a78b5e503c96e85e484c32fa4039819704c24c348df8a9884c301cc36282f48447492c09240838e2e123c38a407380e60fac4bd866f1a5a1a3c1308be918ba001c1b991b9054e0b64111853b094a5c8404192f903c2195c1c143eb801e34b4347886118ba09845f4870700e60ef410686e7012e0fac273819e87d7025c0c087b30d7626ec1e4884f159e487c17043c9812e06043d986bb109e2b3c90f8ba4872f24c42134223a71a4da411194ec854f0a9c155c9f901110a9e1d595d684c32fa47dd407380e634b2044c0c102c6317a039d7db2f3e098403980970112222434f93f1072e1b72044c483256901ce13097db0d9e06b403982d92f3e0a9c390867707920cac6ba9227273e022415593352e410f26039867704c20b6448683c9228e120c06997c087930984bed979f054e59741bc42f9ab4e1222130c0730d1a098404b82f926d25c8217cc07305b21c8417c42618d1a01cc33882610e420b64044972105f30be419c408985b2005c0088089176d0986390807305b20f2412a82608793120c03984e700e60b644ac938d098101cebcf8007277e25ec03983eb079213043818069092a5f445f54495833e400424a904289834efc17c872100d20ce21e4d79f0d360f2400a82a709820194a0843c9854e5e7cbed8c5d077613dcb8183c889ef0a9cbcf8c5d2fb60eec42a42ab855638f21f5c69b1a5a09544bd939f00e63174bed979f054e0fac00d83bb09ed0fae696897b273e01cc62e97db2f3e0a9c0c483eb002a0eec696825518ba13dec3e885487d7222c039c97b000e5e7c15383eb0a0201ca273c2d905f20dbc0558017002202249c682231f0d0c2e185933689cb533490f8a7089c34e445c242118be6084226fd20327cd136645781d4826f04dc2d7828d118a1b1424c8b208603064c180437da3321aa4798420986fa08221abd1431bf617b219ac217249501d6996819680131b3c0048074826f066456640d98aae0362079c87b2e0617aa043c00f10c2001c35d884f23d61b9c640400f800e03cc365922106ae0184007860f1cc6021c4be8af716ce5c5418f8c98810f0d5c007860f00c2001c9108afb026e0d5c007860f000e48840439715193904de1ab800f0c1e001c91095ef057a13640c08c8106ae003c3078061000e48842a08137156622540f1413786ae003c307808701e61a5c00392210d7604dc0d2c1a5188d003e003922109c2324c270835700c2001c36b92210a02141400789a90756285a007c33509c20d5c030800701e61a5c91086bb2bde0af400784d917ce06045658b2718f2137a19ac4e1000e0cd436b44e186ae018400386d701e61b2c2728e4d09c23004574817307563212270d7db09c11396270835700c2001c36b8501056205cc8dc869a89c3001c36b84e102e6403a270c35700c20ec21abc0070dae1e5c27383568933066ca7e819686af001c91084e08077001c36b80f30d96488436784f7093213dc003922100760d5c2728c810a7a31b2272c0070dae48849dd89ea86af03cc36580070dae4884634403b89ee03cc36580072442328401d84f709ca001c36b92210d9e143433280a518da13ec158805b062b0d5c9d3403b89ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4f60088d1f3162346c09cc2a51a45025601483bd02fa008c2f780110de21abc04a8cb7199632f466083f3009632fc1a0813d037e04e465a413d812a00a466583f3197e008c0be8cc1002232dc1de85ef027a32d49069814827b33041f98cbf0682012c65e83bd0bde1bc435781398c161c546668479074e47dc2798011196e120409c803527d632c465481bb1e2d04e624086fb0d8e1be409c813d196232bc069912d0b3214ac2588f372cb6118a04ac029077a05f401185ef00221b1437e86f10d86009404a8d5b1b1635e40e580b9047e015c39f874723ca1eb4c0a8d3f0c1636340d382531a9a362403b82571d760ce41288d10812b0094011817d0052059c1de85ef00221ab40a083f31ac635f430d9597039602e411f809504be015c07e80d30e7e367c8f1873d2f2e363a0a0c025004605f40148167077a17bc008840104ce35640e580b900ae1cfc8f191e5302a34f4305985f1b0903f60a080fc84cf00441a08267055e07046aa82a51a690abe01283bd0bde004402c873f23c647941d3809b08f234d43058d6680b30ef4008805700b2049c08092b919dd099e1a08025077a17bc0e580b900ae1cfc8f183a882cf0ef42f780111b32331c6b08d8707e600940e580b91b02015c1a0873f23c647941d384791b3a182c6a2809b82ce026a014c17d004e1b1436182b104ce1d4c158802700221b143638275196e32f4660823f00960f0465f8393087e11442108cc3195211c401480b30406444c09c81411962451c66442758562004436286fd0d861b1c37c83db079e35fc6ad839308a208dc67082030645099e6598d29079e34c20bec02302fa1b14361979882fb332c6cc83b5015b1bec37e86f10df20ac413a82af008601e653c89fa8047009c0088079015a5ff46658d631a6635f46cf80b9047e072c01281410046128c1588d9901fa09d48988d8a804701e401386f10e2e02b4bfe8d9f1afa05046658d33004a00446b181cb047e02e437d8d9901fa362c23f913123a609d4133802302e3069c6a940fd879e11dc1df40ad8de201e438b8027015a12ac2f483bd16025ff413340ad8de201e438b802700221bf437c80ad046e4a0c1cd40ad88421bc403c8717004e1bec36286fd0d861be407e817d02e242e405683bd0c86099e0088ccb1ac634cc6be8d9f1b4202e40e58025047e094e0a0847b077d02b603c802700221b1436184b30c8202b40648ccb1ac634cc6be8d9f19ce36840238025047e05041018d9682fb03f437880790e2e1b1435686c30df24474872843f04a60ac4320817d04cd094e35686f100f21c5c07e86f9223a4a0c210802700220ef4bfe8ccb1ac634cc67381b18396204c6e84127802202e40578cda81fb108403c802700221b14361846708fe127415886410362332c6b18d331afa367c01080b30406011c11f8141222501e635686f900f212040138011024e00c4bfe8d831996358c69980b9039603f406991470b3212c41de842100ae1d043a687df1ba2339c9418d8f06860dac37d86fd0de21be46cc84cf257227ea07ec0112ffa358c66580271a66072c05c8d7d024e360c01886c50dfa1bc43618d19067203f43a387ad04a34b0c0fb805a81fb015c07e82528063094465f80311965049e36286c32262049c1f98640824f009c0088ccb1ac634cc6be8d8b0172072c0128095228e3aec2cc83bd0bd2015c21084510e82339c3a68dd0812b332c01280111ac6072c11f86fb0d8a1bf437886c70df2346409c809508e2363c9c3834b087e339ca0c812713f5025666580111ac602e424283be804f02540134485879e36621cdc6ad0df229bc32d434d802207240e38cb6804f009c36286c32f6e009c1a683b50c421002013c34d0df61bf437886c70df2009c1f6839b266227ea1cdc34d004e0fb48bb4027869a009c2004069a446067a013c6c30d8a009c3219369069a004437e86f10d5e0acc15183392ae21664034434f998e1b1c53c933119590d3669782b10676332c13a825286771b143618bf6866f1b14363834b087e0e6a013c027012a35a2157c6c50d8e0f9c8424095808a004436286fd0d8e1be40cf869f1cce0e6c22881e0804f004436286c31aaa32e401382af1aea192c32183ed077a17bc6b58d73012a0004c5883198e7e478ca5c40958022355405c86fb0dfa1bc437c832f012a35dc254847902023892157c0111aaa0ab60e8812c84eb0f941ed8d8284a736041ee8d9884a3009c0128d26836306c4851826704a251c4660425187860f4465f41b199ce33841e88ca8812b01043ac40838c365eda02fc6c3188900660c98b5e8023017c00882530d62020c12882af065600642f786fb0d8a1ab436186c70df21abc13a861f09e6095457f864b077a0ab418c8a79012a342467581032cb65acc50e80b7869e0d3204aca790d8e025407a8cec812b059c0e081b1012a02dc19d8d10863334546a28d7b1a6202dc124850a855b1b149b49721033d09d602f80190d8a1b0cbfa405f84a61ac40418251055e0cac00c86fb0d5a1bc436186c72756186c27885a313d209d46cc401184a61ac40418251055e0cac00c86fb0de21b0c3638011076a13c46ea85a313d2331a008c08300321ab4357861f09e6095457f82ad019a017c008987c855b1b1c6638a7901ea32b2128c25306321b1c07a919081071b1c15280831a46) (q (ReplayFast.packedGroup 6 0x1bec37e86f10df201dc67e800713f622141fc85a92b6500e600c86af0072475c03b803900be1b1c02c80690106364468b8c5901da2d5a041c6c7099e344c62c406980ee006437d86fd0de21be435784f3000e0fc44fd405980b201a453c8cf680ef1b1c07a406980321abc9504059803236041fb80071b3100e602f86c700321b1435782b105ea01640348d810072421427940698d8e0bd46c88d1707aa0b3a02cc0590031017e37d86f10b45009e0138d730d861b1c06e4059819e456202bc0190d8a1b1cc024027804e1bec37885a90032032ca0e402780321b1435686c3004e0fe41f78d750106006401383f91aea09e412f9110804f1b14361864b0d861b145ff402387a60ac200cc12d00b2009c011801900ae017c1a786f900221bf4362819f2446004c11986c30d8e57840e881c51a86351c3258069266233b40808d4480d30ef46a385ef00d234f4630873f23c647841da8d3e80d31b1c08793871a7e350493580f90fe201dc676405f80b21be400886fd0d8a008c02b819f2446004c11980270bde006436186c71abe32dc6a48d352bc20d346b1864b077a01a46ac981f270e35846ae805f24d603e43f88cef00ef1d24b6640698bde00441da8d5b23c2627c3f7405f80221b1c080933119dd016600c80110d8a01640cf816f249a07dc73380450082017c6af8cb719b63564677843107ae4d840808d6080bf04b402c816f1cce0104022801f0d8a067c0fb924d004e008c00c86c300be07440e28d4319a634f46768d47046210c41eb875117fa4d844048d3f02024f343048d9c80bf006402c924d025a05bc7338045003e1b140cf81f7004e008c3618cc5196a32a465f834d046210c4665875117fa192c4048cc1077a4f343048ccc80b3008c096805780ae016465981c51a3501660e58f6480af004465b8d1f038234d2013c02300221b1436186432f6e332c6b18d47004b0714096402380221b1437e86c30df2008c32197b726b6332c6b18025004e34cc11781cb1465009e00886c50dfa1be40b68068804b1b140fb819f0022358c69981f91aa5008e36286c3004600940cf8027196600a61a8812d031626ba013c023004a009c362819f00ad008e011860d0a09009601282a51971009601282a51ad5009601380230bde006400886fd0df2017c3058d95303a0ac41ff8029046e34cc9c3802502fa01646c7405f804e006436286ad0d86185c32583fd0052015a02cd29724d5015e09681cb0271009e00882a51aa9008e00c80110df61b1437c80271abe015c014849b1ab211940118cda80af00440138cb71a3e010e0e7812c805301143ac4027855a006466286fb0d8a1be409681cd19661d6424d804508ca32a465f80238862001c02f401980860064011862108020ed401440198032008c310804307ce5fea00cc01900b2015c013802300860f9c1de80110842114409380771ab6347c0e7835280ef049c0e880771a52334401082ee80ef00940be873f0e821f6c3a68dd119c211c41a3840c80b3015c02183bd004e004402c8421087e11446958d5d0362338a02cc02300860f9c31097fb00331b1c02b802700221bf436186f9046e5acc04b80591a3e336c6778c2700d600640da4059804e025c37c80110dfa08dc36286c300b224ec66840598046074401380970d8628d202bc02700ae330c9c3843f00b1015e011804307ce1884bfd8057004e01666598011196e32a410186f90dfa08dc36386c32d66025c0da8cac80af010c1f38cc1068e11c40138cb3002232dc2108451195237443a587db0819010e19d8022806300440fd8cdb19a207e466b4029aff2008e357802308fe0502011c095004e1b1436180231b3234c41f681670c85008e0568095077a008c01380110086048403b83f30062015c09e80b700521cfc02c8d1f3162346a02cc3bd002205f469a81c100b100a600891e323ca05c4014809a82e3004468f8d1b1a3a07148fe413d877a04f439f91e323ca05c41de8011034e026e6ad8d351ab20d040e0809a834f0ef4014c1cb302a00a4a5c8d3c80af009c04a8023015a010c090807707e600c41de8057054202dc09e873f23c635aca5c8d68827b00448238d0d02fa342205bc0d304b1015e12e83f3077a004437e86f9045e015c39f813d077a411c00886fb0d8a1b0c37c817d1a1a3c5c49d80b700b505f60e5974280af004437e86f9045e0fcc1de91e302e2015c6a594b91a9905c61de8d292972349a02bd1e3077a004402b8d5b2972356202bc3bd0d8a1b0c0e580b9047607e402b87470f5a09b4183805a80ef0ef40088d631a66072c05c802500ed048602180ad012a0ef4011802700220fb41f38d631a6600c40e580b900ef015c39f91e5302a351c0b8825d00221bf437c817500ee034c0648d19046e339c974812080ef01dc0554043812a0ef4013804307ce00c405683ed1a6600446b181cb0172015c3a0874d0df61bf437886f914f227ec95c8d330022358c36286fd0d861be411b8ce700b624ec34d84211ba1010e0568095077a009c00886fb0dfa1bc437c817d1ac634cc2008d8b039602e40128a7905de27ec6c78043066d05f62f797fc8283120427940ad80460a8c65c4095804e1b14361864b199634cc6cc80ad04e900a60088d5b302a34fa011c0230bde009c0be8029077a02546598d331a520fcc0188d270632) (ReplayFast.packedGroup 6 0x44b7141af80224baa0d6c0112015069e008845e832700448b94177802205da0c8c01126a905f6008917482e300448b04167802244ca0b1c0110e09050600886b8827b1af46184139a36a3242095c0110d66229a093c011053e1ae2091c4fb0e762ae2090c55300a1047e15882a709564b746104105899203a427040cf8a060ac205bc2e30809026618085ad107e04ac43c407786ca0ac202bc5c107610146501807700a20ac402b8099016e46e404b8181044e2d24ac9800e816f2d3402b8dad189d026604c805700a20834158800f10c221ac3b587d9019e052c90d8b05020a46e43ab95491672584c09a84ff021602da082c0cf00ae001c028820d00ee16043ba86e5286e3a2459540cf80ae0144106800f10c21ecc1588dad01ca0a64c1d8181012e46e453b405780ae2f1c63f8051056201dc5a680cf2ec618fc63d40cf819e015c09684230849033e63f8b4d00ee01441588f4f18f601dc39180cf002217040728051041a01dc02b8bc70e5a052c2ab91d912322e6a067c0e500ee1c8c028820d0dca015c5e3814b12322e6c04a9763025a3b743108ee080b3052c71780c312410146028805918fd026602b8bc680b3141c02c80e500ae003c4348765020a052c5e340598132016406d914100ed016603b858100a22d3c3ba850700ae2c4c8cb88690eca052c02c8108816f015c58980770b021dd48cb886b0fb20c3416e92492956081ca038aa88133014403b858100ae1d5c04c8b13169e052c3ba85072455026604c835b016e141c01d8c8120f2218440591cd189d02de3ab8051077a015c5e4821b2bf631440a580ad858e1d8408240998eae01441de805701322f2410d95fb18a2052c163876115110266283803b19021b9483c88610132385462740998a0e1d5c03b85810eea0144a9c8181077a025c003816328923132028c07700a2594c03b914100a304b407a8b4d01ca01dc39183bd00a2026427e8c4e813337348de965d162e372446f407780ee31d45a6851d1736026463f92d5189e02b40c082bd00c20bca056d21f01371eec435800e81332d345cd828700ae2f1c0a886c12b9e048cab582e3092a24643e987b50cca036c07687bf0302061462796b723aa076c1008eaf15ca1cb41c8960880ef026464086e500ee31fc5a6851d01362b940568c7b0602064c3348bf30c422e1416f8c4e815b026c5728057178e31d40a88b4d0d820264640812d030e1e2c03687d3185e1eccaf7829901da313a04dcb4d18ea015c5e3815f140601841908c4e813301dc383812318fd01de03b803b00c201dc383820d0076003c434883500ae001c28e8bc718ea0f8c2808151260216342c88099185e157424886f72a5640cc8c34077800e01dc1f1801100ae1b3c39480770136021c332900b0e5a31d40608559064d026e008853923b226ea03cc28d057501de5a68a4f06fd015e02b8c75169a01e48d58c7f00a63204372800f10c6001c9468077012e0604b558189170606bc55b4077969a01e48d58c7f001e21843d98053190202b40c48077001e21843d98ca3013502b600885570ce62b940968ddb2d922e6a04dca8517310256008824080f301848d58c7f169a4f5c627959f140501de5718ab727ba28b202bc581235631fc0298c81001e21840038189012a01dc03c8b9b0a3a2b94a7b85d51946036c02b91f318f5020ec16808280f301dc04a8189235631fc0298c810d92001c18b830f030e01e203bc09500c201da04ad1ab018231fa041c5b1097a15648cf8e9c80f34b5456b4077a3560c9c63f4069858e20c202fc9df02f501660288a4080af1a0c57240398b7e07cc1f5839f023500c62df801313be1ddc16d402790c221ac3d987d90532047c3c54019802219dc382830b0aae2d5c62c959f1411004600c86ad004e00e402b83f10d861b1400886f907f2190c30f8bb300621bec37e921508ca08dc02d869b054a064202bc6fb0dfa1b1c07a86f90de21b1436180572f6e26d44fd4057804e422401c40318062006437d86f10d861b1c8a780dc80731b143618d2f17ee006401c8e9700621bec37e86f10df201e201cc2b100621b14361803900ae34bc5fb8d8307a6365201cc027056200c436286c31a5e565c0d68d8b078e3652018c6c50d8600c43258031004e006436286ad0d860fc4321861f054a35ca018c6c31b321b14bdb8027002235846cc80190d5a18645d98d31039a04b2013c0190df21bf401386c5033e00dc7338011242a0782013c03114f2009c00c80110d8a1bf436186f91a6224ec90a823680631b1c07a86f900221bf40188237004e1b1436184d48063485400c4027804e006401c80cb00221bec36286fd0d861be40188059000e116490a861d05661a6c23283f91b31016600c965d007100c6018801900be301c02c8a6280bf00c400c80392546004437e86f90d5e092c2798237045e123412d8f1680b3006435791d7180d00c633c855d0062001c442403180221bf437c801900724a8c06589c3045e1b1c02c805f254a00c202fc03b135213fc570405980b2006401c923f19f9016600c80392546032c4e1855d00b219e453c947c80b3004437e86f9045e1b1c01d8a791ac234c46a881f913522b840748ab280731b1c01d86790072157402c8007110a085202cc05900321bec37c887b0502025a02cc0390aba1b1c01d86790032))) (q (ReplayFast.packedGroup 6 0x61c00788610f660a6406d808705261a8c43180070d76293c74a81a523d603b4b2340878cda16c40048147237e1b3c01d807514aa049408d83352c021c0c8e840858b62002409686cf010a051c57a8075030239e44cf8872810b025c0c08009025a2bd473c88610f660a6407289a480eb46e4324831c80a72bd41348bd8801719c42db81e72dc21a2c131400980a64f8c004800b00ea0a1400788610f660274296829280eb002c02985b70906021404380750561021e33788bf05e2440a03ac009001e002c146807500a60214156808700ae318c5df81951679021e00384fb02550216004805700160a341478075050a003c43087b30b6e413c20c80870182122414a80ed15b501d602985570b6e120c005828f0d6e05a2029c00b051e0a34142800f10be4424430881f0f6600242db812d0d9e01d4241866f01120e5c827805b111610640298051010a15cc07180c1070615641c6952e811301d4004813700c2001c02b86cf181a022209bc00700ae46e4155412b80ae0222042c05715e658145b0407580160a3403a800f10c2002402b8ba50dd20f2203ac00900ae570a00cc141141e0ecc1aa82d7076607b40f9400b80ea04ac09b8085005a19bc2db81b500a24f240a084b7001e002400581ed0076217c8848861103e1ecc02b94390ae631645ab80ed06e9002e09b85b70906002c055866f00a200ec007885f2212218440f800900ae1b3c97c8729287215cc00c41378b6e120c05081e7122d021603a812b005a16dc156866f09064f2401d81cf00121b3c09b96e50372085445f80850c96127c8ab914d2eca0be411785b7028250242758b2c826f16dc0da82ad18720c12095c0750b6e00249e481b5028212dc09581370076003c43087b30012015c36782eb00b603040c489f72c2904de00788610f660b22095c66f0b6e014401d800f0012015c5b28c9c80eb16dc0da93c900120b3c04b8181001e21843d98057159e00be9ea8298801316dc367982d0cda0c5401793e300ea065c09593c9039e05040da8c2b22da0494a6e924b02f607d40048189056504ae03a8285001e21843d981970302137203ac02f0cda003c43087b30b6e04ac1c7849900ea00f40c08fef070219b4c1685b7026e05020bdc5b70d160bda09bc4a70b6e13bc24f8917211a07c415c412b805e04ac336982d062a04b411c8137131e21d45188241003a05fc277982d131e28c408681ef0aae19b418a82b10b6e081c32b84ed01e6127c8ab91c122ba0b5209bc12b305a16dc2f08137051e440c0bd941a826f19b4c1683150aae04ac2f088f5046205bc9c497470c12127c136412b8cda60b42db94bb26a2085c095402f8cda60b418a85b7005e52ec9a88217063e017c095cf6b067e090408fc1b91131017e08f81bb053a0a9a017c5b7005e065c02f819b025656f40da803b27220a3400788610f66065c0c084e5000e078c165412b805e065c02f80370bc219b4c16831529ba0c3a02fc02f032e1784336982d062a16dc02f83210362088a02fc197030219b4c1683150562003c434883510c2207c3d985b7026e01840cc8c2b084e0bd409583b92d5e0ca4279840700a215741b68e7d184900be2db802f0932017c30488bd305a0074552817b2d5d017e02f8ce48473182c0dc88b0805f00bc18c803b0cda60b418a85b7047200243cd82b105ea19b409680f3269217846024239805e19b4c16831505620c6417a85b7025a1b3c15980f3031228043cd829f0472263c6eb96b321da5b8413e80c7023a22ea11cc5b702821784277826c805f19b4c16831505620c6417a800b025a1b3c4ac844f09660324017827304721e6c6eb427386320c5c336982d062a002c4ac84b3019200bc05086cf04e61824ba3934106160aca139c66d305a0c5418c800b12b212cc064802f04e6178418b951705621b3c15993310312047455a4321a37e21d218cc66d06b2020a18bc66d305a0c5400589590966032401786cf089e0ac4096803b05ea00243cd96da805f60b42db802f185617843be430f895609b2185c28d0b5e06d47dd4307a93e5cf45d041b18bb24ddc8df81b0832b06545c742fd8aba0a0e7488050847316c4c16814701de21d403a8283003908d64eb91ad141508be338822f047208d2179c28b0d55015e02b8061136a0304007886108063e32178c4a30aae105c8f842efa6d24dc2175c8ab21e6021a02bc3ab00ae003c43087b30316062455d921f01810b7e297805083eb004c00a81f502490b6e88482f085971aec42791eb24a9021e00382cb010d0b3e01d8051001e218c35d8ef9010e4e3cad8853d306a29a2164cb5718b224c4a8942c38586520cafc42c38dda188ca8a876d0ede462c3eb829905fa0c4215ec0ed30190abe16b95c91d650ab633b855703250a067048dff0bf611b213cca8300a109d639a8dc684db181c1fe82b084cf0b0c3f4425da55616a212dc6ff1aad087e39190d3043e284212cc2d7047d095e6cd805080230044175425380220b22127c011049d09460088b508497004451e42418022442a11fc011207108ee008907a846f00449f442338022498a118c01121e1089e00892268437004464a421580222c82106c01123b1081e00898b484070044301420180225b3a0fdc011291d07e600892e483e700447c441cf8022593a0ddc011066106d600896448363) (q (ReplayFast.packedGroup 6 0x3640a8827d024a0504389871705860a1416e8657028a02d2045c35101821554144809f01fa1b9ca7a85390dde1eec045815901da026a0acc5b100325544371408ba9ea1b9c398880d0dde1eec2d8919905320a140c08019131e022c04d40fd86a21bfc2d885551442023c071c12b03de2f5401740c186a20a242aa80fa813f06ec0e78351013e076c0f6809d0182038c14480fb8342021a071c3510dea0b3c07182dd024a1c5a071c1951361036637a8ea305561c5c1628140818301840e7409f839e06ec381809f016b16c4117409f837616c40e7809f013a0a3400c409f8376073c0cd81810456101c2d8835102d214e437a809f054e0acc100409fa43e1ec48c782b5016a157438b82dd013d02d608a851680430c2401040ab85260acc164402185aa5692000c0c105b20364071800100424cecc1685b104e64442010c0e30002030433a87270156164c01085ed081e0fb4a8f40218cea0b64a7683f32a6e4ed2000c0c10cea029c00080e301b20b64010897b064e263c67283771e0502ae16c916480430004393802126664b8cab3815903ca307a010c0210182000433a82d902b2064c0b380ab051100864bd85a10182000401040a78512064a010c2d901b20c9c0cd86750e4e09c412281f126861a1419c829b0475000607184a10146030406c867505b20c8c3938493049e16c4053820b277e07d412285eb06664d6c1c48eeb0b42096c1958f9d01f600047ac8f551ea237047918f571e9a05740e080b50042092407e420b8aee121c41941f5818219d42d880a701c61284051820a814f028c0538a4881c707d4324831f01c5082e979820b2a81083e615820e8157030416c80d9277e0c9c06c872704e2339480a97211e0602ac11b815904c60a6c34243278cea42e412240e392f60304a9b80d90cea0b6419187270926093ca5d931303fe0914144934301c642e432b848f023a03d47b98f810a223c12071c727049e0a249a8849301b20c8c672834b1e06028c07a861d1b6204b2060c0e3055a5edc0fa8007064606d406040e3800e06ec09681f5064611d41a840c18b5a00bc563835080fb46cc09a80c100fa038a191d47b23560652190c6bd0859009e013828f09c50c7e17b812c863b11f47814319a01211a46eb43178572048408c82c880a3042c02843158aae169216fc27d05bd0c3e13e812500a10c2e1de849680ab0ef402a4307877a0e92158c3c505610c161e582b086070f4415842f9879a0ac217bc62d05610bd631982b085e30f0c15842eb87ba0ac2173c3d905610b961f282b085ab13d415842cf8a1e156a08ec50f023901462988050859714cc02842c98a6a0142161c53700a10ae620c80508567107402842ab8a460142153c52100a10a562b680508527131c028428f8aa20142144c54f00a109f62618050810719b404141ff8cda07fa139c671098109c633880a484c7028c1b74261b05a1c3203ac55d00e909367638050848309042a6812a848309042a080508483093483e8240849b152c04342418a8e046a11cd03120d606fc85341f381ea057c4ec93d51e3507c6359859e826f0de415841258af60142077c677044d03ae09b89710249025e04b80ef03e607c40758667065908ce0a882c2800f001c64d4139800e04e204fc007013d01ae003806a8463001c50e4223800e0e1210bc00704e1081e00395c682bb001c0ae41f5800e327a0f9c007075907c600389f283df001c68241e7800e30d20f1c007138d073e003954c8377001c87441b5800e563a0d8c007168d06960039442832f001c3c34195800e2d0a0bfc0070e6d05ee003915e82d3001c4c0414f800e2dd20a3c00717b904de0038bbc8257001c6224125800e30da091c0071615046e0038c90820f001c65240ef800e3122075c00718dd038e0038b8a8183001c55e409d800e2eaa04dc0071725025e0038b6c8113001c5584087800e31aa02bc0e92a4900ee0038e07143900be0038af8804f12fc028400f851a0502004c5570465001e0038061004d001e0968007056218d400780090d9e1924043935107420d6c028812300ad001e013800f305a02241bd803b0ce200bc00481ff0182025c3dd886b000e0cf204bc261012d02260138061010f00bc04b8181001e03040138671001200ec0ff8057010e0cf443087b3243e0c1a043c0270ce20024007803b03fe00bc04b8181018215d48bf8c111d0d015e01386710012003c01d81ff005e025c0c080c10b7200ec19e886111f22e42017c00f005e03bc013982d237200ec2578c2a805f00243678649025a0ac431a800f0b620304013867100124d44a5d83df06b6060401d81ff08260cf4028886102461ecc1b996be801f009c0608057001e018443087b3010e025c0c0802e810f009c030800700121b3c321805727aa03d401386cf1efa3d6c4fc82ad056502168de9143049901d62b08282804f0304013800f10c21ecc09680570d9e016c57781892d922e92013c009025a1b3c2d88085030e009c0438075001e21843d9921f171215340f14087804e04b404281870136041a013c085025a061c00788610f660a6406d8007031216c400486cf010e022403a841300a24f5c096818710c21ecc149828905161aa414c886b0fb2207c00480ed01d631945df8c6d16b21e2c01382e505ce053c28c85cb11b20c0a044c085025a) (ReplayFast.packedGroup 6 0x15c01d40a796821b9404e812c807726d401d409d831e26d45c2408b80ee1042044c94d0001021e74d88ad05623692041ce5d1cae14446ec405f85e20afc7bc405b8a2a2d5a02bd1ab00010146b0884aa8077057c4e28b5a807303a416380fe805f42041829074804f03d478d4021825a063c5d2401d8d7a1bbc4388ea90f8a0b6a00cd1f71315000600a8001020e00841a840018e0e000401d805a80030d4404e80870dd200049b24007a72214f412b4001800e073c0038039003a006404e8087004e00b41a8802f0512000411f402f8072006404e8147020e50f408d401d800e06ec2d88169004e00e433280a7005e06640cd827d003a0acc04483490bc20ddc02f8a2a805f001c0dd86650b6200e40b4898f005e39cc1bb8389036e440c0868214805f001c0dd8079013a0d44143898f06b6009c33280a70236021c16a9352804f0d44003802f004e0272017c00700f206ea013c0fb0375001e0288027036a001c01d809c800f00bc0138007036a015c15689e906a2021c03b856480af009c0da80510032027410b802f000e021c03b8351032a0af42b290e7021627a409082b9052a0b2a028c02f004e001c1a88087036a01dc02889e90aca37842e6809c80a300b4077403b83120062017c027005e062404381b5013a0ab408d83512e321ee43b7823100760c4c090827d010500be0a38027036a021c00386eb0cca0d4470a87d3005e0c340a181a50946022c2d0809d052a045415e402f805a0b74505809d042e089c12681a51729000613e8087056a000410b8729057a0a540284027810e1bb41a88195004e016c017809d050e015c25c811509a21da43d881610265009e1a8808702d2199413080270139026eb5681fd23dd022e00c871f012902262d882b30552339433083b9076e42e202bc27d062d009e01381a10241009e2d894fd2e3206843d882b90f7a19840ed81eb1f6a042c055801c800300040908119061d0086010897b00421c7c0008027012a016a013c1950042095c11880270482095c37386c10002015c0a78859030a052c16e80ef262206d47174057848200042ab80570cca06140fc4027813657745df40218042322402d40218462021c0748001013a45e401087b90e4220d40d280dd0272465417e402181d200048bc87b10f7a08140908125061e219438b400180020224374803906a200840438e830461008601080010b020d44044820700721ba4143919901b6009a010c0010b020d44044820700721ba414393a90256005404380210116100c003408b800216040b9400182d2046c00a800101164d9a000c11b10b20b7409582570a7e0d440448323000200bc3528ff5081102d618490e68003046cbed8000813f03a48734097802a4e42044c08900b60272044cc89013900e60b481bb039e16c404b8039013a0aec1d9919d05220acc1074039812e073c1a88665011205f41478039010d022604f809704ae0d440d2808916ee042c1874097812e1ee4408876f0f62005404384b90256073c0dd81e706a21bb4332819509a2135c04e817b086e290c111809f03f1025e00a8087039e06ec1a881590342027201cc721040a04949df40198032275c0f682d72b9221440c0828d218219c403c8007048202a44b5815702e2003c2db97b706a25e9405a82b9012e06ec3728e8c803319c405281ed05ae006401c89891785006614681ed0ce200647af803d055d02d608981a2811f53f410a4089802a021a041c10b05720b2202dc189051a0d440bf805b005e04b40a381b1030e0a643db87b30f1a1e843e98e5516b204ac16e86732dca06a40e98621305a16c462d824a80fb372c7ba82e51ef101ae6e58f7906063da2030d7a5230901061f08df68053237c6d283e1157d0056014801518e2010431c95ef085e01847318a8b095643fc1364061808200a42f08ed68083223c00ac0150052018425e8ed702e2067200ac0290722005402091e6802b00a41c8801500c212f403585b101063b5c3369351043656ec324828f0f363c0c597956480d70624014806b072201f4020c041131d01f6035802907224752035c02901e247cc8a0806b02be069425581e302fe3c62035c02901e2479a014c061097a5f4437a8539051e156401486df0db61884035959903161b9ca9e85ab024d01aebe88555005246ac0af8061097a0bb414786e70ab214e44ec827b2b322b7c7e18d0b12a624c4b33805c8053018425e82ed2fa21564030819729820a3c37385550a7200a408588770ede01f411881a5026204bc072806a80fb062408e4029afa21564030802927625f848ea402980c200a4be8855900c2065c003828f0dce155429c870300fa02245c28be3064101f60cb94c1000e1b9c047807d051a0b34ab382d105ba076c22a80ea80fb048c5d08231029a039403e918d2ad1023e0cb81151d26458c035408b810e0d44095809f044a0d9c003814706a2022c2d887030dea03040478ba12a8e580412995fe811f02d404785b10dfe038c373828f01b1038e0a880b50d82027c29c86ef0fb206c418840d99442038a060c09f0a722e1c04f86e9050e16c4c1686ff131e252c04382090722136c10040b5813e14e438180c10dd20a1c5c380b503b63f744a58087022a0a3a060c08b0b6260b403082cf01821b8c1d982b3185503060458061059e16c438186f51742)))) (q (q (ReplayFast.packedGroup 6 0xa0f1c4eb035d008e09b80a3003600c41dd80c501a2034c065860d01fe00544c281e10bde000e0cf812d1bae000c01183e11bfa36bc7158a5f1c25000e001806d099e078a09bc01b014600c47cc83ba8063032c06980c5006207a409b81e7003d07a6018836083cf005437a86f304da26146fa963103ce1182018c0cf03de07a405180a101a6032c1368015130a1a5400b9631026200c458641ef81a6032c13680ff03d700544c241e9839e033a0f3c26d069601142ed8015072a3b340b7932a83cb19cc32241e39ca209bc83641df836201748104001883e000202bc0571d65074e02b81f2839f110c00041cd843e00020e4c057055d070e02b822e8383015c177405380ae014a0dec05704b900c602b803083773d3c00041b780ae16520dac05726d9018e0318000836746dc00041b180ae0a5a0d2c0570865068e12380008103020400041a180ae2b7a0cdc0571621066602b92b08153015c054419780ae2d2a0cac0571689061602b81848327015c461418b80ae373a0c4c0571771056e02b815a82ff49a4000417d80ae57c20bdc057110d05ce02b921282d3015c4c8416780ae5e1a0b2c0571559058602b96c682bf5a3c000415dad2200020acd6570001054602b9076829f54b4000414daa6a00020a3ccd9000105169e2800082771e8c00041398db20002099c71d000104c63918000825f015c5df412b80ae2eea091c05717ad046e02b89da821f015c5ec40ff8c720002078c63d0001038e02b827a819b015c52e40bd8c7e000205cd149000102be02b8ac280ab015c562404380ae2f4201fc05717bd00f602b8b728007000c01bc01501e9007e36d8000803305dc0de4003800200fc021863f0c7a043c06680551e8e000c00c8dcb034600f4016812d038a3ccc9ad8fac8033000400180cd007e010c31f8a8e800700040018f6f00aa3d1c066810f007e010c31f80e31eea1b640b8816d02de3ccc79e8049003e372c1f883f7254603fc7b48f631e323ddcbab80bd027611dc00c401f819a05b40578f32800701547a380cd006e372c001816d004a3cca001c001007e010c31f80cd006e372c02a8f470172101c08781f701c6068c98f801f007a3d8c001947310da1d3c90494c7038a0a9479940378002033401f80430c7e00dc0d1803f00860fc47b484710236480402a8f47019a2ecc799823d01e1046e01f804307e23da41fb8f632b3a3dd207fc5270ce20304016844908a503c60b2810f03ee05bc0ef8f3c815f01540128f4680ab033402a91831b950156066810f0442000c01f8f7518ee02bc0788055022a03fa078c001007e010c066863d26b23ccc08782131e7a07dc39f921713c5033602b8001007e010c08793711e4e18f407186d902363d1c054812d019a111421c944f2562372c0e08f3303f60a8464495350a522afa066cf47019a03c402b8001007e010c31e97871ef60334087863f193219c4c118f33038217ec6e583f11ed103360008057007e010c054810f03ee18f438397871ef619c4c118f330382372c1f880cd1ed24a2c2fd84df1e79046e096800104ca3c9c087803f008618f40e581bf1b963ccc9ad92150459043e02b8001007e010c31f827b1e8e2b7c0cf818b1e4d01ae02b89c4808700047bc812d00863d1cbb1928500ae271478c4043838e07440e68f331b962ecc793403f80863de47ba803f1ed211a46e5975500d501f62f09302807f015c03580431ef201f46e5803f023600540878f27025a072c0548f46807f0054000805700863de43068f330c7217bc035807d1b960c947bd83490732569c1c9803f1e4e108400181c114be50047a3877f04f61d340fb886c80fb00041a4859701463bb431c8015113901ae7ba8f6303ba372c032806b1e8e010c7bc8f751ec607746e582c11ed2070c79980371e4e06fc096406b9ec63dd40ee8dd51b95010e021807d1ec5010e310812b02463d1c0358dfb1b9604bc02280431e4d04be00a908482573da417c8f74824701f47b1812d03a22f3c6e5407d85ce3dd2035c0571ef201ac2d7807d0c323ccc12a944f1b960724096407d80ae0014426807c800b0014000406b8002001402b806b06ae19d413d406b80ae3de46e5806b05d63d8c054912e82373dd40ee84691ec63bb47b4411580ae35b2089cb15000104361418c24820f015c0d940ff8206040478c40fdaec6000207dc057163103c60c78b6a81df05e40db40eb89de05c2072c7850001038e02b808902be015c4e28fe6810b02140cf40dd802a4c0a067c05702bd029eb0c81e916e102660708e4880f3189c372809880db01b49c8854101b101b60538c5f00ae00040968bbf000a03d44fe89b5029601b462c815f019e3c6a036c00100ae00144fe813f177e052c4da8a39168203d4391844301b231b4b898b9100da122c04a8b4b04f636fa036c057177e01e46128add030e01b2053c0a718b2000406c86e72ec618845a080dd025a58d477040dd80022d0406c86e72ec6188418080010aae1c8c0608adc81b3000402b8278818300b411f40ab805a0022053c0a700ae16045df815118da2d04096818f02be03d44da8ce9170a0a6411996350f722b74644876f172225a412640a780ae2efc0a88b41014e1994b1a866915ba01d4055869d01820b741718a0b1721030620187b48157015c5df806f17220b8c61f8e848077) (q (ReplayFast.packedGroup 6 0x614001814d09e2049400a81330276051c0e785bf0d1e19343298163059e0dc4027803b0382015c0c984a50969013e0a3813b0ca605340928015039e04cc00b81850c9a058c16783710006046404884f1019e00dc38389b500d63c547788f091e163c446dc804b08e21e040b5804f0125005e001813305fe551c0d1813b0caa598cadb40038032051c150813b04be10540bc8175002e0cbc0a681cf002a04940d3857d2cc204740018159019e061400781c3034a267c7788f0b1e0e3c4415b8a2480a73c74aaa8f0d1766071c784404580a6011437380d8808b28e403680610296073c036854b025a01643328065031e0a643dc876f1022036409a91b300f601141704065826201ca02cc12d029601b42a58ead013a1f4c5b596d51611014e51c806d0a960b5c146805300b204c43738289047d01860e781310342018437381d705120962030c1a10296073c2a58b5d193a558c5d2828d00a638bc06195a280a704c433281ad03da4c2a028c06d0a9603d451c8061022a01440a58ce9062257f43e9876b0f66202c09a807b00a60192039c0ab159d019603d866516ba551406c8437008a30ea029c66506c6014c51b405181c6152c096805113790186036854b01ea33c40308065025a26f4039814300a3014486e94af044901464de81cf0262155c106815f139e0e1c02887b3209a285a039c1312a1e0c444e787d3012a4374756406580c203d4678806d1472052c786815b02e60194790814b039e04c42a583110fa61dac3d9880b1d5a04d414c866500f62b3c004804504320ae44b54065829633c42a5818106221f643e986ef0ed655d43328bc480c303d4678806d0a96067c790805d02960c443e9876b10163ab409a86652b3201ec029c0d9008b4de41ae80e106b61cca007c0f503ee26d4022800f00a6038c21d812d00c2067c0188f2080c306ec09f8dbf2e0621ec4c74053801e01144da80f5087607dc07180cf03123c32007c045136a07dc07a812d04d2003c06780e300d63c32007c045025a09a44de8187136a07dc07a800f0376014a007c045025a09a44de8187136a07dc07a800f00a7067c0718f20801f073c4de81f7136a04b40c382990f722044022826901ea038c6788f2110f636fc03681870a96274450f809b0b62273c00784b709a6077426b4045808a046a028c113011501164da81f701ea03ec0228051030e0a643dc876500a604fc1fa81890211014e0678005033e06247834051808a033c07a89b5025e05a406684f91e35011609680f5136a03ec0fb818705321edc420804502ba06ec071819f1e42014ca6281a0808b0a643dc8811025e03849bc80d8807703d4071812d036200ec0cf819d008a26d46d88dbf1e8602f40ee8f48807703d44da8440806706dc3c74031a2720eba014c0530259008e05f858908de31646468c87144e0b4a00dd53d1dc216b45b140198112005401d401381de5b12001c00300260192001c015000500360188073010e38ca001c00d004619140148013002e419402885eb0dfe008c001800d0146006c1dd826d006607942558f8b0e02006400980f9003604b4030943f04a65872030c089136a0a842204051804602840b78051039e2852028c0030046003401480a300360eec13685df002605bc00b9065014212ac0308051022e0ae4bd282ff185101863818061024100ce009801720ca028c37986f50dee04c42f58051230a055cb0540298026003400c85e1005204e407c812d136a00ca014c00d0bc2000c114800301720a840d34019801a000c051801b00460eec06a80c704da00544c285e10bba038c16b95cc801b008c00d8509001a0054b18400d803e00340098003002e419484786f700c209f4007400d8046006c0f585088007006c00180230a12005c00980151bea26140b68c2b01c603e4006812c8007028c00d80230776000c00a802902660064136807d1e7658c40c2816308ae035ca5380e28033004c00b80230c8a419401481330032035406484ab03ca06140b1825103c211342f5816f24e500a604180130036005c88180230c8a4194051814101421a5400a800301ee09f408e80a702ca066401440a78036028c672898f1e06111c21f80d68107004c00b80230c8a419405180a10d2a05bc2ef865c8033004c00d80172206008c0418019032205c4b0b86448107031408e8013002a03dc09886210146006c01183bb0006028400b86b309da3e2c6678315295a168437f96311e06032432281e10bd60604053812d027e020c06589b51b99032e07082c1032e00c2062c13105120a547c540a781c626f409689cf036200c413f8073010f0ac485640238046034404380a702c20a8c07240a7819203540dc80ff05fe034a043c02301fe00544c280d10192004c00d8017220652740018141019603dc13e95d5010e03fc00d80170026029c0cf80c4810f047404340d382c208a44eb819e81a3008c07f8015130a09b4065c4ef035d0316305822880e70b040ee8e2c806338ac85384692155008e00f86f30dee047c0bb819102e2028402b80e30869000e018801b014603140019499002e004c1dd949d003e1bcc06880cb0c2a008c07585e680471bdc37981e100e5000e00d80a300620eec06981370006008c37f80cf03c605fa001c01b014600c406280d101a6032c1dd860d01fe00544c285ef005a) (ReplayFast.packedGroup 6 0x38c00c867b0cfa1b94011804d0202002cacc91b9005603d4790402b805e02f400486e50cfa19ec00c8023009a002cacc91b90842062c3768101007a04b4018801f0c42068413480b10b5a01cc3c18aeb06b6128c2ab81bd2299008e09680bd0062067c07186210bde01040d08045009206a42fd804700d20fb41f48e031bfa00ac6d4804f006a36ec0c59599243a46e443e81110292008a027c4cf002a065a023c12d017a00c40cf80e30c424854772975507e23ae481d8239005702cc0d0802b08620c2c401874d00fe09a4334817b006901160ea94c308da1e2455795991f1a03a48dc8adc808337dc90a8ee52eaa0fc4022403d801200bc09680bd0062067c07180190c42199437f8041009a4854772975507e200f4022ceb72042406ca45901c807b00c40cf80e3034200d423680db035217ec274803d0471010637f8665001200bc09680bd0062067c07180190c4219e40058df7034200d414080db07d213a46fe803d899e015a005c009005e04b405e8031033e038c00c8621020200d400580412032401438485fb204a13c42bf40358062068496c88450f760a64010c18d01f50066004802f0cf6006405e812d01c6067c018902303420084096804d242a3b94baa83f11d7a40fc81b903d016610c42fd830b29862eb440140218082375a00cc009005e17bc33c8019137a04b400f80e3028a26940d88ce50cda16c40798187073a408c2f0800c803300bc00f85ef0cf204b40a2813f2e8e339433685b101e64d6c1ce8e1b0bf6396a004c02f0bde19e4010811b0012017c4e74009803e030429c802d0e0e26f433880a513be1b9415a82e3016e002405e974719ca16c4079839d00321adc262827d02a2023c18e82e8801326f40968a1321ba063c004807a804304b4017801f0c42017c022813f017a005401680c1010e14e401080351c46048a010c02f003e1884372803d174a2e440108a27171201cc0048ba0806b04fc023802f003e188433d86cd0b5a063c90f87b70f621ecc420884b296a1f4c2e8808324825b541a281c5029200d430091f7060d011633c802f00be007c3108707008a2c2407d82e3009e021e5ae8b090dca005401680c11682289c599800908d60482027c05f025a19c405e97470b6203cc00a8b4102a2013a022c02f00be04b43668045007a021c0c0818f024616c44c7835b002a0064097809f04f9021e02f803d025a007c310921f09b21ec42fb94b5096e020c09185b10031020e90f87b710824b64333812b002a04bc25c807d8242030202fc00b14150116022801513690116096867103ee00bc33d867d0cf201140c0818f0306005402f806f1722008405e85b101e6263c07096b31b9901be33881ed0391017e1718919136205240a981db21225d1c4b64045802a01b40178621025a0a643db878d03aa06a40ec867b03ee017c33885ef0cf203d402280bd19ca16c4079839d04e9011614c87b90ede01145d2828d2182052c2a59572808b0a643d987d30f6e210401786210dca19e496c8a270dda01cc022806b00fa0c32034cdf30bf637fa02fd1ef2d5a5be426c826b0292090a02dc015001d00be02d812d00be005417b85ef0cf25d1c672866d0b6252ec9a8935b020e0e74968925d0422308c21f85fb005d017e002805b825a017c313805a80bf005402f8c5f16ba03f45099391190e055427c8069058e1c24992405b81fa04b402f86e5002a4e44256867900de2d5c506805b15d6063c7c687d300fa0624186407d85ba0b8c8958ba080df04b402f86e5002a4e44256867900de26f45578b4102aa13e403e8a5905ba0b8c8958b0880fb157400590de80df04b402f86e5002a4e443668679031e0fec770866500e6560486e807b03da01bc32f8561057101ee4e7806b2df101ce039806d00d3055427c8069286901ce2ae87090ac24694086845b0fa5017e096811b00be01cc2f7845d002a04bc03980e1027e0bdc736405f802a04bc03982f701f6046c074813f01c201ec7369703278e298c02f8f6680f7396c9e38f6c80e703ec00a80fd0086046c09784f901d200140918627031e0196821805da6623df202cc00501c1013e09f80988033049c00c4041854a006201dc2a10031009614e8018803f04e400c400b85460062000c0150032000402c801f01e2597407f839304da183401d8041009e00940058e2b07c242a2027d06d07c2384a012c03b003e03c4b2e80ff00020e4c012812d037e37f400f80f101fe00041c9965d00764cc44da8dc4808300ec00f80f12cba016407f8001072609b43068e5320de010409681c52155010600c801f01e2597400080ff07260164136860d0017038c89f81b501524e4c005403b803e03fc0788065000304b40678015003e03c4b2e80f5022a003c020899f00760002020c0cf0aae010433b8185029d010600c801f01e2005402c965d01fe04e406780f5022a003c04a819f133e013c07181b100ba077c020902280cb39fc61d830918bd016600c801f01e20194255859b00b1019600c801f01e2066c2ab8059a28e04e40be4057825e10ec56e401f803e04c4067404f825a00ee09f8dcd1b7e03840cb40038032000c0a382a3053e04ec0a684ed0405005e6e68f49038a3cd2001c0190546006409d80030caa005a001c0030032005e0a684ed024d000e09980030b620512001c159002e))) (q (ReplayFast.packedGroup 6 0x4b40068009002a04bc31080f1001f01dc20d400d800e043a005c6770101001e0058007001a048a005c003002a0004006812f01da04b40078675000a17bc07a80190026002c01f4019802a04bc070811a80273dfc0b38c530026019c00b400d802a000c07a806d025a003c0038001001a284c00c8c8709f2074a00cc015000e0004007812d01ea000c0068a1300da03b4360806100a1003600a806d01da00140068a1f00230384008400d800a19d4004801900c617bc005800d1efe059c0098016801b003433a85ef01c2229401680d9161a27c405a843d139d0066067806b1e360b540708a0c801f04b400a800f00aa005400c800500da038c00080ed01ea006c9c58f48803700140ca80590021006600a806d0002001c07680af0342038c07a89a300a2033c4994011827e00e2003c0070031003600f8008800f00040768001025a001c001818f08e60044313818f1f1a16b43758ee3005e0a641af83690f62287c366801b0d820a2c25d86aa800f000409680110c4e063c7c685ad0d82000c003800d09f20074a62807108521bac1af836909960a643d880210d9a0bcc00d40218012007c6498afb01561e9a00ec001089604b2008c18f071500360038627031e3e3406f85ad001a5314214835f06d24f0414c87b910224de426984bb0022006e441884900161c2c2fe85ff08ee012c0d58267060d0046004801f188e01f457d400d9086211440887bb2aed001e31385ad00ee1e0a000c12d0002002400380ff16c50006000800d000a2d72006c00d16ae073c008800b16d5004600e800d16ae073c2f7801b000200245ae80210cea26f4031813f03fe39bc01980111c9100760068b57039e17bc00d8b6b001626f409f801d02ce3754737401da16a0e8c719400d805600742c085ef01f61c1c366800b137a0554b498b09002a006c07a80cf03fe003478d401d803a17bc3228008803b0014003401b8012001c00a80bd043a26f2003cb5d00030054000803d003a167407185c1033e03ec0588009003e18840188b6b204634840e7800716ae006c0d982d48003005401e801d0b3a038c2e0819f01f602c4004801f0c421b940189023004600040d9807705aa459c80d8b570a7214f41c981cd087e0a5416f4023802a002407d801d0162038c2e0819f0062408c55786e5007a167400f86210c8a2d8c00d883f0a724e44266814321d6406a00ec0150056010c33c800b16c600740208b090b9e005433b8b4101f65fc472281db080e008c15c401d802a2d04004801f00162d8c0d9807701f61b9431085c1159e2ccc2a48671008200745844043802a2d0401587070dca002400f86210d7a17040218b09002201140d98077008e2b3c59985491249011e004801f008e02ac5ab4047802a2d04004801f01f603040948120808b0054015804316122d0407d86e5001218842e0864516c61b3451396931666050c0af956e808700545a086e50012007c310804316c6289c5998095041a04845ab80e71379010e00a8b410dca002400f81b300ee002400f81b305ae18842e08671047e07b4b9f85b70a7218240e1866103020374042916704da094451b40418cf2002cb9f8b62807b00545a0402b80062daa013c0f10011008e25c808c801303f400a80090046003c4d24023802a00244528147143e009c01189bd01ea033c03589b51e3a24644e7800505f60c7c50c40278012046a011c147001226f400c80ed143e284c3728e150fa60054004811b01ea04b420580fd019e01ac1888f0704ca014a008cb6b017603ea004c0150eba0022006c015001e267a004c0150022051c0968b6b168203ec0048b09004604fc070800d2afe5b52011c015028e2dac07d82e30dca2d0451c80fd27222d5c0aa830d1c5e1f5c0028835159e01d49294009802a004407d8b41001203f45ab815509f2009a006c15501fa2d5a004c023001a004407d814716d6050c0008b630d9a00247004023802a003400880fb168204b416e9407021603f45ab815509f203d406787631e390036008800d004204b2006c015001a038c09680231e964cc40189026804704b40068011028e044c00a9391155e2dac07d8b5d16ae1b9409e400d800a005407e83f5028e00445ab8b6b168203ec0aa8a750019004607e8010801b0054a25866d001a16c492e4011802a0044097803d09f24e44011812d0056048c0c794e70b8a0192015c12d00d60014015403d8022010a01cc54b0855004600a80fd27220044036803582aa13e4056402b802a0fd49c8813f007201b2008c01501fa4e4401586e518b204b401a801115d643dc0c3800526a20fd4ac54035802a04b462c9391004604141fa818f000a321a008c01501fa04b462c9391005600441fa813f00d600e2017c2f501150046332812d01fa0014643818f05321ecc3e98011174201ac48c4011805a0a34037823503da430491694bf002100ae00a802b01fa4e440a3812d18da324c27c8155058e00e43e996372c7a074402e402b828e00fa011c37d0d421a8c9bf4019802a01b2006c2b92895002e01780090032002c00f85ef0cf204b407181452e8e339433685b101e64d6c1ce800d027e0384011801500ad008ea068e0c801b038c09689bd134a06c40c3800d23da0c64034400b801200bc05e812d001626f44d2811b00f2284a005c009005e04b405e8031033e) (q (ReplayFast.packedGroup 3 0xa49ad802500762dc45d44019800e004c0038c8d000a003400c8097000203a401a4019800e2862001c00700063282005c0190013003c002801d001a00040038027143200140078009025a18840138c8d0026325c074827701be2bd4016800b188100760078007004e2864007802709f2004a00dc00500190066007812d004e00040038019031e004c7028a19246a509a00cc00f000a009c64b401186363282002c005001f003c00480ff000e2864007800901fe00040968007021e00440094015802a0142009c01518c9003e00a800f00da0034000812d0022284a007c015000204b403680090c42003a006c0010246) (ReplayFast.packedGroup 2 0x6c0078027000e000c00480030002286401c8012800701340078027000e004c50c80070032000c383800b000203a400b8103000a0034000812d00b600443e987b30532072c00a4011861a0b740088a0b15e9005e002800d000203a400c803701b214f4a0982c7002e1f4c1328f92802f04b40038f49002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40501 : (runProg 6 (evenMask 217) (s40501,get4 s40501 0) p40501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h56 h64 h75 h78 h84 h90 h91 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R Z7484 u108 108),(R u1 Z4 1)⟩,⟨Z1083,(R Z4867 u76 76),Z1083,Z1083⟩,⟨(R Z1868 u108 108),Z5688,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2637,Z6800,Z2637,Z2637⟩⟩,⟨⟨Z286,Z3881,Z7625,Z286⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5156 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2012 71),(R (R Z5836 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6892,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z561,(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7849 u108 108),Z561⟩,⟨Z1594,(R Z5329 u90 90),Z1594,Z1594⟩,⟨Z2259,Z6162,Z2259,Z2259⟩,⟨(R u126 Z3208 126),Z7063,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z864,(R (R Z4724 u56 56) u120 120),Z864,Z864⟩,⟨Z1750,Z5532,Z1750,Z1750⟩,⟨Z2454,(R Z6614 u108 108),Z2454,Z2454⟩,⟨Z3501,Z7170,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,Z7517,(R u1 Z36 1)⟩,⟨Z1114,(R Z4903 u76 76),Z1114,Z1114⟩,⟨Z1924,Z5711,Z1924,Z1924⟩,⟨Z2666,Z6820,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z321 71),(R Z4027 u76 76),(R Z7695 u28 28),(R u71 Z321 71)⟩,⟨(R u91 Z1372 91),(R Z5194 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2061,(R (R Z5867 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u57 Z2943 57),Z6927,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4412 u56 56) u120 120),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1641,(R Z5356 u90 90),Z1641,Z1641⟩,⟨Z2326,Z6359,Z2326,Z2326⟩,⟨(R u126 Z3294 126),Z7084,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z913 u84 84),(R Z4777 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1768,(R (R Z5569 u56 56) u120 120),Z1768,Z1768⟩,⟨(R Z2502 u108 108),Z6710,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3531,Z7337,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,Z7559,(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1952,(R (R Z5744 u56 56) u120 120),Z1952,Z1952⟩,⟨(R Z2713 u120 120),(R Z6846 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7748 u28 28),(R u7 Z344 7)⟩,⟨(R Z1472 u30 30),Z5240,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2117 121),Z6002,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6965,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4523,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6426,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3352,(R Z7118 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z973,(R (R Z4798 u76 76) u90 90),Z973,Z973⟩,⟨Z1820,Z5615,Z1820,Z1820⟩,⟨Z2560,(R Z6738 u28 28),Z2560,Z2560⟩,⟨Z3593,Z7398,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3859,(R Z7595 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1175 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1974,Z5777,Z1974,Z1974⟩,⟨(R (R u117 Z2770 117) u125 125),Z6868,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u14 Z447 14),Z4251,Z7798,(R u14 Z447 14)⟩,⟨Z1556,Z5276,Z1556,Z1556⟩,⟨(R Z2183 u108 108),Z6074,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7010,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z4647,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1723,(R Z5407 u90 90),Z1723,Z1723⟩,⟨Z2404,(R Z6518 u108 108),Z2404,Z2404⟩,⟨Z3433,(R Z7141 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R Z1047 u53 53),(R Z4839 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1836,Z5653,Z1836,Z1836⟩,⟨Z2602,Z6782,Z2602,Z2602⟩,⟨Z3635,Z7442,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7494,(R u1 Z13 1)⟩,⟨Z1095,(R Z4883 u76 76),Z1095,Z1095⟩,⟨Z1873,Z5693,Z1873,Z1873⟩,⟨Z2645,Z6805,Z2645,Z2645⟩⟩,⟨⟨(R Z295 u78 78),Z3886,(R Z7646 u28 28),(R Z295 u78 78)⟩,⟨(R u57 Z1244 57),(R Z5170 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2019 71),Z5841,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2863 117),Z6896,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z572 u28 28),Z4372,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1614,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1614,Z1614⟩,⟨(R Z2264 u43 43),Z6294,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3231,Z7069,Z3231,Z3231⟩⟩,⟨⟨Z876,(R (R (R Z4752 u76 76) u84 84) u90 90),Z876,Z876⟩,⟨Z1754,(R (R Z5539 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2472,Z6642,Z2472,Z2472⟩,⟨Z3509,(R Z7297 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R Z7525 u28 28),(R u1 Z41 1)⟩,⟨Z1119,(R Z5062 u84 84),Z1119,Z1119⟩,⟨Z1930,Z5716,Z1930,Z1930⟩,⟨Z2674,Z6830,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4127 u84 84) u90 90),Z7707,(R u71 Z332 71)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R Z5200 u90 90),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨Z2074,Z5954,Z2074,Z2074⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z665 14),Z4431,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1646,(R Z5363 u90 90),Z1646,Z1646⟩,⟨Z2334,Z6374,Z2334,Z2334⟩,⟨(R Z3315 u120 120),(R Z7091 u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z917,(R Z4783 u76 76),Z917,Z917⟩,⟨(R Z1789 u43 43),(R (R Z5578 u56 56) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2506 u108 108),Z6717,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3546,(R Z7356 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R Z7578 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1959,Z5752,Z1959,Z1959⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6852 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4188 u84 84),(R Z7754 u28 28),(R u71 Z364 71)⟩,⟨Z1490,(R (R Z5255 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2136,Z6018,Z2136,Z2136⟩,⟨(R u57 Z3019 57),(R Z6978 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z764,Z4559,Z764,Z764⟩,⟨(R u65 Z1689 65),(R Z5391 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2365 62),Z6450,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3359,(R Z7124 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z980,(R Z4816 u76 76),Z980,Z980⟩,⟨Z1824,Z5630,Z1824,Z1824⟩,⟨Z2576,Z6742,Z2576,Z2576⟩,⟨Z3608,Z7405,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z194,Z3863,Z7603,Z194⟩,⟨Z1193,(R Z5138 u84 84),Z1193,Z1193⟩,⟨(R u7 Z1981 7),Z5782,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),(R Z6874 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z456,(R Z4264 u90 90),(R Z7808 u108 108),Z456⟩,⟨(R Z1574 u27 27),Z5293,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2188 u108 108),Z6111,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7023 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4664 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1732,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1732,Z1732⟩,⟨(R Z2426 u43 43),(R Z6538 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3451,Z7153,Z3451,Z3451⟩⟩,⟨⟨Z1054,(R Z4847 u76 76),Z1054,Z1054⟩,⟨Z1847,Z5664,Z1847,Z1847⟩,⟨Z2610,Z6786,Z2610,Z2610⟩,⟨Z3644,(R (R Z7449 u28 28) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z7506,(R u65 Z20 65)⟩,⟨(R Z1102 u30 30),(R Z4888 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1897 u53 53),(R (R Z5699 u56 56) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2652,Z6809,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3985 u76 76) u90 90),Z7673,(R u7 Z302 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,(R (R Z5850 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2868,Z6900,Z2868,Z2868⟩⟩,⟨⟨(R u14 Z605 14),Z4380,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5342 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2310,Z6322,Z2310,Z2310⟩,⟨Z3257,Z7073,Z3257,Z3257⟩⟩,⟨⟨Z880,(R (R Z4761 u76 76) u84 84),Z880,Z880⟩,⟨Z1758,(R (R Z5548 u56 56) u120 120),Z1758,Z1758⟩,⟨(R Z2480 u64 64),(R Z6674 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3519,Z7302,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7539,(R u1 Z45 1)⟩,⟨Z1125,(R Z5067 u84 84),Z1125,Z1125⟩,⟨Z1937,Z5731,Z1937,Z1937⟩,⟨Z2681,Z6834,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z336 7),(R Z4144 u84 84),(R Z7723 u108 108),(R u7 Z336 7)⟩,⟨(R u91 Z1427 91),(R Z5206 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2080 u120 120),Z5970,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2953 121),Z6940,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4448,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1652,(R Z5368 u90 90),Z1652,Z1652⟩,⟨(R Z2344 u125 125),(R Z6386 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3321,Z7101,Z3321,Z3321⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4788 u76 76) u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u107 Z1796 107),Z5588,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6724,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3563,Z7371,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z161,Z3821,Z7586,Z161⟩,⟨(R u71 Z1161 71),(R Z5107 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,Z5766,Z1963,Z1963⟩,⟨(R u117 Z2755 117),Z6858,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4215,(R (R Z7764 u28 28) u108 108),(R u71 Z368 71)⟩,⟨(R Z1498 u125 125),(R (R Z5265 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2157,Z6046,Z2157,Z2157⟩,⟨(R Z3092 u64 64),(R Z6993 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z4579 u56 56) u120 120),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1698 65),(R Z5396 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2380 126),(R Z6478 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,(R Z7130 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z989,(R Z4824 u76 76),Z989,Z989⟩,⟨Z1828,(R (R Z5635 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2584,Z6747,Z2584,Z2584⟩,⟨Z3613,Z7415,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3873,Z7613,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1990 7),Z5817,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6883,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R Z4283 u90 90),Z7817,(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90)⟩,⟨(R Z1579 u27 27),Z5301,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6127,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 Z3200 126),Z7053,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4688,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,Z5511,Z1738,Z1738⟩,⟨Z2430,(R Z6551 u28 28),Z2430,Z2430⟩,⟨Z3458,(R Z7159 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1854,(R (R Z5669 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2619,Z6792,Z2619,Z2619⟩,⟨Z3651,Z7469,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3727,Z7513,(R u65 Z30 65)⟩,⟨Z1107,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1107,Z1107⟩,⟨(R u117 Z1905 117),(R (R Z5706 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2661 u123 123),Z6813,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3996 u76 76),(R Z7689 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2054 u56 56),Z5856,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2939 57),(R Z6922 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z646 u73 73) u78 78) u79 79),Z4400,(R (R (R Z646 u73 73) u78 78) u79 79),(R (R (R Z646 u73 73) u78 78) u79 79)⟩,⟨Z1637,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1637,Z1637⟩,⟨Z2320,Z6342,Z2320,Z2320⟩,⟨(R Z3261 u125 125),Z7077,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z897,(R Z4771 u76 76),Z897,Z897⟩,⟨Z1762,Z5560,Z1762,Z1762⟩,⟨Z2489,(R Z6694 u108 108),Z2489,Z2489⟩,⟨Z3525,(R Z7316 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,Z7546,(R u65 Z65 65)⟩,⟨Z1129,(R (R Z5074 u84 84) u90 90),Z1129,Z1129⟩,⟨Z1945,Z5737,Z1945,Z1945⟩,⟨Z2694,(R Z6841 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z340 7),(R Z4163 u84 84),(R Z7741 u28 28),(R u7 Z340 7)⟩,⟨Z1464,Z5229,Z1464,Z1464⟩,⟨(R u57 Z2089 57),(R Z5990 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6952,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z713 7),Z4485,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,(R Z5374 u90 90),Z1656,Z1656⟩,⟨Z2348,(R Z6410 u28 28),Z2348,Z2348⟩,⟨Z3333,(R Z7108 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4793 u76 76) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u107 Z1805 107),Z5600,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2547 121),Z6733,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,Z7383,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z165,Z3830,(R Z7591 u28 28),Z165⟩,⟨(R u71 Z1169 71),(R Z5117 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1969,(R (R Z5771 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u117 Z2764 117),Z6864,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4232,Z7782,(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),Z5270,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2162,Z6055,Z2162,Z2162⟩,⟨Z3115,(R Z6999 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z804,Z4624,Z804,Z804⟩,⟨Z1706,(R Z5401 u90 90),Z1706,Z1706⟩,⟨(R u126 Z2391 126),Z6502,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,(R Z7134 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z996 u28 28),(R Z4832 u76 76),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1832,(R (R Z5644 u56 56) u120 120),Z1832,Z1832⟩,⟨Z2590,Z6772,Z2590,Z2590⟩,⟨Z3619,Z7420,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3877,(R Z7619 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5150 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1996 7),Z5822,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,Z6888,Z2825,Z2825⟩⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u90 90),(R Z4292 u90 90),(R Z7828 u108 108),(R (R (R Z491 u73 73) u78 78) u90 90)⟩,⟨(R u91 Z1586 91),(R (R Z5310 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2255,Z6146,Z2255,Z2255⟩,⟨(R u126 Z3204 126),(R Z7058 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4700 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z5525,Z1743,Z1743⟩,⟨(R u107 Z2438 107),Z6574,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3491,Z7165,Z3491,Z3491⟩⟩,⟨⟨Z1077,(R Z4862 u76 76),Z1077,Z1077⟩,⟨Z1863,(R (R Z5684 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2630,(R Z6796 u28 28),Z2630,Z2630⟩,⟨Z3670,Z7477,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,Z7486,(R u1 Z6 1)⟩,⟨Z1088,(R (R (R Z4880 u56 56) u76 76) u120 120),Z1088,Z1088⟩,⟨(R Z1869 u108 108),(R (R Z5690 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2640,Z6801,Z2640,Z2640⟩⟩,⟨⟨Z289,Z3882,(R Z7628 u108 108),Z289⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5165 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2013 71),Z5837,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2850 u56 56),Z6893,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z564,(R Z4311 u90 90),(R Z7851 u108 108),Z564⟩,⟨(R u91 Z1597 91),(R Z5330 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2260,Z6163,Z2260,Z2260⟩,⟨(R u126 Z3209 126),(R Z7064 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z866,(R (R Z4727 u56 56) u120 120),Z866,Z866⟩,⟨Z1751,Z5534,Z1751,Z1751⟩,⟨Z2459,Z6622,Z2459,Z2459⟩,⟨Z3503,Z7293,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R Z7518 u108 108),(R u1 Z37 1)⟩,⟨Z1115,(R (R Z5057 u84 84) u90 90),Z1115,Z1115⟩,⟨Z1925,Z5712,Z1925,Z1925⟩,⟨Z2668,Z6822,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4039 u56 56) u76 76) u120 120),Z7699,(R u71 Z322 71)⟩,⟨(R u91 (R u75 Z1373 75) 91),(R Z5195 u90 90),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨Z2067,Z5868,Z2067,Z2067⟩,⟨(R u57 Z2944 57),(R Z6928 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4417,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1642,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1642,Z1642⟩,⟨Z2328,(R Z6362 u28 28),Z2328,Z2328⟩,⟨(R u126 Z3302 126),(R Z7085 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4778 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1771,Z5570,Z1771,Z1771⟩,⟨(R Z2503 u108 108),Z6713,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3533,(R Z7339 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R Z7562 u108 108),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1953,Z5746,Z1953,Z1953⟩,⟨(R (R Z2714 u84 84) u120 120),Z6849,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7749 u28 28),(R u71 Z361 71)⟩,⟨Z1484,Z5241,Z1484,Z1484⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6006,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6967 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z758,Z4524,Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5380 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2360 62),Z6430,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,Z7120,Z3353,Z3353⟩⟩,⟨⟨Z974,(R Z4813 u76 76),Z974,Z974⟩,⟨Z1821,Z5616,Z1821,Z1821⟩,⟨Z2567,Z6739,Z2567,Z2567⟩,⟨Z3595,Z7400,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3860,(R Z7596 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨Z1177,(R Z5131 u84 84),Z1177,Z1177⟩,⟨Z1975,Z5778,Z1975,Z1975⟩,⟨(R (R u117 Z2771 117) u125 125),Z6869,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u14 Z451 14),(R Z4259 u90 90),(R Z7799 u108 108),(R u14 Z451 14)⟩,⟨Z1557,Z5286,Z1557,Z1557⟩,⟨(R Z2185 u108 108),Z6078,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3123 u108 108),Z7016,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4651,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1724,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1724,Z1724⟩,⟨Z2405,Z6526,Z2405,Z2405⟩,⟨Z3434,Z7147,Z3434,Z3434⟩⟩,⟨⟨(R Z1049 u53 53),(R Z4841 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1837,Z5657,Z1837,Z1837⟩,⟨Z2605,(R Z6783 u28 28),Z2605,Z2605⟩,⟨Z3637,(R Z7445 u28 28),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z7495,(R u1 Z14 1)⟩,⟨(R Z1097 u30 30),(R Z4884 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1893,(R (R Z5695 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2646,Z6806,Z2646,Z2646⟩⟩,⟨⟨Z296,(R (R Z3979 u76 76) u84 84),Z7661,Z296⟩,⟨(R u57 Z1245 57),(R Z5171 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2021 71),Z5842,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2864 117),(R Z6897 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z599,Z4376,Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5338 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2266 u43 43),Z6305,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R Z3232 u64 64),Z7070,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z877,(R (R Z4754 u76 76) u84 84),Z877,Z877⟩,⟨Z1755,Z5540,Z1755,Z1755⟩,⟨(R Z2475 u64 64),Z6646,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3510,Z7299,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3753,(R (R Z7527 u28 28) u108 108),(R u1 Z42 1)⟩,⟨Z1121,(R Z5063 u84 84),Z1121,Z1121⟩,⟨Z1931,Z5725,Z1931,Z1931⟩,⟨Z2675,Z6831,Z2675,Z2675⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4128 u84 84) u90 90),(R Z7708 u108 108),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R Z5201 u90 90),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R Z2077 u120 120),Z5955,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2948 57),(R Z6936 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z667 14),Z4439,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1649,(R Z5365 u90 90),Z1649,Z1649⟩,⟨Z2336,Z6378,Z2336,Z2336⟩,⟨Z3317,Z7093,Z3317,Z3317⟩⟩,⟨⟨Z921,(R (R Z4785 u76 76) u90 90),Z921,Z921⟩,⟨(R Z1790 u43 43),(R (R Z5584 u56 56) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2507,Z6718,Z2507,Z2507⟩,⟨Z3547,(R (R Z7358 u28 28) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,Z7581,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5102 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1960,Z5761,Z1960,Z1960⟩,⟨(R (R Z2718 u84 84) u120 120),Z6854,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4191 u90 90),(R (R Z7755 u28 28) u108 108),(R u71 Z365 71)⟩,⟨(R Z1495 u125 125),Z5257,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2138,Z6022,Z2138,Z2138⟩,⟨(R u57 Z3020 57),Z6986,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z770 14),Z4560,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1692 65),(R Z5392 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6462,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3372,Z7126,Z3372,Z3372⟩⟩,⟨⟨Z982,(R Z4818 u76 76),Z982,Z982⟩,⟨Z1825,Z5631,Z1825,Z1825⟩,⟨Z2579,Z6743,Z2579,Z2579⟩,⟨Z3609,Z7406,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,Z7605,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,(R Z5140 u84 84),Z1199,Z1199⟩,⟨(R u7 Z1984 7),(R (R Z5786 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2792 62),Z6876,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u14 Z457 14),(R Z4271 u90 90),Z7810,(R u14 Z457 14)⟩,⟨(R Z1575 u27 27),(R (R Z5295 u56 56) u120 120),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R u107 Z2226 107),Z6114,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3181 62),Z7024,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z823 1),Z4676,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1734,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1734,Z1734⟩,⟨(R Z2427 u43 43),(R Z6542 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3452,(R Z7154 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4848 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1848,Z5665,Z1848,Z1848⟩,⟨Z2611,Z6787,Z2611,Z2611⟩,⟨Z3645,Z7455,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R Z7508 u108 108),(R u65 Z22 65)⟩,⟨Z1103,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1103,Z1103⟩,⟨Z1899,Z5700,Z1899,Z1899⟩,⟨Z2655,Z6810,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3987 u76 76) u90 90),(R Z7674 u108 108),(R u7 Z305 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5178 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2041,(R (R Z5851 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2869,Z6918,Z2869,Z2869⟩⟩,⟨⟨(R u14 Z606 14),Z4383,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1633,(R Z5344 u90 90),Z1633,Z1633⟩,⟨Z2316,Z6330,Z2316,Z2316⟩,⟨(R (R Z3258 u123 123) u125 125),Z7074,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z882,(R (R Z4762 u76 76) u84 84),Z882,Z882⟩,⟨Z1759,Z5549,Z1759,Z1759⟩,⟨Z2482,Z6678,Z2482,Z2482⟩,⟨Z3521,(R Z7303 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z7540,(R u65 Z62 65)⟩,⟨Z1126,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1126,Z1126⟩,⟨Z1939,Z5732,Z1939,Z1939⟩,⟨Z2682,(R Z6835 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z337 7),(R Z4151 u84 84),(R Z7728 u108 108),(R u7 Z337 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5207 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2081 u120 120),Z5974,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2961 121),Z6941,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4452,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1653,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1653,Z1653⟩,⟨(R Z2345 u125 125),Z6394,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3322,Z7102,Z3322,Z3322⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4789 u76 76) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1797,Z5591,Z1797,Z1797⟩,⟨(R u121 Z2541 121),Z6725,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z7375,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z162,Z3823,(R Z7588 u28 28),Z162⟩,⟨(R u71 Z1163 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1965,Z5767,Z1965,Z1965⟩,⟨(R u117 Z2757 117),(R Z6859 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4223,Z7774,(R u71 Z369 71)⟩,⟨(R Z1499 u125 125),Z5266,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2159,Z6050,Z2159,Z2159⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6995 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z775,(R (R Z4580 u56 56) u120 120),Z775,Z775⟩,⟨(R u65 Z1701 65),(R Z5397 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2382 126),Z6486,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7131 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z992 u28 28),(R Z4825 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1829,Z5636,Z1829,Z1829⟩,⟨Z2585,Z6764,Z2585,Z2585⟩,⟨Z3615,Z7416,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3874,(R Z7614 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5146 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u7 Z1992 7),Z5818,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2815 126),Z6885,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R Z488 u73 73) u76 76) u78 78),(R Z4284 u90 90),(R Z7819 u108 108),(R (R (R Z488 u73 73) u76 76) u78 78)⟩,⟨(R u91 Z1580 91),Z5302,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6130 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u126 Z3201 126),Z7054,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4691,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,(R (R Z5518 u56 56) u120 120),Z1739,Z1739⟩,⟨(R u107 Z2432 107),(R (R Z6554 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3469,Z7161,Z3469,Z3469⟩⟩,⟨⟨(R u117 Z1067 117),(R Z4858 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1856,Z5670,Z1856,Z1856⟩,⟨Z2620,Z6793,Z2620,Z2620⟩,⟨Z3661,(R Z7470 u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3729,Z7514,(R u65 Z33 65)⟩,⟨Z1108,(R Z4897 u76 76),Z1108,Z1108⟩,⟨(R u117 Z1911 117),Z5707,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2663 u123 123),(R Z6814 u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4011 u76 76),(R Z7690 u28 28),(R u7 Z316 7)⟩,⟨(R u91 Z1368 91),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2055 u56 56),(R (R Z5860 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2940 57),Z6924,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R Z647 u73 73) u78 78) u79 79),Z4404,(R (R (R Z647 u73 73) u78 78) u79 79),(R (R (R Z647 u73 73) u78 78) u79 79)⟩,⟨Z1638,(R Z5350 u90 90),Z1638,Z1638⟩,⟨Z2321,Z6350,Z2321,Z2321⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7078 u108 108),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨Z909,(R Z4772 u76 76),Z909,Z909⟩,⟨Z1763,(R (R Z5563 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2495,(R Z6695 u108 108),Z2495,Z2495⟩,⟨Z3527,(R Z7322 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,Z7547,(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1948,(R (R Z5740 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2695,(R Z6842 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z341 7),(R Z4168 u84 84),(R Z7742 u28 28),(R u7 Z341 7)⟩,⟨(R Z1469 u30 30),(R (R Z5232 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2093 57),(R Z5991 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6953,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4504 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1657,(R Z5375 u90 90),Z1657,Z1657⟩,⟨(R u62 Z2351 62),(R Z6411 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,Z7112,Z3337,Z3337⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4794 u76 76) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1814 u67 67),(R (R Z5605 u56 56) u120 120),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u121 Z2548 121),Z6734,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R Z7384 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z166,Z3833,(R Z7592 u28 28),Z166⟩,⟨(R u71 Z1171 71),(R Z5119 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1971,Z5772,Z1971,Z1971⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6865 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z440,Z4236,(R Z7783 u108 108),Z440⟩,⟨(R (R Z1547 u78 78) u90 90),Z5271,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2167,Z6058,Z2167,Z2167⟩,⟨(R (R Z3118 u108 108) u123 123),Z7003,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),Z4627,(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1712,(R Z5402 u90 90),Z1712,Z1712⟩,⟨(R Z2396 u78 78),Z6506,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3388,(R Z7135 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z1023,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1023,Z1023⟩,⟨Z1833,Z5646,Z1833,Z1833⟩,⟨Z2596,Z6773,Z2596,Z2596⟩,⟨Z3620,Z7421,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3878,Z7620,Z247⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5151 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1997 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2842,Z6889,Z2842,Z2842⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4296 u90 90),(R Z7833 u108 108),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1588,(R (R Z5311 u56 56) u120 120),Z1588,Z1588⟩,⟨Z2256,Z6150,Z2256,Z2256⟩,⟨(R u126 Z3205 126),Z7060,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4704,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z5527,Z1744,Z1744⟩,⟨(R u107 Z2439 107),(R Z6586 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3495,Z7166,Z3495,Z3495⟩⟩,⟨⟨Z1079,(R Z4863 u76 76),Z1079,Z1079⟩,⟨(R Z1865 u108 108),Z5685,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2632,Z6797,Z2632,Z2632⟩,⟨Z3672,Z7478,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7490,(R u1 Z7 1)⟩,⟨Z1089,(R Z4881 u76 76),Z1089,Z1089⟩,⟨(R Z1870 u108 108),Z5691,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2642,(R Z6802 u108 108),Z2642,Z2642⟩⟩,⟨⟨Z292,Z3883,Z7637,Z292⟩,⟨Z1235,(R Z5166 u84 84),Z1235,Z1235⟩,⟨(R u71 Z2016 71),Z5838,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2851 u53 53),Z6894,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z4312 u90 90),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R Z1603 u79 79),(R Z5332 u90 90),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2261,Z6166,Z2261,Z2261⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7066,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z873,(R (R Z4728 u56 56) u120 120),Z873,Z873⟩,⟨Z1752,Z5535,Z1752,Z1752⟩,⟨Z2461,Z6626,Z2461,Z2461⟩,⟨Z3505,Z7294,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,Z7519,(R u1 Z38 1)⟩,⟨Z1116,(R Z5059 u84 84),Z1116,Z1116⟩,⟨Z1927,(R (R Z5714 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2669,Z6823,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4040 u56 56) u76 76) u120 120),Z7703,(R u71 Z325 71)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R Z5197 u90 90),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨Z2069,(R (R Z5872 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u57 Z2945 57),Z6932,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u14 Z661 14),Z4420,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1643,(R Z5361 u90 90),Z1643,Z1643⟩,⟨Z2330,(R Z6363 u28 28),Z2330,Z2330⟩,⟨(R u126 Z3303 126),Z7089,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1787 u43 43),(R (R Z5574 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2504,Z6715,Z2504,Z2504⟩,⟨Z3534,Z7347,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R Z7568 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,(R (R Z5750 u56 56) u120 120),Z1954,Z1954⟩,⟨(R (R Z2715 u84 84) u120 120),Z6850,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4184 u84 84),(R (R Z7750 u28 28) u108 108),(R u71 Z362 71)⟩,⟨Z1485,(R (R Z5244 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6010,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6969,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u14 Z759 14),Z4527,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u1 Z1668 1),(R Z5381 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2362 62),(R Z6434 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3355,Z7122,Z3355,Z3355⟩⟩,⟨⟨Z976,(R Z4814 u76 76),Z976,Z976⟩,⟨Z1822,Z5625,Z1822,Z1822⟩,⟨Z2572,Z6740,Z2572,Z2572⟩,⟨Z3596,(R Z7401 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3861,Z7599,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1182,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨Z1976,(R (R Z5780 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2772,Z6871,Z2772,Z2772⟩⟩,⟨⟨(R u14 Z452 14),(R Z4260 u90 90),Z7801,(R u14 Z452 14)⟩,⟨Z1562,(R (R Z5289 u56 56) u120 120),Z1562,Z1562⟩,⟨(R Z2186 u108 108),Z6079,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7017,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z811,Z4652,Z811,Z811⟩,⟨Z1726,(R Z5410 u90 90),Z1726,Z1726⟩,⟨Z2411,Z6527,Z2411,Z2411⟩,⟨Z3437,(R Z7148 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z1051,(R Z4842 u76 76),Z1051,Z1051⟩,⟨Z1838,(R (R Z5660 u56 56) u120 120),Z1838,Z1838⟩,⟨Z2607,Z6784,Z2607,Z2607⟩,⟨Z3641,(R Z7447 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R Z7497 u108 108),(R u1 Z17 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1894 u53 53),Z5696,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2649,Z6807,Z2649,Z2649⟩⟩,⟨⟨(R Z297 u78 78),(R Z3983 u76 76),Z7665,(R Z297 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5172 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u71 Z2022 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2865 117),Z6898,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u14 Z602 14),Z4377,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5339 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2267 u43 43),Z6306,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3233 u64 64),Z7071,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z878,(R (R Z4755 u76 76) u84 84),Z878,Z878⟩,⟨Z1756,Z5543,Z1756,Z1756⟩,⟨(R Z2477 u64 64),Z6650,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3512,Z7300,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R Z7529 u28 28),(R u1 Z43 1)⟩,⟨Z1123,(R Z5065 u84 84),Z1123,Z1123⟩,⟨Z1934,Z5726,Z1934,Z1934⟩,⟨Z2676,Z6832,Z2676,Z2676⟩⟩,⟨⟨Z334,(R Z4136 u84 84),(R Z7714 u108 108),Z334⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z5202 u90 90),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨Z2078,Z5958,Z2078,Z2078⟩,⟨(R u121 Z2951 121),Z6938,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4443,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1650,(R Z5366 u90 90),Z1650,Z1650⟩,⟨Z2339,Z6379,Z2339,Z2339⟩,⟨Z3318,Z7096,Z3318,Z3318⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4786 u76 76) u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1791 u43 43),(R (R Z5585 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2509 57),Z6722,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z7364,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z7582,Z141⟩,⟨(R u7 Z1149 7),(R Z5103 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1961,Z5762,Z1961,Z1961⟩,⟨(R u117 Z2746 117),Z6856,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4208,(R (R Z7759 u28 28) u108 108),(R u71 Z366 71)⟩,⟨(R Z1496 u125 125),Z5258,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2147,Z6026,Z2147,Z2147⟩,⟨(R u57 Z3029 57),(R Z6988 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u14 Z771 14),Z4563,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1694 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6466,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3373,(R Z7128 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z983,(R Z4820 u76 76),Z983,Z983⟩,⟨Z1826,Z5632,Z1826,Z1826⟩,⟨Z2581,(R Z6744 u108 108),Z2581,Z2581⟩,⟨Z3610,Z7412,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,Z7607,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,(R Z5141 u84 84),Z1203,Z1203⟩,⟨(R u7 Z1986 7),(R (R Z5787 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6879 u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4275 u90 90),(R Z7813 u108 108),(R u14 Z459 14)⟩,⟨Z1577,Z5297,Z1577,Z1577⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6118,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u62 Z3191 62),Z7026,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4681 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z5417 u90 90),Z1735,Z1735⟩,⟨(R u107 Z2428 107),(R Z6546 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3454,Z7156,Z3454,Z3454⟩⟩,⟨⟨(R u117 Z1058 117),(R Z4852 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1850,Z5666,Z1850,Z1850⟩,⟨Z2612,Z6788,Z2612,Z2612⟩,⟨Z3647,Z7459,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,Z7509,(R u65 Z23 65)⟩,⟨Z1104,(R Z4892 u76 76),Z1104,Z1104⟩,⟨(R u117 Z1900 117),Z5701,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2658,Z6811,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3988 u76 76) u90 90),Z7676,(R u7 Z306 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2052,Z5852,Z2052,Z2052⟩,⟨(R Z2876 u120 120),Z6919,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u14 Z609 14),Z4391,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1634,(R Z5346 u90 90),Z1634,Z1634⟩,⟨Z2318,(R Z6334 u108 108),Z2318,Z2318⟩,⟨(R (R Z3259 u123 123) u125 125),Z7075,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z884,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z884,Z884⟩,⟨Z1760,Z5550,Z1760,Z1760⟩,⟨Z2484,Z6682,Z2484,Z2484⟩,⟨Z3522,Z7308,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z7541,(R u65 Z63 65)⟩,⟨Z1127,(R Z5071 u84 84),Z1127,Z1127⟩,⟨Z1940,(R (R Z5735 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2686,Z6837,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z338 7),(R Z4159 u84 84),(R Z7729 u108 108),(R u7 Z338 7)⟩,⟨Z1447,Z5224,Z1447,Z1447⟩,⟨(R Z2082 u120 120),Z5978,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2962 121),(R Z6942 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z4459 u56 56) u120 120),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1654,(R Z5371 u90 90),Z1654,Z1654⟩,⟨(R Z2346 u125 125),Z6406,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3326,(R Z7103 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4791 u76 76) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u107 Z1799 107),(R (R Z5595 u56 56) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2542 121),Z6726,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z7377,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z163,Z3824,(R Z7589 u28 28),Z163⟩,⟨(R u71 Z1165 71),(R Z5114 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1966,Z5768,Z1966,Z1966⟩,⟨(R u117 Z2758 117),Z6861,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4227,Z7777,(R u71 Z370 71)⟩,⟨(R u126 Z1530 126),Z5267,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2160,Z6051,Z2160,Z2160⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6996 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z777,Z4587,Z777,Z777⟩,⟨(R u65 Z1703 65),(R Z5398 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),(R Z6494 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,(R Z7132 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z994 u28 28),(R Z4828 u76 76),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1830,Z5637,Z1830,Z1830⟩,⟨Z2586,Z6765,Z2586,Z2586⟩,⟨Z3616,Z7417,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,Z7616,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,(R Z5147 u84 84),Z1210,Z1210⟩,⟨(R u7 Z1993 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),Z6886,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R Z4288 u90 90),(R Z7823 u108 108),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90)⟩,⟨Z1583,(R (R Z5304 u56 56) u120 120),Z1583,Z1583⟩,⟨Z2253,Z6134,Z2253,Z2253⟩,⟨(R u126 Z3202 126),Z7055,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4692,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,Z5519,Z1740,Z1740⟩,⟨(R u107 Z2433 107),(R Z6562 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3471,(R Z7163 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z1070,(R Z4860 u76 76),Z1070,Z1070⟩,⟨Z1857,Z5671,Z1857,Z1857⟩,⟨Z2623,Z6794,Z2623,Z2623⟩,⟨Z3663,Z7474,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3733,Z7515,(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1110,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1110,Z1110⟩,⟨(R u117 Z1914 117),Z5709,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2664 u123 123),Z6816,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4012 u76 76),(R Z7691 u28 28),(R u7 Z317 7)⟩,⟨(R u91 Z1369 91),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2057,(R (R Z5861 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u57 Z2941 57),Z6925,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R Z4409 u56 56) u120 120),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1639,(R Z5351 u90 90),Z1639,Z1639⟩,⟨Z2323,Z6354,Z2323,Z2323⟩,⟨(R u126 Z3291 126),Z7080,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4773 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1764,Z5564,Z1764,Z1764⟩,⟨Z2500,(R Z6698 u108 108),Z2500,Z2500⟩,⟨Z3528,Z7326,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R Z7548 u108 108),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1949,Z5741,Z1949,Z1949⟩,⟨Z2700,(R Z6843 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z342 7),(R Z4172 u84 84),(R Z7743 u28 28),(R u7 Z342 7)⟩,⟨(R Z1470 u30 30),Z5233,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5994,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6955 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4515,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1658,(R Z5376 u90 90),Z1658,Z1658⟩,⟨(R u62 Z2354 62),Z6418,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,Z7113,Z3341,Z3341⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6735,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3589,Z7386,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z180,Z3854,(R (R Z7593 u28 28) u108 108),Z180⟩,⟨(R u71 Z1172 71),(R Z5120 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1972,Z5773,Z1972,Z1972⟩,⟨(R (R u117 Z2767 117) u125 125),Z6866,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u14 Z441 14),(R (R Z4243 u56 56) u120 120),(R Z7787 u108 108),(R u14 Z441 14)⟩,⟨Z1553,(R (R Z5274 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2171,(R Z6062 u28 28),Z2171,Z2171⟩,⟨(R Z3119 u123 123),(R Z7005 u108 108),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R (R Z4639 u56 56) u120 120),(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨Z1718,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1718,Z1718⟩,⟨Z2401,Z6510,Z2401,Z2401⟩,⟨Z3390,(R Z7136 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z1044,(R Z4836 u76 76),Z1044,Z1044⟩,⟨Z1834,(R (R Z5650 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2598,Z6779,Z2598,Z2598⟩,⟨Z3632,Z7428,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3879,Z7622,(R u14 Z267 14)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5152 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2007 71),(R (R Z5829 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2843,Z6890,Z2843,Z2843⟩⟩,⟨⟨Z557,(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z7839 u108 108),Z557⟩,⟨(R u91 Z1590 91),Z5312,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2257,(R Z6154 u108 108),Z2257,Z2257⟩,⟨(R u126 Z3206 126),Z7061,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4708,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R (R Z5529 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u107 Z2444 107),Z6594,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3498,(R Z7168 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z1080,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1080,Z1080⟩,⟨(R Z1866 u108 108),Z5686,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2634,Z6798,Z2634,Z2634⟩,⟨Z3675,(R Z7479 u108 108),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3694,(R Z7491 u28 28),(R u1 Z10 1)⟩,⟨Z1092,(R Z4882 u76 76),Z1092,Z1092⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨Z2643,Z6804,Z2643,Z2643⟩⟩,⟨⟨(R Z294 u78 78),Z3885,(R Z7639 u108 108),(R Z294 u78 78)⟩,⟨(R u57 Z1242 57),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2862 117),Z6895,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R (R Z571 u11 11) u28 28),Z4371,(R (R Z571 u11 11) u28 28),(R (R Z571 u11 11) u28 28)⟩,⟨Z1606,(R Z5335 u90 90),Z1606,Z1606⟩,⟨Z2262,Z6286,Z2262,Z2262⟩,⟨Z3211,Z7068,Z3211,Z3211⟩⟩,⟨⟨Z875,(R (R Z4751 u76 76) u84 84),Z875,Z875⟩,⟨Z1753,Z5536,Z1753,Z1753⟩,⟨Z2463,(R Z6638 u108 108),Z2463,Z2463⟩,⟨Z3506,Z7295,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,Z7520,(R u1 Z39 1)⟩,⟨Z1118,(R Z5060 u84 84),Z1118,Z1118⟩,⟨Z1928,Z5715,Z1928,Z1928⟩,⟨Z2670,(R Z6829 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z326 71),(R Z4124 u84 84),Z7705,(R u71 Z326 71)⟩,⟨(R u91 Z1378 91),(R Z5198 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2071,Z5947,Z2071,Z2071⟩,⟨(R u57 Z2946 57),Z6933,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4427,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1644,(R Z5362 u90 90),Z1644,Z1644⟩,⟨Z2332,Z6370,Z2332,Z2332⟩,⟨(R u126 Z3306 126),Z7090,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4782 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1788,Z5576,Z1788,Z1788⟩,⟨(R Z2505 u108 108),Z6716,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3545,(R Z7349 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,Z7572,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,(R (R Z5751 u56 56) u120 120),Z1957,Z1957⟩,⟨(R Z2716 u84 84),Z6851,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4187 u84 84),(R Z7752 u28 28),(R u71 Z363 71)⟩,⟨Z1487,Z5248,Z1487,Z1487⟩,⟨(R u121 Z2126 121),(R Z6014 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6976,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u14 Z761 14),(R (R Z4543 u56 56) u120 120),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u1 Z1672 1),(R Z5390 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6442,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3357,Z7123,Z3357,Z3357⟩⟩,⟨⟨Z977,(R Z4815 u76 76),Z977,Z977⟩,⟨Z1823,(R (R Z5629 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2573,Z6741,Z2573,Z2573⟩,⟨Z3606,Z7402,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3862,(R Z7601 u108 108),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1183,(R Z5136 u84 84),Z1183,Z1183⟩,⟨Z1977,Z5781,Z1977,Z1977⟩,⟨(R u62 Z2789 62),Z6873,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4263 u90 90),Z7806,(R u14 Z453 14)⟩,⟨Z1563,Z5292,Z1563,Z1563⟩,⟨Z2187,Z6094,Z2187,Z2187⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7022,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4663 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R Z5411 u90 90),Z1729,Z1729⟩,⟨(R Z2423 u43 43),Z6530,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3439,Z7150,Z3439,Z3439⟩⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1845,Z5662,Z1845,Z1845⟩,⟨Z2608,Z6785,Z2608,Z2608⟩,⟨Z3642,(R Z7448 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,Z7499,(R u1 Z18 1)⟩,⟨(R Z1101 u30 30),(R Z4887 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1895 u53 53),Z5697,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2651,(R Z6808 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R Z298 u78 78),(R Z3984 u76 76),Z7667,(R Z298 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5173 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u71 Z2023 71),Z5846,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2866 117),Z6899,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u14 Z603 14),Z4379,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5341 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2295,(R Z6310 u28 28),Z2295,Z2295⟩,⟨(R Z3234 u64 64),(R Z7072 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z879,(R (R Z4756 u76 76) u84 84),Z879,Z879⟩,⟨Z1757,Z5545,Z1757,Z1757⟩,⟨(R Z2478 u64 64),Z6666,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3517,Z7301,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7533,(R u1 Z44 1)⟩,⟨Z1124,(R Z5066 u84 84),Z1124,Z1124⟩,⟨Z1936,(R (R Z5729 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2680,Z6833,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z335 7),(R Z4140 u84 84),Z7716,(R u7 Z335 7)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2079 u120 120),Z5966,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2952 121),Z6939,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4444,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1651,(R Z5367 u90 90),Z1651,Z1651⟩,⟨(R Z2342 u125 125),Z6382,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3319,(R Z7097 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z940,(R (R Z4787 u76 76) u90 90),Z940,Z940⟩,⟨(R u107 Z1793 107),Z5586,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2535 121),Z6723,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,(R Z7366 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z158,Z3818,(R Z7584 u108 108),Z158⟩,⟨(R u71 Z1158 71),(R Z5105 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1962,(R (R Z5765 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u117 Z2752 117),Z6857,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z367 71),Z4211,(R Z7761 u28 28),(R u71 Z367 71)⟩,⟨(R Z1497 u125 125),Z5260,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨Z3071,Z6990,Z3071,Z3071⟩⟩,⟨⟨(R u14 Z772 14),Z4567,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u65 Z1695 65),(R Z5395 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2377 126),Z6470,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,(R Z7129 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z986,(R (R (R Z4823 u56 56) u76 76) u120 120),Z986,Z986⟩,⟨Z1827,Z5633,Z1827,Z1827⟩,⟨Z2582,Z6746,Z2582,Z2582⟩,⟨Z3611,(R Z7413 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R Z7608 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5142 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u7 Z1987 7),Z5788,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6880 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z464,(R Z4276 u90 90),Z7815,Z464⟩,⟨(R Z1578 u27 27),(R (R Z5300 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6126,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7032 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4683 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,Z5510,Z1736,Z1736⟩,⟨Z2429,(R Z6550 u28 28),Z2429,Z2429⟩,⟨Z3456,Z7158,Z3456,Z3456⟩⟩,⟨⟨(R u117 Z1062 117),(R Z4853 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1851,Z5667,Z1851,Z1851⟩,⟨Z2613,(R Z6789 u108 108),Z2613,Z2613⟩,⟨Z3649,Z7468,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3726,(R Z7512 u28 28),(R u65 Z29 65)⟩,⟨Z1105,(R Z4893 u76 76),Z1105,Z1105⟩,⟨(R u117 Z1903 117),(R (R Z5705 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2660 u123 123),Z6812,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z312 7),(R Z3995 u76 76),(R Z7683 u108 108),(R u7 Z312 7)⟩,⟨(R Z1312 u28 28),(R Z5181 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2053 u56 56),(R (R Z5854 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2938 57),Z6920,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z615,Z4396,Z615,Z615⟩,⟨Z1635,(R Z5347 u90 90),Z1635,Z1635⟩,⟨Z2319,Z6338,Z2319,Z2319⟩,⟨(R (R Z3260 u123 123) u125 125),Z7076,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z887,(R (R Z4768 u76 76) u90 90),Z887,Z887⟩,⟨Z1761,Z5559,Z1761,Z1761⟩,⟨Z2488,(R Z6690 u108 108),Z2488,Z2488⟩,⟨Z3524,Z7314,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R Z7542 u108 108),(R u65 Z64 65)⟩,⟨Z1128,(R Z5072 u84 84),Z1128,Z1128⟩,⟨Z1943,Z5736,Z1943,Z1943⟩,⟨(R Z2689 u56 56),(R Z6840 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4161 u84 84),(R Z7735 u28 28),(R u7 Z339 7)⟩,⟨Z1461,Z5227,Z1461,Z1461⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6948,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4467,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,(R Z5372 u90 90),Z1655,Z1655⟩,⟨(R Z2347 u125 125),(R Z6409 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3328,Z7105,Z3328,Z3328⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4792 u76 76) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u107 Z1802 107),Z5598,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6732,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3568,(R Z7379 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z164,Z3825,(R Z7590 u28 28),Z164⟩,⟨(R u71 Z1167 71),(R Z5116 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1968,Z5769,Z1968,Z1968⟩,⟨(R u117 Z2761 117),Z6863,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z386,Z4228,(R Z7778 u108 108),Z386⟩,⟨(R u126 Z1535 126),Z5269,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2161,Z6054,Z2161,Z2161⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6997 u28 28) u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z783,Z4623,Z783,Z783⟩,⟨(R u65 Z1704 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),(R Z6495 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,(R (R Z7133 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z995 u28 28),(R Z4831 u76 76),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1831,(R (R Z5640 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2589,Z6766,Z2589,Z2589⟩,⟨Z3618,Z7418,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3876,Z7618,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,(R Z5149 u84 84),Z1222,Z1222⟩,⟨(R u7 Z1995 7),Z5821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2818 126),Z6887,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R Z4291 u90 90),Z7825,(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨(R u91 Z1584 91),Z5306,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2254,Z6138,Z2254,Z2254⟩,⟨(R u126 Z3203 126),Z7056,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4699 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,Z5520,Z1741,Z1741⟩,⟨Z2435,(R Z6566 u28 28),Z2435,Z2435⟩,⟨Z3472,Z7164,Z3472,Z3472⟩⟩,⟨⟨Z1076,(R Z4861 u76 76),Z1076,Z1076⟩,⟨Z1860,Z5680,Z1860,Z1860⟩,⟨Z2626,Z6795,Z2626,Z2626⟩,⟨Z3665,Z7476,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3735,Z7516,Z35⟩,⟨Z1113,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1113,Z1113⟩,⟨Z1919,Z5710,Z1919,Z1919⟩,⟨(R Z2665 u123 123),Z6817,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4019 u76 76),(R (R Z7693 u28 28) u108 108),(R u71 Z318 71)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R Z5192 u84 84),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨Z2058,(R (R Z5866 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u57 Z2942 57),Z6926,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4411 u56 56) u120 120),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1640,(R Z5353 u90 90),Z1640,Z1640⟩,⟨Z2325,Z6358,Z2325,Z2325⟩,⟨(R u126 Z3293 126),Z7082,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4774 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,Z5565,Z1765,Z1765⟩,⟨(R Z2501 u108 108),Z6702,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3530,(R Z7328 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R Z7557 u108 108),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1951,Z5742,Z1951,Z1951⟩,⟨Z2706,(R (R Z6844 u28 28) u108 108),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R Z7744 u28 28) u108 108),(R u7 Z343 7)⟩,⟨(R Z1471 u30 30),Z5236,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2115 121),Z5998,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4516,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5377 u90 90),Z1659,Z1659⟩,⟨(R u62 Z2356 62),Z6422,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,(R Z7114 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z971,(R (R Z4797 u76 76) u90 90),Z971,Z971⟩,⟨Z1819,(R (R Z5614 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6737,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3591,(R Z7393 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3858,(R Z7594 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5121 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1973,(R (R Z5776 u56 56) u120 120),Z1973,Z1973⟩,⟨(R (R u117 Z2769 117) u125 125),Z6867,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4244 u56 56) u120 120),(R Z7792 u108 108),(R u14 Z446 14)⟩,⟨Z1555,Z5275,Z1555,Z1555⟩,⟨Z2180,(R Z6063 u28 28),Z2180,Z2180⟩,⟨(R (R Z3120 u108 108) u123 123),Z7007,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R (R Z4640 u56 56) u120 120),(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨Z1720,(R Z5406 u90 90),Z1720,Z1720⟩,⟨Z2403,Z6514,Z2403,Z2403⟩,⟨Z3413,Z7139,Z3413,Z3413⟩⟩,⟨⟨(R Z1046 u53 53),(R Z4837 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1835,(R (R Z5651 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2599,Z6780,Z2599,Z2599⟩,⟨Z3633,Z7438,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z270,Z3880,(R Z7623 u108 108),Z270⟩,⟨(R Z1232 u120 120),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2010 71),(R (R Z5835 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6891 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z559,(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7844 u108 108),Z559⟩,⟨(R u91 Z1592 91),(R Z5327 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2258,Z6158,Z2258,Z2258⟩,⟨(R u126 Z3207 126),Z7062,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z859,(R (R Z4723 u56 56) u120 120),Z859,Z859⟩,⟨Z1749,Z5530,Z1749,Z1749⟩,⟨(R Z2451 u79 79),Z6602,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3500,(R Z7169 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z1082,(R Z4866 u76 76),Z1082,Z1082⟩,⟨Z1867,Z5687,Z1867,Z1867⟩,⟨Z2635,Z6799,Z2635,Z2635⟩,⟨Z3677,Z7481,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40501 ok40501)
