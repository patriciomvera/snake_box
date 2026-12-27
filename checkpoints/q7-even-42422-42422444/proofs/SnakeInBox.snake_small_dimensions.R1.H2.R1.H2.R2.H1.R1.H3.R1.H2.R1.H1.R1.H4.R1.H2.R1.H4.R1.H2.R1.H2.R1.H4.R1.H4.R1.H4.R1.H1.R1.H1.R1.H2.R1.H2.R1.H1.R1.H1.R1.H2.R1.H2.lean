import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39508 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 96766150443016) (lf 155653)) (node (lf 8265006124671624773784) (lf 1008926172358901850) (lf 130853293113386) (lf 8265006124671624773784)) (node (lf 55531042054213) (lf 9150666010240467468316) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 8855355991966666555450) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 221195) (lf 963853892201398296) (lf 108861046964236) (lf 221195)) (node (lf 129204227498147) (lf 7084324427007554584600) (lf 8191291228506517274698) (lf 129204227498147)) (node (lf 1044949476249731208) (lf 1080976068271767592) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407411962027) (lf 8634058116775067467840) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237139) (lf 126453166161960) (lf 7010483408616565243930) (lf 1237139)) (node (lf 91882494649641645491159056) (lf 8265105198911463276568) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709085573321) (lf 7527172396562072010796) (lf 123709085573321) (lf 123709085573321)) (node (lf 25233924214) (lf 8043744298613848326220) (lf 25233924214) (lf 25233924214))) (node (node (lf 120409073885339) (lf 1035933474257109003) (lf 6272640672762163413028) (lf 120409073885339)) (node (lf 105015911276699) (lf 8264979100320919928860) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 7896107283534492270646) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 9150639020528540401750) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3408241) (lf 8191291192222633558024) (lf 1335431)) (node (lf 15235113123) (lf 1117015861950873696) (lf 114361021104176) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 900819985864507432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 8412724206189379584058) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 774704907143184412) (lf 6051252714582900473878) (lf 7526974222789667537028)) (node (lf 1351106279510458404) (lf 8633895965198249279512) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1679437) (lf 1080983764853276712) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 7822338331533634011208) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1745049) (lf 963864887317676076) (lf 93468823470106) (lf 1745049)) (node (lf 1466531) (lf 8634112137980363456536) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906933904) (lf 8633995055385167888428) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3187075) (lf 9150593979034708475980) (lf 3187075) (lf 3187075))) (node (node (lf 87971467575436) (lf 1008916274136809483) (lf 104464611000356) (lf 87971467575436)) (node (lf 106115691405471) (lf 7527172387765978988572) (lf 106115691405471) (lf 106115691405471)) (node (lf 696349) (lf 8043735279319965663286) (lf 696349) (lf 696349)) (node (lf 3359031) (lf 8486529217773582450784) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122437) (lf 3539321) (lf 6493947545257412608012) (lf 1122437)) (node (lf 30239321546787) (lf 1117021359777448042) (lf 127556906319946) (lf 30239321546787)) (node (lf 118211393167559) (lf 1035930175722176552) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071984270166999206) (lf 7822320312737077985344) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1302663) (lf 981870490002604060) (lf 91269531746326) (lf 1302663)) (node (lf 3288719403) (lf 7822284261949826400280) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 7084369473998944649260) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974385) (lf 8043744296414825070664) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834835) (lf 981884783653765174) (lf 130852219371546) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 1035913683047612444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 8634058105779951190060) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 8412697198885266473044) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 1026932874287022156) (lf 909828290939273254) (lf 12819095703)) (node (lf 175926223028256) (lf 8633995046589074866204) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967070935) (lf 8855419040162426601526) (lf 14967070935) (lf 14967070935)) (node (lf 3178821) (lf 5682272789415183171592) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 83571943735320) (lf 6494019602851450667020) (lf 1368199)) (node (lf 22542605918217) (lf 8855139800492854706200) (lf 114362363281476) (lf 22542605918217)) (node (lf 1477224663142154308) (lf 954873077803057192) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1080992019110461640) (lf 8043735284817523802176) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5436088337) (lf 109960223064104) (lf 7674728322658879438870) (lf 5436088337)) (node (lf 16040452267) (lf 9150485864056349065240) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 8264979109117012951084) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 8855464086054305038408) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 1008908580172857402) (lf 1044939577892519968) (lf 10805780631)) (node (lf 12416639129) (lf 9150359765465805717532) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 7527109351664846848054) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326231) (lf 8855491114249139077204) (lf 3326231) (lf 3326231))) (node (node (lf 106113677910173) (lf 1035944471588290644) (lf 7674638261661448142890) (lf 106113677910173)) (node (lf 5570601027) (lf 8634058096983858167836) (lf 5570601027) (lf 5570601027)) (node (lf 15101198496) (lf 7896071256936496496698) (lf 15101198496) (lf 15101198496)) (node (lf 3244369) (lf 87970057289736) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3408231) (lf 855785093397463048) (lf 548875)) (node (lf 1335331) (lf 1053962168901124186) (lf 936849889374634032) (lf 1335331)) (node (lf 112713432342723) (lf 900814488306286632) (lf 112713432342723) (lf 112713432342723)) (node (lf 195719848296484) (lf 8265096210403906191418) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1269899) (lf 1008889888743620632) (lf 114358605185036) (lf 1269899)) (node (lf 129205167055019) (lf 8043555118842196099096) (lf 15570960464) (lf 129205167055019)) (node (lf 99739700883462732043010058) (lf 1008922871206674472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974507) (lf 8634085138372831739968) (lf 1974507) (lf 1974507))) (node (node (lf 10403111059) (lf 131950724382760) (lf 6125057707475405668378) (lf 10403111059)) (node (lf 132504104607917) (lf 8486484142194890063896) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579145) (lf 8265042159511796252716) (lf 132505178579145) (lf 132505178579145)) (node (lf 2040040) (lf 8855401037858544992332) (lf 2040040) (lf 2040040))) (node (node (lf 8043618172539944263818) (lf 1080969473014235200) (lf 91270471270436) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 9150422815860589019164) (lf 104466155454618) (lf 104466155454618)) (node (lf 122060489244826) (lf 8486403093894271664182) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162411) (lf 8634085152666482901082) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3539313) (lf 130851011411976) (lf 1597579)) (node (lf 55528357437477) (lf 1053967666459263076) (lf 130853695766576) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 1008906378532012072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400238163494748198) (lf 9150593969139103825978) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385041) (lf 864776899422322716) (lf 7305631311597431685142) (lf 385041)) (node (lf 97318390292645) (lf 7379535382582227583000) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996997) (lf 1053965465221333032) (lf 5167996997) (lf 5167996997)) (node (lf 13503521126143398363182) (lf 8412634141893413404744) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 954848893111255172) (lf 1035922479140667403) (lf 12349292570) (lf 954848893111255172)) (node (lf 12282388627) (lf 9150666008041444212760) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 8265096202707324796972) (lf 6107603027) (lf 6107603027)) (node (lf 3350935) (lf 9150611993433217990732) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 1053952273028038728) (lf 114360215797796) (lf 4228128799)) (node (lf 12953575599) (lf 8265042150715703230492) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034775) (lf 8634031089679745056822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 8634112177562782056544) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 7674539165976971395084) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 6346382606463792283672) (lf 14899675230) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 900825483422728232) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 8412616123096857378880) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695903) (lf 1035913683047514123) (lf 1044928582104989718) (lf 1695903)) (node (lf 3154468903) (lf 8633941001194523066392) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 8043600165833586163756) (lf 7449747535) (lf 7449747535)) (node (lf 202317723467824) (lf 9150548940839411433544) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 118209782210711) (lf 1026920779927552054) (lf 6494001599448057430048) (lf 118209782210711)) (node (lf 105015777091751) (lf 6715389547731715719196) (lf 105015777091751) (lf 105015777091751)) (node (lf 186922681647172) (lf 8486511174787770613804) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326221) (lf 9150566961834990714964) (lf 3326221) (lf 3326221))) (node (node (lf 35736342749209) (lf 1053954472319729740) (lf 1044939578295173158) (lf 35736342749209)) (node (lf 106115691389105) (lf 8265096193911231774748) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038159) (lf 8855446061760190873654) (lf 14967038159) (lf 14967038159)) (node (lf 3227975) (lf 82472499068936) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926082057) (lf 774702708119928856) (lf 828759097855049740) (lf 40134926082057)) (node (lf 1333091880732508168) (lf 837753097467265048) (lf 130855037943876) (lf 1333091880732508168)) (node (lf 128107132035271) (lf 1026930672914726952) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 8634031095177303195712) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 116557292929064) (lf 1044943975268007958) (lf 11879456909)) (node (lf 1450033) (lf 8265060162915189489688) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 9150422824656682041388) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 9150620998433449492552) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805780617) (lf 1080966174210916410) (lf 1044942876427452448) (lf 10805780617)) (node (lf 12953526425) (lf 7822239228152575868956) (lf 12953526425) (lf 12953526425)) (node (lf 122060220809366) (lf 7379562420672666271798) (lf 122060220809366) (lf 122060220809366)) (node (lf 3277083) (lf 8486484176279750525014) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454623) (lf 1080980468130512980) (lf 12349423658) (lf 123708011454623)) (node (lf 14161584323) (lf 8486511165991677591580) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 7527172404258653405242) (lf 6778806339) (lf 6778806339)) (node (lf 3391829) (lf 7231862342004387381256) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 1071957875511640072) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1117012563684425818) (lf 104465416306736) (lf 11208532131)) (node (lf 125908377182403) (lf 981879282806915112) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 8855392020763685584954) (lf 15369789637) (lf 15369789637))) (node (node (lf 42334217805837) (lf 1053925884748972056) (lf 6051225692985136201750) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 8855211858086892765208) (lf 15973810286) (lf 8633913991695816810634)) (node (lf 129207314784459) (lf 1008923970718318632) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974501) (lf 8634103152771341254720) (lf 1974501) (lf 1974501))) (node (node (lf 14161240211) (lf 819749699509993516) (lf 90170288537626) (lf 14161240211)) (node (lf 1080961229026328720) (lf 8486511163792654336024) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353737) (lf 8855337969871575646252) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712007864) (lf 8486484170782192386124) (lf 16712007864) (lf 16712007864))) (node (node (lf 18143888236557) (lf 918844284475113544) (lf 93469494558756) (lf 18143888236557)) (node (lf 1564735) (lf 7896071240443822080028) (lf 1564735) (lf 1564735)) (node (lf 794715) (lf 7822338321638029361206) (lf 794715) (lf 794715)) (node (lf 3375405) (lf 8855464095949909688410) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7231799293808627335180) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 1053968763756265483) (lf 936856486981271620) (lf 10773348921001831055364)) (node (lf 56630687899719) (lf 1080963973643681832) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 9150611983537613340730) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187979) (lf 900805696709787676) (lf 8781370837496880168982) (lf 1187979)) (node (lf 11611234469) (lf 8264979098121896673304) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082885) (lf 1053967664244621352) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194319) (lf 9150503904843137646664) (lf 16175194319) (lf 16175194319))) (node (node (lf 30238650343447) (lf 864791193341919286) (lf 7453376403172240179226) (lf 30238650343447)) (node (lf 1515699) (lf 864776894657396764) (lf 1515699) (lf 1515699)) (node (lf 14430150867) (lf 8855392013067104190508) (lf 14430150867) (lf 14430150867)) (node (lf 3547567) (lf 9150639015030982262860) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 1117002667811340360) (lf 828755801064947750) (lf 6375596055)) (node (lf 12819325087) (lf 8855337961075482624028) (lf 12819325087) (lf 12819325087)) (node (lf 15101321435) (lf 8265105215404137693238) (lf 15101321435) (lf 15101321435)) (node (lf 3522875) (lf 9150666047623862812768) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 117656804573195) (lf 87970325725196) (lf 13221798021)) (node (lf 127005875298467) (lf 7379400274593406222360) (lf 107764890763326) (lf 127005875298467)) (node (lf 8486466154191170060422) (lf 981890277923356712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 8043699256020504772672) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140957193) (lf 1116978478555529244) (lf 96767089967126) (lf 1140957193)) (node (lf 7449468967) (lf 7822320290746845429784) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 8633895976193365557292) (lf 6375989319) (lf 6375989319)) (node (lf 132507192074449) (lf 8634058121173113978952) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026205551489900678) (lf 1080963975187660854) (lf 828759099197227040) (lf 7896026205551489900678)) (node (lf 105015642841239) (lf 7527046286976412385308) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 8634103141776224976940) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 8855446078252865290324) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 963886877550231636) (lf 114360350015526) (lf 53330676293661)) (node (lf 869299194036617376) (lf 8855392004271011168284) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 8855464076158700388406) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408201) (lf 6125012661583527231496) (lf 3408201) (lf 3408201)))) (node (node (node (lf 110511187435657) (lf 837753102634795032) (lf 882806691430170636) (lf 110511187435657)) (node (lf 32438613270563) (lf 954846689523728408) (lf 8781560015069509140550) (lf 32438613270563)) (node (lf 114912455598217) (lf 1117002666804314152) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545428901930) (lf 8265105220901695832128) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14026940553) (lf 119855827861544) (lf 114359276273686) (lf 14026940553)) (node (lf 35737416605713) (lf 8855355973274968883224) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 7896071249239915102252) (lf 62127843418185) (lf 62127843418185)) (node (lf 15168323762) (lf 7896161338824648720460) (lf 15168323762) (lf 15168323762))) (node (node (lf 828750302635278472) (lf 918839886160166976) (lf 111061412429856) (lf 828750302635278472)) (node (lf 1116998273120780440) (lf 8412535038512355262492) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1794139) (lf 8043645207327418089526) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 8412724221582542372950) (lf 3277089) (lf 3277089))) (node (node (lf 123705863938193) (lf 1008923973335646294) (lf 107763548586026) (lf 123705863938193)) (node (lf 15235342531) (lf 8486529180390187106332) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 8855337977568157040698) (lf 15772459235) (lf 15772459235)) (node (lf 3473755) (lf 828753600028393480) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 108860778528776) (lf 1335429)) (node (lf 11476983971) (lf 1035951066443415563) (lf 108863462883376) (lf 11476983971)) (node (lf 125907571875973) (lf 1053936877918584872) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 8855401027962940342330) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017453136398098442) (lf 1116976279800709144) (lf 7010456384819777716246) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 7822239225953552613400) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 1117010363385823272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1876141) (lf 9150620994035402981440) (lf 1876141) (lf 1876141))) (node (node (lf 1745043) (lf 900814492534374444) (lf 828755800259641370) (lf 1745043)) (node (lf 1466419) (lf 8486529178191163850776) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 8043699245025388494892) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1818814) (lf 8412724216084984234060) (lf 1818814) (lf 1818814))) (node (node (lf 10805813403) (lf 981894678989979720) (lf 96768029491236) (lf 10805813403)) (node (lf 35738356211759) (lf 8486367050803601473564) (lf 35738356211759) (lf 35738356211759)) (node (lf 794709) (lf 8486421108292781178934) (lf 794709) (lf 794709)) (node (lf 3178801) (lf 9150621008329054142554) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 1044917586317459468) (lf 2483134469)) (node (lf 15369347237) (lf 1080990363735162982) (lf 13289062470) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 954865381221548072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 8855491099955487916090) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 954848892238331932) (lf 7453223278585886048278) (lf 1695889)) (node (lf 11879686285) (lf 8855274908481676066840) (lf 11879686285) (lf 11879686285)) (node (lf 14027432133) (lf 1117019159478976552) (lf 14027432133) (lf 14027432133)) (node (lf 16040943791) (lf 8412670170690432434248) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 954863185621057590) (lf 114359544709146) (lf 47832447049751)) (node (lf 1499191) (lf 963856087935942684) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 8855401020266358947884) (lf 14698602707) (lf 14698602707)) (node (lf 3227913) (lf 8634040113371674230868) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 963882479503720524) (lf 7305703377987562766374) (lf 14966595743)) (node (lf 1581121) (lf 8043699236229295472668) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 8265123229802647207990) (lf 123710025162911) (lf 123710025162911)) (node (lf 3440961) (lf 9150666049822886068324) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 136348502523915) (lf 90169349013516) (lf 319495)) (node (lf 1035927981061849222) (lf 8264843990133075312664) (lf 7674737355146901635140) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 1053947873035026472) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 8633995066380284166208) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731785) (lf 100064618266664) (lf 12349259798) (lf 2214731785)) (node (lf 12819243183) (lf 8412616101106624823320) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 7379535393577343860780) (lf 14027448519) (lf 14027448519)) (node (lf 16175145137) (lf 8486511190180933402696) (lf 16175145137) (lf 16175145137))) (node (node (lf 1261025489527685128) (lf 900822189384204346) (lf 855785095008075808) (lf 1261025489527685128)) (node (lf 828762948696850582) (lf 8264916049926136627228) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12618104422856248672278) (lf 8855473077860397006892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211543) (lf 9150611997831264501844) (lf 3211543) (lf 3211543))) (node (node (lf 87046200935750735069642768) (lf 1008922873824018516) (lf 1071984265803972646) (lf 87046200935750735069642768)) (node (lf 106115221553312) (lf 8855401011470265925660) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101313232) (lf 9150639002936354357302) (lf 15101313232) (lf 15101313232)) (node (lf 3260747) (lf 6051252706886319079432) (lf 3260747) (lf 3260747)))) (node (node (node (lf 900803497552822404) (lf 918817895927611416) (lf 127555697999884) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 1053925882802274328) (lf 122059079008326) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 1008918473160097832) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943787) (lf 8855401031261475225664) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638256168252833928) (lf 125353386082344) (lf 130851950936086) (lf 7674638256168252833928)) (node (lf 62125695639569) (lf 8412670144302153367576) (lf 62125695639569) (lf 62125695639569)) (node (lf 101553901283135817486237712) (lf 8486367059599694495788) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798679) (lf 8486457149184428113996) (lf 7986798679) (lf 7986798679))) (node (node (lf 102815008792731) (lf 1008911878707740736) (lf 1044949473497317408) (lf 102815008792731)) (node (lf 1414164371814629402) (lf 7379535384781250838556) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107586587) (lf 8855301946572114755638) (lf 6107586587) (lf 6107586587)) (node (lf 3309861) (lf 9150611998930776129622) (lf 3309861) (lf 3309861))) (node (node (lf 123708011454617) (lf 1053959969609433174) (lf 111062083518506) (lf 123708011454617)) (node (lf 1613893) (lf 8634112140179386712092) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 8043699252721969889338) (lf 15504007363) (lf 15504007363)) (node (lf 3490145) (lf 6494019600652427411464) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 8191147077034557440008) (lf 286725)) (node (lf 8265006124671624773776) (lf 1008926172627337306) (lf 855785096081817648) (lf 8265006124671624773776)) (node (lf 55531042086981) (lf 819749693805658152) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 9150503897146556252218) (lf 1876069) (lf 1876069))) (node (node (lf 352267) (lf 981868290710913048) (lf 111060070252556) (lf 352267)) (node (lf 129205167038635) (lf 7379472332187444281368) (lf 15570911306) (lf 129205167038635)) (node (lf 1663051) (lf 1117004865827602472) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 9150566950839874437184) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1269907) (lf 128651921014824) (lf 7305631313796454940698) (lf 1269907)) (node (lf 106114751783085) (lf 9150548914451132366872) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178595529) (lf 7822320301741961707564) (lf 132505178595529) (lf 132505178595529)) (node (lf 25233924214) (lf 8265105227498765598796) (lf 25233924214) (lf 25233924214))) (node (node (lf 120409073868947) (lf 1053947874981527616) (lf 828753601907441700) (lf 120409073868947)) (node (lf 105015911211163) (lf 8412553052910864777244) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 8043681236124437119030) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424553) (lf 9150666042126304673878) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597575) (lf 3441009) (lf 1044949471886704648) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1117015862219309152) (lf 1044949474571059248) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 918834384642424872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 8486511182484352008250) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 819740903148535836) (lf 6125039690877872898070) (lf 7527046280383705464964)) (node (lf 1351106279510458380) (lf 8855256894083166552088) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 1117012562409111592) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 7896125307828606435400) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1286277) (lf 981879286095626284) (lf 7674638252865355120666) (lf 1286277)) (node (lf 1466515) (lf 9150620972045170425880) (lf 1466515) (lf 1466515)) (node (lf 8855446076609772716176) (lf 8855355984270085161004) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3195139) (lf 8486529206778466173004) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1008916277022687304) (lf 107763145932836) (lf 1302559)) (node (lf 12953575611) (lf 7822320292945868685340) (lf 12953575611) (lf 12953575611)) (node (lf 630813) (lf 8265096208204882935862) (lf 630813) (lf 630813)) (node (lf 3408183) (lf 8634103170363527299168) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 828747003226963980) (lf 11074084997)) (node (lf 30239724216359) (lf 1117024658043895920) (lf 13960151120) (lf 30239724216359)) (node (lf 127007486189767) (lf 1053944574500093992) (lf 127007486189767) (lf 127007486189767)) (node (lf 1044962122311188646) (lf 7896107289032050409536) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1433735) (lf 1008892087766876188) (lf 1044926383081701398) (lf 1433735)) (node (lf 3288719399) (lf 8043645190834743672856) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 7379517379178834346028) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 8265105225299742343240) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985504407) (lf 1008906381149601846) (lf 6125057710773940551712) (lf 100615985504407)) (node (lf 11437512784544503578646) (lf 1053928081825529884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8043744303020015894674) (lf 8855419034664868462636) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244301) (lf 8486484175180238897236) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 1026932874555457612) (lf 12349390886) (lf 14966579351)) (node (lf 1441187619047604256) (lf 8855355975473992138780) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245099679) (lf 9150566945342316298294) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227973) (lf 5903633718300100444168) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1630343) (lf 83565568262155) (lf 7453250294686092181516) (lf 1630343)) (node (lf 26940786663433) (lf 9150287705672744402968) (lf 1044949475913236548) (lf 26940786663433)) (node (lf 1477224663142137864) (lf 963880277192015912) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1117020816129425608) (lf 8265096213702441074752) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5436219409) (lf 109960491499560) (lf 107762206408726) (lf 5436219409)) (node (lf 12819226791) (lf 7822338305145354944536) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 8412553061706957799468) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 9150611991234194735176) (lf 974899) (lf 974899))) (node (node (lf 10268893321) (lf 1008908580441292858) (lf 7453367399271520305184) (lf 10268893321)) (node (lf 16711622839) (lf 7084369465202851627036) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 7822257256844736544822) (lf 118211661586583) (lf 118211661586583)) (node (lf 3424537) (lf 9150639019429028773972) (lf 3424537) (lf 3424537))) (node (node (lf 123705863954589) (lf 1035944469373550603) (lf 96768432144426) (lf 123705863954589)) (node (lf 5033746499) (lf 8855419025868775440412) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 8265006138411358617658) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 6272631650169745866760) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 909828288926007304) (lf 286739)) (node (lf 2617548835) (lf 1080983766396960858) (lf 12349472816) (lf 2617548835)) (node (lf 117111478853827) (lf 918828887084204072) (lf 117111478853827) (lf 117111478853827)) (node (lf 15638241507) (lf 8412670162993851039802) (lf 15638241507) (lf 15638241507))) (node (node (lf 1400971) (lf 1026904286984699928) (lf 1044949472155140108) (lf 1400971)) (node (lf 129205167022243) (lf 8264916047727113371672) (lf 130855843250256) (lf 129205167022243)) (node (lf 99740291179273090748661770) (lf 1026937269984591912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925349) (lf 8855446067257749012544) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 136348502523944) (lf 6272631660065350516762) (lf 12013723795)) (node (lf 132504104607889) (lf 8634058094784834912280) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912724066449) (lf 8412616112101741101100) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712007864) (lf 9150548943038434689100) (lf 16712007864) (lf 16712007864))) (node (node (lf 8043618171440365453450) (lf 1116998269764829248) (lf 1044926384021225508) (lf 8043618171440365453450)) (node (lf 104466155389082) (lf 7379562406379015110684) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060489179290) (lf 8633977046484216512566) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195179) (lf 8855446081551400173658) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3359091) (lf 1071984263790706696) (lf 1335443)) (node (lf 55528088969221) (lf 1080989263955099748) (lf 12752191550) (lf 55528088969221)) (node (lf 8412670172896167501956) (lf 1026920777309929512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777123) (lf 8486529196882861523002) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385055) (lf 900805692213133319) (lf 87970996813846) (lf 385055)) (node (lf 97318390292621) (lf 7527109335172172431384) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1080987063388209192) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 8486421118188385828936) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 1080958477897957420) (lf 127555698114586) (lf 1237015)) (node (lf 12550824099) (lf 774704900767809564) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 8412670155297269645356) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 8634112166567665778764) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 1053952273296474184) (lf 1044949473765752868) (lf 2080595991)) (node (lf 12953575583) (lf 8412616103305648078876) (lf 12953575583) (lf 12953575583)) (node (lf 12913153249393756454942) (lf 8855392018564662329398) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391803) (lf 9150621011627589025888) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 9060024331) (lf 7231844329804901122060) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 6715317487938654404632) (lf 1900728) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 918839882200645672) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835916005) (lf 8855337980866691924032) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695919) (lf 1053928084040663068) (lf 828759098526138390) (lf 1695919)) (node (lf 4228243499) (lf 8855301930079440338968) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 8264961094718503436332) (lf 5302214727) (lf 5302214727)) (node (lf 16175194345) (lf 8265123239698251857992) (lf 16175194345) (lf 16175194345))) (node (node (lf 6715326495144419672198) (lf 1053942377423388726) (lf 91270202834976) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 6862963500321660567580) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916741) (lf 8634085127377715462188) (lf 14295916741) (lf 14295916741)) (node (lf 3162383) (lf 8412724220483030745172) (lf 3162383) (lf 3162383))) (node (node (lf 35736342732825) (lf 1080976069815566412) (lf 107763280150566) (lf 35736342732825)) (node (lf 106115691389089) (lf 8412670146501176623132) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967038111) (lf 9150593966940080570422) (lf 14967038111) (lf 14967038111)) (node (lf 3260743) (lf 1044917586049024008) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79790579942186610048679940) (lf 819738698689216519) (lf 7010555458514021908492) (lf 79790579942186610048679940)) (node (lf 1333091880732491784) (lf 864774695634141208) (lf 7674755370644922777670) (lf 1333091880732491784)) (node (lf 114912455614601) (lf 1035937872303685672) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076604459) (lf 8855392024062220468288) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 116557561364520) (lf 7674755344256643710998) (lf 14026940557)) (node (lf 62125695688745) (lf 8412634115505134338072) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 7379562415175108132908) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8855491107652069310536) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 1080966174479351866) (lf 7674737335355692335136) (lf 12416458905)) (node (lf 16711688377) (lf 7896026204447548293148) (lf 16711688377) (lf 16711688377)) (node (lf 118211594469526) (lf 7527136373262611120182) (lf 118211594469526) (lf 118211594469526)) (node (lf 3178785) (lf 8634058128869695373398) (lf 3178785) (lf 3178785))) (node (node (lf 106113677893785) (lf 1117009264881107028) (lf 127555698245674) (lf 106113677893785)) (node (lf 15235326147) (lf 8634085118581622439964) (lf 15235326147) (lf 15235326147)) (node (lf 6778806307) (lf 7822320309438543102010) (lf 6778806307) (lf 6778806307)) (node (lf 3490133) (lf 90169080578056) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 104462731952136) (lf 1106053)) (node (lf 11476967587) (lf 1026943869403299936) (lf 107763951239216) (lf 11476967587)) (node (lf 117111747322053) (lf 1008900880973791272) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789605) (lf 9150539925943575281722) (lf 15369789605) (lf 15369789605))) (node (node (lf 80999653353768227677749252) (lf 1053925885017407512) (lf 6125012669280108625942) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 9150359763266782461976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416439491) (lf 1026938369496236072) (lf 120410416439491) (lf 120410416439491)) (node (lf 1974477) (lf 8855464081656258527296) (lf 1974477) (lf 1974477))) (node (node (lf 1253523) (lf 864785695515344940) (lf 6272640667264605274138) (lf 1253523)) (node (lf 8855301943827497320592) (lf 8634085116382599184408) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709085524113) (lf 9150485875051465343020) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040845503) (lf 8634058123372137234508) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214830107) (lf 954873081225707592) (lf 1044928583044513828) (lf 2214830107)) (node (lf 35738356244535) (lf 8043645193033766928412) (lf 35738356244535) (lf 35738356244535)) (node (lf 745557) (lf 8043699250522946633782) (lf 745557) (lf 745557)) (node (lf 3391789) (lf 9150612001129799385178) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3252619) (lf 7453160222693544607756) (lf 872488965)) (node (lf 11611185315) (lf 1053968765970890854) (lf 13154844740) (lf 11611185315)) (node (lf 56630687883331) (lf 1116992771199516712) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 8634112156672061128762) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187975) (lf 918820094950866972) (lf 6125057705276382412822) (lf 1187975)) (node (lf 11611234445) (lf 8412553050711841521688) (lf 11611234445) (lf 11611234445)) (node (lf 14027432139) (lf 1080989262411497512) (lf 14027432139) (lf 14027432139)) (node (lf 16175194287) (lf 7896161336625625464904) (lf 16175194287) (lf 16175194287))) (node (node (lf 47830836387863) (lf 900819990092513334) (lf 108861986488346) (lf 47830836387863)) (node (lf 1466533) (lf 900805692213231644) (lf 1466533) (lf 1466533)) (node (lf 14698586323) (lf 9150539918246993887276) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 9150666036628746534988) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 1117002668079775816) (lf 7453250308979743342630) (lf 10805829787)) (node (lf 12819292335) (lf 9150485866255372320796) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195679) (lf 8486466144289054965814) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 9150621013826612281444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 123154362793995) (lf 1044923083875680268) (lf 1105927)) (node (lf 127005875364007) (lf 7526974227183351070744) (lf 108864402407486) (lf 127005875364007)) (node (lf 8486466157489772093574) (lf 1008911876090232872) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835915977) (lf 8265060184905422045248) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731789) (lf 1116978478823964700) (lf 1044931880639922198) (lf 2214731789)) (node (lf 7449600047) (lf 7896107267041817853976) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 8855256905078282829868) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074417) (lf 8855419050058031251528) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7896026205551422750854) (lf 1080963975456096310) (lf 7305703374689027883040) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 7822194192156302082076) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 8855464070661142249516) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 9150593983432754987092) (lf 3293455) (lf 3293455))) (node (node (lf 35736342700049) (lf 963886877818667092) (lf 1044949473899970598) (lf 35736342700049)) (node (lf 106115624272048) (lf 9150539909450900865052) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510223393) (lf 9150611981338590085174) (lf 6510223393) (lf 6510223393)) (node (lf 3457353) (lf 6272586614173472079880) (lf 3457353) (lf 3457353)))) (node (node (node (lf 684626317392527492) (lf 837753102903230488) (lf 909828289194442764) (lf 684626317392527492)) (node (lf 58827831877675) (lf 981868287690604568) (lf 114362497499206) (lf 58827831877675)) (node (lf 128106595131529) (lf 954875276826345512) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630361895557480490) (lf 8412679173491640680512) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879587985) (lf 119856096297000) (lf 1044949472826228758) (lf 11879587985)) (node (lf 62126769446957) (lf 9150503878454858579992) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 8043645201829859950636) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 8043735291414593568844) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 954868683179196480) (lf 1044946174962384928) (lf 1269787)) (node (lf 1531963) (lf 8633895967397272535068) (lf 1531963) (lf 1531963)) (node (lf 6376087635) (lf 8265006136212335362102) (lf 6376087635) (lf 6376087635)) (node (lf 3178789) (lf 8634085150467459645526) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454621) (lf 1026938371845161046) (lf 1044942877098541098) (lf 123708011454621)) (node (lf 14161633475) (lf 8634103132980131954716) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 9150485882748046737466) (lf 15369789635) (lf 15369789635)) (node (lf 3178845) (lf 7305658325498614562824) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1044943974328483848) (lf 1597573)) (node (lf 12013854883) (lf 1053965467167572064) (lf 1044943977012838448) (lf 12013854883)) (node (lf 125908377247941) (lf 1080958476085461032) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474179749) (lf 8265123232001670463546) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 95118293082253) (lf 85770966990876) (lf 84672461881366) (lf 95118293082253)) (node (lf 26941055131661) (lf 8043600154838469885976) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456714) (lf 1008926169741606952) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1679533) (lf 8855491103254022799424) (lf 1679533) (lf 1679533))) (node (node (lf 1286297) (lf 900814492802809900) (lf 7010528444612839030810) (lf 1286297)) (node (lf 3959873587) (lf 8634103130781108699160) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 8265060173910305767468) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 15973728446) (lf 8486511192379956658252) (lf 15973728446) (lf 15973728446))) (node (node (lf 88521223397517) (lf 981894679258415176) (lf 1044931881579446308) (lf 88521223397517)) (node (lf 35738356211743) (lf 8633941003393546321948) (lf 35738356211743) (lf 35738356211743)) (node (lf 794701) (lf 8633995060882726027318) (lf 794701) (lf 794701)) (node (lf 3211569) (lf 8855491117547673960538) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 6051225687487578062860) (lf 4630618117)) (node (lf 15369281669) (lf 1117019160485757030) (lf 127556637884486) (lf 15369281669)) (node (lf 98531217821735768226848774) (lf 981886979388424232) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 9150639005135377612858) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 963856091224653852) (lf 90170020102166) (lf 1302667)) (node (lf 11611185293) (lf 9150422813661565763608) (lf 11611185293) (lf 11611185293)) (node (lf 114912724033677) (lf 1080992560946429992) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 8634031099575349706824) (lf 16040911055) (lf 16040911055))) (node (node (lf 84022336846697872777953286) (lf 954863185889493046) (lf 1044949473094664218) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 981870486713860124) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134467) (lf 9150548925446248644652) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 8855401042256591503444) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 981896878281670732) (lf 96768163708966) (lf 10671579287)) (node (lf 35738356162593) (lf 8265060165114212745244) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321423) (lf 8412697182392592056374) (lf 15101321423) (lf 15101321423)) (node (lf 3473729) (lf 9150639029324633423974) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 702645113813434392) (lf 1044925282898968588) (lf 581639)) (node (lf 1035927981531652230) (lf 8412417942723020161048) (lf 108864805060676) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 1080969471201902632) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 8855355995265201438784) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288473609) (lf 100064886702120) (lf 127555698081814) (lf 3288473609)) (node (lf 16040468655) (lf 8486403077401597247512) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 7527109346167288709164) (lf 14966989007) (lf 14966989007)) (node (lf 16174948529) (lf 8634085142770878251080) (lf 16174948529) (lf 16174948529))) (node (node (lf 153933775577110) (lf 954865384912748602) (lf 12349341728) (lf 153933775577110)) (node (lf 855785096552431766) (lf 8412490002516081475612) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12618104419007622332438) (lf 9150620983040286703660) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227927) (lf 8634112170965712289876) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919820304) (lf 1008922874092453972) (lf 828759099868315690) (lf 87046201075363972919820304)) (node (lf 1597507) (lf 9150548916650155622428) (lf 1597507) (lf 1597507)) (node (lf 15101313184) (lf 9150666024534118629430) (lf 15101313184) (lf 15101313184)) (node (lf 3342667) (lf 6125039683181291503624) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900803498022609030) (lf 918817896196046872) (lf 104463000387596) (lf 900803498022609030)) (node (lf 96218878664867) (lf 1080947480969150488) (lf 15570878534) (lf 96218878664867)) (node (lf 8560226109437932765320) (lf 1026932871938015272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772442795) (lf 9150548936441364922432) (lf 15772442795) (lf 15772442795))) (node (node (lf 1812127763) (lf 125353654517800) (lf 1071984264730230806) (lf 1812127763)) (node (lf 62126769446929) (lf 8634031073187070640152) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298454544) (lf 8633941012189639344172) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798647) (lf 8634031101774372962380) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194837147) (lf 1026926277217255488) (lf 122056528871456) (lf 120407194837147)) (node (lf 1414164371814563866) (lf 7527109337371195686940) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6107521051) (lf 9150449851752004452406) (lf 6107521051) (lf 6107521051)) (node (lf 3162407) (lf 8634112172065223917654) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454609) (lf 1080981567373705302) (lf 114360618450986) (lf 123708011454609)) (node (lf 55530236715075) (lf 9150620974244193681436) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007331) (lf 8265060181606887161914) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 828755799051681800) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 1044931879700398088) (lf 548869)) (node (lf 8265006124671624741008) (lf 1026940571136852058) (lf 891813893100847152) (lf 8265006124671624741008)) (node (lf 97926090784102505085681668) (lf 837764092583575592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542276) (lf 7896161328929044070458) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 614411) (lf 981868290979348504) (lf 8191264172823892541452) (lf 614411)) (node (lf 102816082649251) (lf 7527046284777389129752) (lf 130855440597066) (lf 102816082649251)) (node (lf 50033081294923) (lf 963886874261880872) (lf 50033081294923) (lf 50033081294923)) (node (lf 129207851638955) (lf 8412724209487914467392) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1466515) (lf 128652189450280) (lf 87971265249306) (lf 1466515)) (node (lf 132504104607919) (lf 8265123213309972791320) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353743) (lf 7896107278036934131756) (lf 132506252353743) (lf 132506252353743)) (node (lf 25233924214) (lf 8412679180088710447180) (lf 25233924214) (lf 25233924214))) (node (node (lf 6862900449933387776138) (lf 1053947875249963072) (lf 7010510435711887654948) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 8633913981795782049820) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 8265042165009354391606) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457321) (lf 8412724223781565628506) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3457393) (lf 122054918258696) (lf 1204363)) (node (lf 1351717) (lf 1035953267681312868) (lf 122057602613296) (lf 1351717)) (node (lf 8412634141899923931268) (lf 954863182198259752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219142) (lf 8634085135074296856634) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046286980976582794) (lf 819740903416971292) (lf 6493974572352735019030) (lf 7527046286980976582794)) (node (lf 1351104630041640972) (lf 9150404799263056248856) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436448843) (lf 1026943867054456872) (lf 5436448843) (lf 5436448843)) (node (lf 62129856929839) (lf 8043699260418551283784) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1745053) (lf 1008900883591462956) (lf 96767358402586) (lf 1745053)) (node (lf 12550856883) (lf 8855491081263790243864) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 7896161321232462676012) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 8634103159368411021388) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 1026930675263766600) (lf 1044942876695887908) (lf 2214846491)) (node (lf 106115691372703) (lf 7896107269240841109532) (lf 106115691372703) (lf 106115691372703)) (node (lf 12839366270349736509468) (lf 8412670160794827784246) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3424567) (lf 8855464099248444571744) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 7305604284502109274124) (lf 13221568645)) (node (lf 56628540153895) (lf 1117024658312331376) (lf 127557308973136) (lf 56628540153895)) (node (lf 127008023060679) (lf 1080966172666970152) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071984270166769830) (lf 8043681241621995257920) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1695879) (lf 1026906486276390940) (lf 7453250300183650320406) (lf 1695879)) (node (lf 4228259887) (lf 8265006119719660945432) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 7527091331768779194412) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713616) (lf 8412679177889687191624) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 118209782161559) (lf 1008906381418037302) (lf 6493992592248802672672) (lf 118209782161559)) (node (lf 11437512780695877238806) (lf 1080949679992406044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 9150566939844758159404) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 8634058127770183745620) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 1035940073541779532) (lf 127555698212902) (lf 14966841503)) (node (lf 1441187619047604256) (lf 9150503880653881835548) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070927) (lf 8412724203990356328502) (lf 14967070927) (lf 14967070927)) (node (lf 3162439) (lf 6124994647185017716744) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 83572212170776) (lf 93467883945996) (lf 1122313)) (node (lf 26940786647049) (lf 774702701744554008) (lf 122058944790596) (lf 26940786647049)) (node (lf 114912455614661) (lf 981894675969933352) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621465800) (lf 8412670166292385923136) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9731940489) (lf 112159246352424) (lf 1044942875756363798) (lf 9731940489)) (node (lf 16040452263) (lf 7896125281440327368728) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 8633913990591875072044) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 8634112164368642523208) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 1035930175722176523) (lf 7674728328156437577760) (lf 12416393367)) (node (lf 136902151184567) (lf 7379517370382741323804) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976533143) (lf 8264979114614571089974) (lf 122609976533143) (lf 122609976533143)) (node (lf 3490073) (lf 9150666041026793046100) (lf 3490073) (lf 3490073))) (node (node (lf 106113677910169) (lf 1053958870097805396) (lf 1044931881982099498) (lf 106113677910169)) (node (lf 13356277955) (lf 9150566931048665137180) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 8412580091001303466042) (lf 6913040483) (lf 6913040483)) (node (lf 3342675) (lf 828752500516749320) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 12349145096) (lf 548883)) (node (lf 2885984291) (lf 1080983766665396314) (lf 127555698294832) (lf 2885984291)) (node (lf 125907571876035) (lf 954857684640038952) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474425541) (lf 8486457139288823463994) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1663115) (lf 1026904287253135384) (lf 15570403340) (lf 1663115)) (node (lf 6862972516324592599178) (lf 8412490000317058220056) (lf 15571075166) (lf 6862972516324592599178)) (node (lf 120410416455883) (lf 1053958868151468072) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925325) (lf 9150593972437638709312) (lf 1925325) (lf 1925325))) (node (node (lf 14161207443) (lf 136348770959400) (lf 6493992588950267789338) (lf 14161207443)) (node (lf 864788446912544912) (lf 9150566928849641881624) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132506252353741) (lf 8486403088396713525292) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039992) (lf 8265123241897275113548) (lf 2039992) (lf 2039992))) (node (node (lf 8043618172539877081226) (lf 1116998270033264704) (lf 6494019616045590200356) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 7527136358968959959068) (lf 102816283967642) (lf 102816283967642)) (node (lf 120410617757850) (lf 8855337975369133785142) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260715) (lf 9150593986731289870426) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3391859) (lf 6493929530858903093260) (lf 1597587)) (node (lf 10773096719422698307588) (lf 1080989264223535204) (lf 127556101013566) (lf 10773096719422698307588)) (node (lf 1630279) (lf 1035927976698888232) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 8634103149472806371386) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647215) (lf 900805696441352220) (lf 8191075027137100775446) (lf 647215)) (node (lf 11879686315) (lf 7822257240352062128152) (lf 11879686315) (lf 11879686315)) (node (lf 5436448837) (lf 1117015860944044072) (lf 5436448837) (lf 5436448837)) (node (lf 16175194343) (lf 8633995070778330677320) (lf 16175194343) (lf 16175194343))) (node (node (lf 30238247673875) (lf 1116987274916986924) (lf 7305793443383040573466) (lf 30238247673875)) (node (lf 12550824083) (lf 819740897712603164) (lf 12550824083) (lf 12550824083)) (node (lf 5839151123) (lf 8486457131592242069548) (lf 5839151123) (lf 5839151123)) (node (lf 3482023) (lf 9150621000632472748108) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 1080973870792310856) (lf 15570599972) (lf 4228112411)) (node (lf 12819325111) (lf 8486403079600620503068) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195735) (lf 9150539923744552026166) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440955) (lf 8855491120846208843872) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 109960223064075) (lf 7453205258689818394636) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 6862891440528599253016) (lf 15973417070) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 954868679756480552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659657) (lf 7822338327135587500096) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7600842271574581133446) (lf 1080949681536499740) (lf 7231916392896497319958) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 9150449835259330035736) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 8412535047308448284716) (lf 6375989323) (lf 6375989323)) (node (lf 16175194321) (lf 8412697192288196706376) (lf 16175194321) (lf 16175194321))) (node (node (lf 7895918115861830975622) (lf 1053942375476805643) (lf 1044926383752790048) (lf 7895918115861830975622)) (node (lf 101717107859607) (lf 7084324429206577840156) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295908548) (lf 8855446056262632734764) (lf 14295908548) (lf 14295908548)) (node (lf 3211535) (lf 8486511196778003169364) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 1080976070084001868) (lf 108862791794726) (lf 53328528777241)) (node (lf 106115691323553) (lf 8486457122796149047324) (lf 106115691323553) (lf 106115691323553)) (node (lf 8265145767599913156766) (lf 8486529194683838267446) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293511) (lf 5903651732698609958920) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 819738704125280280) (lf 96766418878476) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 900803493189976088) (lf 111063962566726) (lf 1400875)) (node (lf 128106595147913) (lf 1053952271081603112) (lf 128106595147913) (lf 128106595147913)) (node (lf 1630363545429098570) (lf 9150539929242110165056) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805715081) (lf 117656804573224) (lf 111060741341206) (lf 10805715081)) (node (lf 35737416605737) (lf 8486421091800106762264) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434569) (lf 7527136367765052981292) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 9150639012831959007304) (lf 1859763) (lf 1859763))) (node (node (lf 12416393353) (lf 1116994971498381370) (lf 108862389141536) (lf 12416393353)) (node (lf 16711622809) (lf 8043600157037493141532) (lf 16711622809) (lf 16711622809)) (node (lf 122060220711062) (lf 7822284278442500816950) (lf 122060220711062) (lf 122060220711062)) (node (lf 3211553) (lf 8855419057754612645974) (lf 3211553) (lf 3211553))) (node (node (lf 123705863938201) (lf 1117009265149542484) (lf 7453340383171314171946) (lf 123705863938201)) (node (lf 13624729795) (lf 8855446047466539712540) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 8043681238323460374586) (lf 7181492323) (lf 7181492323)) (node (lf 3359063) (lf 1044925282630533128) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 107761266884616) (lf 1138821)) (node (lf 12013838499) (lf 1026943869671735392) (lf 1044942877501194288) (lf 12013838499)) (node (lf 125908377215173) (lf 1026915279751708712) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 8043744288718243676218) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 1080947482513244184) (lf 6272586621870053474326) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 7084369463003828371480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 1053959967663112232) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974445) (lf 9150611986836148224064) (lf 1974445) (lf 1974445))) (node (node (lf 1286291) (lf 864785695783780396) (lf 91269800181786) (lf 1286291)) (node (lf 1080969475564880016) (lf 8855446045267516456984) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132505178546321) (lf 7822338316140471222316) (lf 132505178546321) (lf 132505178546321)) (node (lf 1949918) (lf 8855419052257054507084) (lf 1949918) (lf 1949918))) (node (node (lf 1946378253) (lf 954873081494143048) (lf 828759099465662500) (lf 1946378253)) (node (lf 35738356244527) (lf 8265006121918684200988) (lf 35738356244527) (lf 35738356244527)) (node (lf 745549) (lf 8265060179407863906358) (lf 745549) (lf 745549)) (node (lf 3457325) (lf 8634112174264247173210) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 7674521151578461880332) (lf 2483101701)) (node (lf 15369281699) (lf 1080990363466727526) (lf 127556503666756) (lf 15369281699)) (node (lf 56630687948871) (lf 900822184887795752) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 8855473085556978401338) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302673) (lf 918820095219302428) (lf 6272631657866327261206) (lf 1302673)) (node (lf 97318390243469) (lf 8486340027006813945880) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 1117018059967332392) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943847) (lf 8043735289215570313288) (lf 16040943847) (lf 16040943847))) (node (node (lf 47832447000599) (lf 918834388602028086) (lf 8781541976481743814682) (lf 47832447000599)) (node (lf 1515685) (lf 918820090991149084) (lf 1515685) (lf 1515685)) (node (lf 14295916739) (lf 8043744281021662281772) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 8265105231896812109908) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 954875280248963148) (lf 1044928583178731558) (lf 10805829783)) (node (lf 12819292319) (lf 7822338307344378200092) (lf 12819292319) (lf 12819292319)) (node (lf 123710025162959) (lf 8634040096878999814198) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375425) (lf 8855491123045232099428) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 126452897726475) (lf 6493992581253686394892) (lf 73735)) (node (lf 819750800901554310) (lf 7822122132363240767512) (lf 114361960628286) (lf 819750800901554310)) (node (lf 8486466157489704943750) (lf 1026926274868150312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 8412634137495366893632) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288473613) (lf 94567060045864) (lf 8781442895090918227990) (lf 3288473613)) (node (lf 11879702699) (lf 8043681219631762702360) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 9150404810258172526636) (lf 7449862223) (lf 7449862223)) (node (lf 132507191877809) (lf 9150566955237920948296) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 1116992772206690358) (lf 96767761055776) (lf 1253401)) (node (lf 855785096552530086) (lf 7895981168451274506268) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 65426780905495) (lf 9150611975841031946284) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326223) (lf 8634103163766457532500) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293657) (lf 981901276059746388) (lf 122056931524646) (lf 53330676293657)) (node (lf 106115624272032) (lf 8043744272225569259548) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401457250336) (lf 8634112154473037873206) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195211) (lf 7010456377123196321800) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7379382255801213173892) (lf 864774700399067160) (lf 936849886958714892) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 1008889885857480728) (lf 8191291226307494019142) (lf 58827831861283)) (node (lf 128107132035209) (lf 963882476215304232) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943843) (lf 8486466149786613104704) (lf 16040943843) (lf 16040943843))) (node (node (lf 14027071633) (lf 123154362794024) (lf 122055857782806) (lf 14027071633)) (node (lf 35737416572945) (lf 8043735262827291246616) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192777) (lf 8265006130714777223212) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 8265096220299510841420) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 963875882433953856) (lf 114359947362336) (lf 50031738724379)) (node (lf 34638576050203) (lf 8855256896282189807644) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087627) (lf 8412580088802280210486) (lf 6376087627) (lf 6376087627)) (node (lf 3195173) (lf 9150593984532266614870) (lf 3195173) (lf 3195173))) (node (node (lf 106113677861009) (lf 1035945571099918422) (lf 7674737340853250474026) (lf 106113677861009)) (node (lf 15235375299) (lf 8855464061865049227292) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 7822338323837052616762) (lf 15369789603) (lf 15369789603)) (node (lf 3162463) (lf 91268592222216) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 111059801817096) (lf 1138823)) (node (lf 15235080355) (lf 1053965467436007520) (lf 111062486171696) (lf 15235080355)) (node (lf 117111747289221) (lf 1116987273641295912) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8412697184591615311930) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479126669) (lf 85771235426332) (lf 1044919786011836438) (lf 112710479126669)) (node (lf 24741897609229) (lf 8264961083723387158552) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058123378647646346) (lf 1026940568519524392) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080992568731861164) (lf 9150639008433912496192) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 14295474329) (lf 954857688062918700) (lf 7305676349792728727578) (lf 14295474329)) (node (lf 1499315) (lf 8855464059666025971736) (lf 1499315) (lf 1499315)) (node (lf 8855378520966094717072) (lf 8412634126500250615852) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 15973728446) (lf 8634085144969901506636) (lf 15973728446) (lf 15973728446))) (node (node (lf 10537361549) (lf 1008916274136809479) (lf 12349374500) (lf 10537361549)) (node (lf 34638576148527) (lf 8855301932278463594524) (lf 34638576148527) (lf 34638576148527)) (node (lf 794653) (lf 8855355989767643299894) (lf 794653) (lf 794653)) (node (lf 3244337) (lf 9150639022727563657306) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 6125012663782550487052) (lf 4630814725)) (node (lf 1026915284114751620) (lf 1080992562489983082) (lf 936859785516154954) (lf 1026915284114751620)) (node (lf 118210990497987) (lf 1008908577555300392) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143297191) (lf 9150666026733141884986) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 963856091493089308) (lf 6494001593950499291158) (lf 1433739)) (node (lf 792728653582860428) (lf 7379562404179991855128) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432077) (lf 1117021358502264872) (lf 14027432077) (lf 14027432077)) (node (lf 16040911023) (lf 8855392028460266979400) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517438318590189256710) (lf 963870384875814966) (lf 122056126218266) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 1008892084880736284) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 8265123224305089069100) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 9150548947436481200212) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 1008918475777507404) (lf 1044931881713664038) (lf 12819095707)) (node (lf 1441187619047604256) (lf 8412634117704157593628) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321375) (lf 8486484158687564480566) (lf 15101321375) (lf 15101321375)) (node (lf 3522881) (lf 5682227753418909384712) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 702645114081869848) (lf 91268860657676) (lf 1122439)) (node (lf 8486322024707295297670) (lf 8486204919017992585240) (lf 1044943978355015748) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 1116998268757737512) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052579048063176) (lf 9150503900445091135552) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5435957257) (lf 105562176487464) (lf 104463671476246) (lf 5435957257)) (node (lf 11745452199) (lf 8633977029991542095896) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 7822257251347178405932) (lf 16040730831) (lf 16040730831)) (node (lf 132506789224625) (lf 8855446071655795523656) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 153933305790472) (lf 963872583899070522) (lf 127555698163744) (lf 153933305790472)) (node (lf 855784546461073558) (lf 8633850931400998748188) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12618104422856248573974) (lf 8855491092258906521644) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3277079) (lf 8855473099850629562452) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919787536) (lf 1026937272333533268) (lf 7231916403891613597738) (lf 87046201075363972919787536)) (node (lf 4765294659) (lf 8265123215508996046876) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 7527136375461634375738) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178833) (lf 6493974564656153624584) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138699) (lf 954846692946640920) (lf 107761535320076) (lf 1138699)) (node (lf 102816082665643) (lf 1116976278524985368) (lf 130855172161606) (lf 102816082665643)) (node (lf 1044945627757707400) (lf 1035940071326973992) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15772246187) (lf 8265123235300205346880) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570224147) (lf 126452897726504) (lf 6125039693076896153626) (lf 5570224147)) (node (lf 91880723694654925561987088) (lf 8855392002071987912728) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858317001) (lf 8855301941074556616748) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986667575) (lf 8855392030659290234956) (lf 7986667575) (lf 7986667575))) (node (node (lf 102814874558611) (lf 1026926277485690944) (lf 15570567200) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 7822257242551085383708) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 7527172402059630149686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 8855473100950141190230) (lf 3211559) (lf 3211559))) (node (node (lf 7084274890716363292816) (lf 1080981567642140758) (lf 1044949474168406058) (lf 7084274890716363292816)) (node (lf 46734412161093) (lf 8855491083462813499420) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 8412634134196832010298) (lf 15772442819) (lf 15772442819)) (node (lf 3375461) (lf 93467615510536) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155659) (lf 3359079) (lf 8781442887394336833544) (lf 155659)) (node (lf 8265006124671490523280) (lf 1035947767908483083) (lf 909828291610361904) (lf 8265006124671490523280)) (node (lf 97926681079912863791333380) (lf 864785690750451752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542244) (lf 8043735281518988918842) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1155211) (lf 1008889888475185176) (lf 1044946173620207628) (lf 1155211)) (node (lf 129204361715875) (lf 7822194189957278826520) (lf 122059750096976) (lf 129204361715875)) (node (lf 58829979623499) (lf 981901273039798312) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 8486511185782886891584) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1728659) (lf 131950455947304) (lf 8781370839695903424538) (lf 1728659)) (node (lf 106114751766673) (lf 8412697165899917639704) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 8043681230626878980140) (lf 123709085556937) (lf 123709085556937)) (node (lf 3080313) (lf 8486466156383682871372) (lf 3080313) (lf 3080313))) (node (node (lf 8043492070650799079562) (lf 1080969472745799744) (lf 7305658340891777351716) (lf 8043492070650799079562)) (node (lf 104466155454634) (lf 8855274910680699322396) (lf 104466155454634) (lf 104466155454634)) (node (lf 122060489244874) (lf 8412616117599299239990) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522857) (lf 8486511200076538052698) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335435) (lf 3482023) (lf 15570370568) (lf 1335435)) (node (lf 55528088969251) (lf 1035953265466703883) (lf 15570698288) (lf 55528088969251)) (node (lf 8412670170696942895236) (lf 981884780365135912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012121219110) (lf 8855446063959214129210) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7527046286980775231620) (lf 837755301926486044) (lf 828750302432985110) (lf 7527046286980775231620)) (node (lf 1351106279510409228) (lf 7084387477402337886232) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921869) (lf 1035951066443415592) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 8265060189303468556360) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1745029) (lf 1008900883859898412) (lf 1044931880908357658) (lf 1745029)) (node (lf 12282388643) (lf 9150638986443679940632) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 8043735273822407524396) (lf 5839167571) (lf 5839167571)) (node (lf 3326211) (lf 8855464088253328293964) (lf 3326211) (lf 3326211))) (node (node (lf 2214846487) (lf 1035937874518523976) (lf 108862657576996) (lf 2214846487)) (node (lf 12953575607) (lf 8043681221830785957916) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 8486457137089800208438) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 9150612004428334268512) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155205) (lf 3416479) (lf 7453178237092054122508) (lf 1155205)) (node (lf 56628540137507) (lf 702645107438092312) (lf 1071971072872398928) (lf 56628540137507)) (node (lf 118211393151171) (lf 1116994970222805032) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071983720075411622) (lf 8265042170506912530496) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433759) (lf 1035913685262712860) (lf 93468555034646) (lf 1433759)) (node (lf 7449485359) (lf 8412580072309605793816) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 7822239236948668891180) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713584) (lf 8855401035659521736776) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 118209782145171) (lf 1026920779659116598) (lf 90170691190816) (lf 118209782145171)) (node (lf 11437512784544503480342) (lf 1116978477548240924) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5704933445) (lf 8412724198492798189612) (lf 5704933445) (lf 5704933445)) (node (lf 3293453) (lf 8855419056655101018196) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 1035940071326973963) (lf 1071957877524906022) (lf 1318945)) (node (lf 175926222913568) (lf 8043735265026314502172) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070879) (lf 8634085132875273601078) (lf 14967070879) (lf 14967070879)) (node (lf 3211591) (lf 6493929528659879837704) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666164741) (lf 774702707851493400) (lf 1044928581433901068) (lf 22541666164741)) (node (lf 1333091880732508196) (lf 819738698689347608) (lf 15570862148) (lf 1333091880732508196)) (node (lf 128106595147973) (lf 1008916274136809512) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621449416) (lf 8486457142587358347328) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10805715085) (lf 112159514787880) (lf 108861718052886) (lf 10805715085)) (node (lf 16040583343) (lf 8043699234030272217112) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 8855274919476792344620) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 8855473093253559795784) (lf 679987) (lf 679987))) (node (node (lf 101715631349911) (lf 1053944576715079738) (lf 107762877497376) (lf 101715631349911)) (node (lf 136901614297241) (lf 7527091322972686172188) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060220809414) (lf 8855274924974350483510) (lf 122060220809414) (lf 122060220809414)) (node (lf 3162395) (lf 8265123247394833252438) (lf 3162395) (lf 3162395))) (node (node (lf 123705863954585) (lf 1080980467862077524) (lf 909828291207708714) (lf 123705863954585)) (node (lf 13624713411) (lf 8412724189696705167388) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 9150449853951027707962) (lf 7181475939) (lf 7181475939)) (node (lf 3375445) (lf 7010501413119470108680) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3539303) (lf 127555697967112) (lf 548899)) (node (lf 2886000675) (lf 1117012563415990362) (lf 1071957878195994672) (lf 2886000675)) (node (lf 117111747289283) (lf 963864884028997672) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425509) (lf 8634031091878768312378) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155085) (lf 1035911486239457304) (lf 130851279847436) (lf 1155085)) (node (lf 8633859947400709554314) (lf 8633850929201975492632) (lf 130856782774366) (lf 8633859947400709554314)) (node (lf 120410282221763) (lf 1080980466318344232) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925293) (lf 8486529200181396406336) (lf 1925293) (lf 1925293))) (node (node (lf 12013756563) (lf 819749699241558060) (lf 7010501423015074758682) (lf 12013756563)) (node (lf 1080969475564880044) (lf 8412724187497681911832) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709085556881) (lf 8633977040986658373676) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712007864) (lf 8412697194487219961932) (lf 16712007864) (lf 16712007864))) (node (node (lf 1286173) (lf 918844284206678088) (lf 7010528450110397169700) (lf 1286173)) (node (lf 855786745484361882) (lf 7822284264148849655836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 9150485880549023481910) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 8634103167064992415834) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3424627) (lf 828744804203675660) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1117018061242564708) (lf 909834889216999492) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 1053942375476805672) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643239) (lf 8855464078357723643962) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81605370723245044590002182) (lf 900805692213133323) (lf 1044923084546768918) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 8043618169236979400728) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1035953265466703912) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058063) (lf 8855355999663247949896) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 47830433718291) (lf 864791193073483830) (lf 7674728324857902694426) (lf 47830433718291)) (node (lf 12416606373) (lf 837755296490520604) (lf 12416606373) (lf 12416606373)) (node (lf 102157552558725185994768402) (lf 8634031084182186917932) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3514795) (lf 8855491109851092566092) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 1080973871060746312) (lf 6494019617145101828134) (lf 6375596059)) (node (lf 12819325103) (lf 8633977032190565351452) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195727) (lf 8043744286519220420662) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473723) (lf 9150639026026098540640) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 116557292929035) (lf 7674566187574735667212) (lf 1613957)) (node (lf 127005338427555) (lf 7084252369413516525592) (lf 130857454469230) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 963875879145439272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 7896125303430559924288) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 1080949681804935196) (lf 7674638250666331865110) (lf 1187857)) (node (lf 4228243495) (lf 7527172385566955733016) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 8486322023603420708908) (lf 7449731147) (lf 7449731147)) (node (lf 16175194289) (lf 8486484168583169130568) (lf 16175194289) (lf 16175194289))) (node (node (lf 7896026202252887867526) (lf 1053942377691824182) (lf 93469226123296) (lf 7896026202252887867526)) (node (lf 105015642841255) (lf 7379472334386467536924) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 9150593961442522431532) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 8634085149367948017748) (lf 3244303) (lf 3244303))) (node (node (lf 35736342732817) (lf 1117004867103031372) (lf 111061815083046) (lf 35736342732817)) (node (lf 106115288670369) (lf 8634031075386093895708) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 8634103147273783115830) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 6051225685288554807304) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 819738698689216523) (lf 1044931879968833548) (lf 79791760605864921497911300)) (node (lf 32438747504683) (lf 918817891967893528) (lf 8191264204709729747014) (lf 32438747504683)) (node (lf 128107132035269) (lf 1080973869248479272) (lf 128107132035269) (lf 128107132035269)) (node (lf 1630363545429098538) (lf 8043744292016778559552) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456905) (lf 117657073008680) (lf 1044946174291296278) (lf 11879456905)) (node (lf 62125695672361) (lf 8633995044390051610648) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 7822284272944942678060) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 9150666034429723279432) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349897) (lf 900825487650652224) (lf 7674755349754201849888) (lf 101715631349897)) (node (lf 136902151184537) (lf 8264961085922410414108) (lf 136902151184537) (lf 136902151184537)) (node (lf 999917328870719638) (lf 7896071254737473241142) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244321) (lf 9150566962934502342742) (lf 3244321) (lf 3244321))) (node (node (lf 106113677893777) (lf 981902375839809622) (lf 104465013653546) (lf 106113677893777)) (node (lf 14161600707) (lf 9150593952646429409308) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 8265042167208377647162) (lf 15504023779) (lf 15504023779)) (node (lf 3424599) (lf 6272640657369000624136) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1044942874816839688) (lf 1204357)) (node (lf 15235063971) (lf 1035951068658057312) (lf 7674737344151785357360) (lf 15235063971)) (node (lf 117111478853765) (lf 1035922479140667432) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 8265105217603160948794) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 1116976279532273688) (lf 828747003898052630) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 7527091320773662916632) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 1080981565829988392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876173) (lf 8634112159970596012096) (lf 1876173) (lf 1876173))) (node (node (lf 14295474323) (lf 900814488306286599) (lf 6494019610548032061466) (lf 14295474323)) (node (lf 1080969475564863632) (lf 9150593950447406153752) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353681) (lf 7896125292435443646508) (lf 132506252353681) (lf 132506252353681)) (node (lf 1949886) (lf 9150566957436944203852) (lf 1949886) (lf 1949886))) (node (node (lf 2214830093) (lf 963880280480464968) (lf 7010555471708161441828) (lf 2214830093)) (node (lf 35738356244511) (lf 8412580074508629049372) (lf 35738356244511) (lf 35738356244511)) (node (lf 745501) (lf 8412634131997808754742) (lf 745501) (lf 745501)) (node (lf 3522861) (lf 8855473103149164445786) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 82472767504396) (lf 4630585349)) (node (lf 11611185285) (lf 1080990361923141643) (lf 936857586492899398) (lf 11611185285)) (node (lf 98530627489893313900199942) (lf 918836583665713192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 9150620990736868098106) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 954848891969896476) (lf 6493992586751244533782) (lf 1433745)) (node (lf 11879686309) (lf 8633913979596758794264) (lf 11879686309) (lf 11879686309)) (node (lf 13758980293) (lf 1053968763756265512) (lf 13758980293) (lf 13758980293)) (node (lf 16040943823) (lf 8265096218100487585864) (lf 16040943823) (lf 16040943823))) (node (node (lf 47832446984211) (lf 918834388870463542) (lf 7674755346455666966554) (lf 47832446984211)) (node (lf 12349489316) (lf 954848888546983964) (lf 12349489316) (lf 12349489316)) (node (lf 14295916691) (lf 8265105209906579554348) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 8412679184486756958292) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 954875280517398604) (lf 828759099599880230) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 7896125283639350624284) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321431) (lf 8855401025763917086774) (lf 15101321431) (lf 15101321431)) (node (lf 3408193) (lf 9150639028225121796196) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 128652189450247) (lf 7010501415318493364236) (lf 188423)) (node (lf 1035923583015338118) (lf 8043483061248158040088) (lf 15570812990) (lf 1035923583015338118)) (node (lf 1646665) (lf 1035933474257109032) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 8486421113790339317824) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957261) (lf 94567328481320) (lf 855785094336987158) (lf 5435957261)) (node (lf 11879702695) (lf 8265042148516679974936) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 7084387488397454164012) (lf 14027448523) (lf 14027448523)) (node (lf 16175145169) (lf 8412724213885960978504) (lf 16175145169) (lf 16175145169))) (node (node (lf 18143619768329) (lf 1116992772475125814) (lf 1044931881311010848) (lf 18143619768329)) (node (lf 855785096552530070) (lf 8043555121041219354652) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12618104422856248672326) (lf 8634112148975479734316) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162391) (lf 8855464092651374805076) (lf 3162391) (lf 3162391))) (node (node (lf 87045020344130017658339344) (lf 981901276328181844) (lf 15570616358) (lf 87045020344130017658339344)) (node (lf 106115624206496) (lf 8412679153700431380508) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025113761) (lf 8855491097756464660534) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244363) (lf 84671522357256) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900799099506311300) (lf 900803497418096664) (lf 12349177868) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 1026904284635398168) (lf 1044949476047454278) (lf 90067113590792198824411146)) (node (lf 1044949476249747652) (lf 981896874993221672) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 8634040102376557953088) (lf 16040943819) (lf 16040943819))) (node (node (lf 14027202705) (lf 123154631229480) (lf 15570485270) (lf 14027202705)) (node (lf 62126769446953) (lf 8265096191712208519192) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553310987325458780586000) (lf 8412580083304722071596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 8412670172889455689804) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 981890280943468608) (lf 8191291205416773091360) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 9150404801462079504412) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107586635) (lf 8633941017687197483062) (lf 6107586635) (lf 6107586635)) (node (lf 3227941) (lf 8855464093750886432854) (lf 3227941) (lf 3227941))) (node (node (lf 123705863905425) (lf 1035945568885194763) (lf 108863060230186) (lf 123705863905425)) (node (lf 8338874188302428700867) (lf 9150611967044938924060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 7896125300132025040954) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 1044926382142177288) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 114358336749576) (lf 1204359)) (node (lf 12013887651) (lf 1080987064931844192) (lf 1044946176036126768) (lf 12013887651)) (node (lf 125908377182341) (lf 864791188308672552) (lf 125908377182341) (lf 125908377182341)) (node (lf 1044961022799544484) (lf 9150566947541339553850) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 6346382602072256233604) (lf 774704906874748956) (lf 8781343815899115896854) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 8412535036313332006936) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478159274122) (lf 1053962166686400552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 9150666030031676768320) (lf 1957999) (lf 1957999))) (node (node (lf 1253509) (lf 954857688331354156) (lf 7453250302382673575962) (lf 1253509)) (node (lf 1532083) (lf 9150611964845915668504) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906966672) (lf 8486421102795223040044) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162371) (lf 8855446073854818779212) (lf 3162371) (lf 3162371))) (node (node (lf 10805813389) (lf 1008916276754251848) (lf 127555698196516) (lf 10805813389)) (node (lf 106115691405487) (lf 9150449837458353291292) (lf 106115691405487) (lf 106115691405487)) (node (lf 696397) (lf 9150503894947532996662) (lf 696397) (lf 696397)) (node (lf 3260721) (lf 9150666044325327929434) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 6272586616372495335436) (lf 9463472261)) (node (lf 1368103) (lf 1080992562758418538) (lf 13557497930) (lf 1368103)) (node (lf 127007083520195) (lf 1026922976333217832) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071984270166999238) (lf 7527172407557188288576) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1695883) (lf 981870489734168604) (lf 7453232285785140805654) (lf 1695883)) (node (lf 1433647) (lf 7527136356769936703512) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 1117024657037197352) (lf 13758931085) (lf 13758931085)) (node (lf 8855513644349823500462) (lf 9150539933640156676168) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517546408279848181766) (lf 981884783385329718) (lf 15570518042) (lf 84023517546408279848181766)) (node (lf 11437260579116744491030) (lf 1026906483658653724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698569923) (lf 8412697176895033917484) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 8265123246295321624660) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 1008918476045942860) (lf 8781442903887011250214) (lf 14966579355)) (node (lf 175926223028272) (lf 8486421093999130017820) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245099727) (lf 8634058111277509328950) (lf 122610245099727) (lf 122610245099727)) (node (lf 3547567) (lf 76974940848136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 83565568262151) (lf 1044926382410612748) (lf 1237127)) (node (lf 26940786663461) (lf 8633778871607937433624) (lf 111063828348996) (lf 26940786663461)) (node (lf 44535120437257) (lf 918844280247222312) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664621465828) (lf 7896161332227578953792) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3288604689) (lf 105562444922920) (lf 7453367393773962166294) (lf 3288604689)) (node (lf 12819226795) (lf 8855337958876459368472) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 8043618180232095678508) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367650955440) (lf 9150593976835685220424) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1261025489527685128) (lf 981886982677020730) (lf 104464342564896) (lf 1261025489527685128)) (node (lf 12953526455) (lf 8855211860285916020764) (lf 12953526455) (lf 12953526455)) (node (lf 122609976631495) (lf 9150666019036560490540) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 9150621005030519259220) (lf 3293463) (lf 3293463))) (node (node (lf 87046201075363972785569808) (lf 1026937272601968724) (lf 7453277332776530870314) (lf 87046201075363972785569808)) (node (lf 5033730115) (lf 8412697168098940895260) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 7822284280641524072506) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211601) (lf 7674566185375712411656) (lf 3211601) (lf 3211601)))) (node (node (node (lf 106507) (lf 954846693215076376) (lf 7674737324360576057356) (lf 106507)) (node (lf 102815948431523) (lf 6715389545532692463640) (lf 114362765934666) (lf 102815948431523)) (node (lf 1044949476249747592) (lf 1053954470104891432) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407411962059) (lf 8412697187890150195264) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5570256915) (lf 126450682626059) (lf 6493974574551758274586) (lf 5570256915)) (node (lf 91882494582086001678942224) (lf 9150539907251877609496) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085573325) (lf 9150449846254446313516) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 9150539935839179931724) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 1035933476472012864) (lf 130852622024736) (lf 120407060603027)) (node (lf 105015911276715) (lf 8043618171436002656284) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287405265141786) (lf 7822320307239519846454) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227943) (lf 8855491115348650704982) (lf 3227943) (lf 3227943))) (node (node (lf 8264866511433774596240) (lf 1117010364392734806) (lf 15570649130) (lf 8264866511433774596240)) (node (lf 55530505183301) (lf 9150638988642703196188) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 8633995063081749282874) (lf 15772442787) (lf 15772442787)) (node (lf 3391845) (lf 828759097586614280) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p39508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c953429381160a4a955c08b2555113e031844e8297017c0a5415180be05420a9c05f02a501d602e807480f7017403d40a1810e028204fc087013d029604380a4829f017c0a7414d80be053203bc05d00ed4a76044929c830f02240c34185811206120c5c08903151146031845088a7018c229444d80c611329c0c16527014b361f692cca57b03c495e425d80c209729d9c2e726d14ec602f81b502ce052a0ebc1d700d54d060da805f02c24d029d7c5fd00611e564138794a75b1a5c11e53ab81ce021c050869b013d4dd616280df07760bf222ac06308a91da69ba8768a75303d428e47db8f661f6a970c04325c101ce02080728ecf210c3b353a780fe035414f803901254e960168428a74702240df9398a743084411e539f888a15aa954c08b25514e7602e804300ed4e6e2728646a73303dc9cbc4db01994e562a98f008e4b1c9404b407382c601ca9c9c6c309f14e463e287348e430154042872127091d3641487bf0f7a0f1a057c0af0faa1d329c7c7c70fab21143ea538d81160b54066449b811a126a9aac0af26aa04f224fc08d093d4e2e03082d70199002e19e800aa71302e418a5385898601541f19384a70f01549c2c45d08711f763ee84f88eab1d5405744fb8ba213ea3a5c74b015d4cde99b824a8f331e64180482d908e20b437453838dba0c529afc05504c200d403547818e721e723afc15701b2098c161800a8eaf0d841ab400b80aa1d7c3fb87810492002c00187568ebf015439e875f26bd4d1600880af268a1c8a3c7c7f70f1d1f0e41987c2a70304049b347cf8f661f3a9bfc6d306291c9639280aea6fb1d3405752b5815e4ad427b44fb815e13ec95ad2b50e954dee9b883c683af4cf40eb535184224d4213bc37504ed4cb6030932ca6f3020c13b537785da0f1a3d5c8470f554dd640d878c8e8f1e3c3fb87468093021c07482b500914dce0fc85e0a6e320e43dc536f85ae09523c2c8270f094d661b48aa08fd702d406093588e5f1cbc3f5532d85ae4cb23dac2f7077d1ea63d488490f6920e641d88388ea71d4c05747e9908e1fa2399c3bf0e661ea29b6c1f307ad4dae1ec933181ce4cc29b4c4dd01994d9e02f81c10696052a3c4c8430f111dfe419877ea67b1dbc39cc8330e714b6642487a88f9b010496c4741908a1d023c5c6e9267a1ff2024c049013d1dee422878a8e5307cc1ec47258e96210c39f42ff81aa0a7c17f47218f9e02bc3948754800b1dec3c087210e4a1cd43e680048e9f1d3c0574005800a01ba9b2c0af08721d3c3e4c8330f914d8e07d8750a6c332ec1398c44a6bf01ac000813aa57b010c95e535d81260bf49adc741108a1e6a9acc04100e54d5e9aa80ae8ea31d44057475b90661d6a9aac75b10661d3a3a8c7510eba04ea002c00508714cc6043819f26614d4e02b803501b2055c999c06b015e4ccc39a535185c601841a48254a69f206c3b4534d86920cda99fd33f0ef54d2e0d5813aa693210c3bd534780ba01ca3e2c8430f894d16422874c8ed71dac0ec4189811206229a1c0b506194d06080814a8eaf04ec0358757267f210c39a533d909220aa99ac08b26694cee0c888a0a597023496553398e4a1e02409c84710254cde3c080af0e4a1d4a99ac2df05210636044810903194cce421874aa663011c04f532f80c20b8c996c21104a901e602e8078904b0184171821104ad1cb6396882488e30114238532b81120632994c6ad0e2d1e9e209854c8e631cc43d353278436087437853258ca61c22397c72f107d1ed63da83c0a64705141ac53218de61c02983d3070f511cae41c872b0f720efa98fc6f90862155a98ec3630e194c6e1b2870ca6334b4401847338e661ed298bc3c106864c563da87a190921e82989c44907ed4c4609a8342905f20bc374530f8b764bf2986c13502b54c2e07a83d88ecb1cbc3b2530980d23f22983c84910694c163278708a607196c38447ed90921fb2980c38907160cac14752ffa5f61bc297ec30b060a033297dc02b005a180297cc09d03e2068297bc22105c20a3a97ac1ef013a0682979c6fd25e304d42ac52ef85be0a32976c2fb03a60f1a38fc2dd051d148e20280110f82210c38f45198a3202e429152eb802e00b421152e9a0fa0a7c9094215842a084c1c652e787120e34972c08b04260b7c14752e387460e22970c05d01de01ca958c3ed25614b7e04684df07da127a3ccc77b10861e6296ec0b9019207fa96dc56b25854b6602e80ed02d201d23aec81b0eb94b5e31686f0a5ab0c7c19b52d3817e031401852d1842a4b3e10b86f0a59b018c26f844ca597138424f52c98d261a6c6a952c7820e150a962c6eb0ad14b0e0dc85cc82df03b402e816f00e51fd642187f4a583058495fc1010251081e05980c10405080610380b504014af602e847500ed4aee2eb92b989b6148295bc0f3079e0c5295ac8430fb94ace089823300614ac604684df092d119626c806308ca0f94227447180ba03c42388076a55f14ec29e86ef066e4ab611d823500614aae33c92a985c20a42953c21905191c0e3818607254b20dc3ffc8470ffd4a8e37781bb037a0d5a950c6bb0c7d4a7e280851301991c1637a8704a53b04440c3529b8dd6190c31f82e504a94a6637b87048a6f14d429b8030a52f0bcc364529586360e4c1bb425d84320b7412e529385e60a82230c43108c1) (q (ReplayFast.packedGroup 6 0x22c2db87150bb24ecca39947580c615b2a39c1b7040a51a42db856d068f139c38a433f867e1b8c1a35471836e0edc41980b7040951be335848aa8db4d3c3a28094a8d70b641db546981160b7c066546785c60952a32c10f0702170499554638b6e15a2a30c7230e6d4d5602b9354a8bf0144018545d841a0a749bc545b8bf21bc2a2cc0cb0172095c00c8076a8af06ec0848152a8ab1394229544389be510a9abc1a726ae04faa29c1bd07060b7c1db545185ae0c4218bc2b901d2028a187c317016e0c3aa27c3d927961782a26c5e50c0d512e29c8588a893040c0c254478a661e9aa22c5330a99510e1f6844e88571efc40a44218842006c215543f81d6028aa1bc36d0e1950961b4870c946f06049c34a318a221782513c1f307a928662488586940f06042c449658bea00c2494c8370e0123fe1fc86048fe317d42f980308f2b14cc2c342a592ca28dc15287f1100e23fc5189431144e1a643ca892891ff259451b87950d1e24a23cac2a50fe21e5403f808305460bbc47f4965854a25943f849f7938e1772464c6b30d6203344e385170bb91ec635980cc854b1ec415288c890ab1bd4380857fa6e20f02152c7b1054a28642bf87150d621acc42a807d138e1b342ee49c783e2078c06648c991921a4c2d189c693c7071c2ee4965900e50923d8c2a5143215fc3d88965140e1a344e3859f13c614cca1f858693030bcc15149658b2a1a344e3457f810202142d385b10b6e281c4fb852b0afd1ec65188965138e28c451b82a51432021404187190e2a0e4434f82e70ce21afc40c84dd0f7a1ec42ee9437038e26041e182f30d3624a2a1dc2e70d7d25961528a190102020c2ca859f0b46281c4f188c90b6214cc2c3858903022594a1d837b28830e4438c543b854a28643d78807286250ec513543f8cee1c52a1ec4dd0bb150ee2ec85db0a9a135c07a841b082a1472a1cc4b30bb150de040808307220dec1d18964a86b0c7c1c3543384260a3aa18c0850106508a152c08500fe020c2cd89c70d361a3434b89291462289c2f3867310321e5c152822911fd50be380942d90722052a15c7ad285320e4380542789b6145c0665425810a020c3488689144e28c4a11c5e70ce5508627186bea83f0214267874aa83b021c07380cca8374bd406680870341506602580a0a82f1d043e3539188724e440375397837203d49cb541581aa12ac01d8724a82700dc22d8439272201b2a08d21922c7116c909504da09a12bc8b1540f85b20f249c1540d807e0282a05c2db0daa137435f5409811216ec2d880cd003e061aa03c5bf280b14e42c35403837604240c254018b064a729ffc1bb02ca052a9fec5390b5a161a9fdc103036606640c253f981ae00ec2578096908706140c481110b0d1dee3a0877b10854fde18880cb0a394ebe19883eaa50317fc9d7526fa4de131c268926aa4df4a04262926e8c6f18dc37853f58daa0c529f9c5b70bb10fc61f883ef0de14fc61f58422a7df136422753ed8d621c529f5c06301994fa618e8336a70703dc9c153e789ca11529f2c467089d4f8e02f81c101994f862eb8204a7bf16dc38c53dd8386052a9edd315077d4f6635b8714a7af03bc9db53d589924df29dbc041276d4f4e16d86d306214f4607986db0a394f3e0e283b6a79b0e8406653cb85b207149cc53c98252041419b53c78a621e9a9e2c10102a54ece0e0805f27654f0e1f58426a78300cc0c881d6a77f136422648278dae209a9dec4d90a35209e0738826a77700bc21253b9a5a208f23b5c74b0ed51f763a587dc8dd31ec437453b782da4d1a9d5c3e508a94e1e18f838ca6bb010c9a35353876e0b9c38a533787ba10e2959c4d908a921260e088478202052a422c4e70199210e049800304f120ee1f2842687d70fac1f486f090670edc17388318b6e1c520b4c0ed02d201049a3482f8586097c40dc0d500720a7c40d482b81ea146a413c4bd0a392076023819f2755206e03f935c8e4b01fc392481780b24cda390c4cb0e41001602d80049023069c9a9480d823e4aca13bc08304ed1d7e0d3875e901713149c3406f80aa01ba035c05500d501b602a806c84930164124409780fe025a13cc08304f105de04081768873016c21c409380fe024a245c085091510de02d84368877016c21d424d80b20932125c059049504f602b813c827f015c09f413b80ae04ea244c0850911025603f8094813301fc04c407380be01ca400c83b105d1fee41d880a8fdf20ec3f747a590761e923c1c83b0f051d8e41d87628f7f20ec4004793908e1e4a3bbc8330eed1d2e421874a8f7b1efc3de47b18f7e1ec23cbc7bf0f2d1e1e3df87868ff31fec3fc4807904e205a401c82710191f4e41387d28fef209c401472790921c9a3f9c84910211ece42488068a5f1ecc29747e38f661f8a3f2c7f710391de63fb87788ee3206c3b84723908a1c8a3bac8450ee91ba641886e88e4f20ac37445a58fe61692297c7e50a5d004639380108e471c8c00841d781b201540eb534b81f6015c9a553b581ca00fc9a3536f80c24dba97bc08b25ed1c7e045871ea5df022c97752c98d2e4b2295dc0f52575125e0468496814f021c05340a3810e028a12ac06104a912660468498893b023424e425980c2096212bc06104ad096e030825a852b022c14a428d81160a32147c08b051d0a460458290a54f) (ReplayFast.packedGroup 6 0x7e444291291fa2528c1c88a2d13de426441a8704945b14c4a314a1d86ea02f405883d90bc21b6c18849d39fa223041ba8a2d011a022c044868d119609cc88c857b23cd27360fc83d8917323dc43f837512c622e42d089db0b2e28144eb48c38a0e178245cc8c31172164c50288c093931a7c38d4963824a23cc4ed8963143a1a342cf910092c7022c13991e890ff167443f8fd1024a1644460487f92c6023404489c9023616642c8887f13ae4a64a50858b0b1a20d44e985a70a4a1fb497949c98b3222e24b1c8a5024a166449d49278bca1892486c5f70d6a1a1a47dc69f118b0e4438b437586d624341ba88c511ef23dc45085a1123e3f442cb892291ef23cc09289270b32247a462c8c51f9e22942d0859712763f444a048c591ee23ec17486991f9e1a6c34788c521fa3f444a2c5a30b2e26ea462c6f7118a22d446587010bce20dc41e87ff0e5a181425686c891f71a541e7808701121a6c0d089cd0b46233a47bc08701160cd415e437586ea1f963f288f312c604942cc895a91e7021c04489448fcb229c3f2859d12c51f964538597140a257a354c4cf0d521f943a94375a94623dc14b8015004e23ec1e783cb02de0dd447982731f7a27247ea48f3817a009c12a808b01124254889911722363f4c19e8a2e86eb00540b783cb079e23dc05e802704aa022c1ba83351fce23cc7fc8fef04ca46ba479c89d02ea23cc7e885a111d53fe6130825f1ff13f9e05e802704aa022c8c0918d216a3f8c517c26311b50dd61e583cf052e021c00a802704e60dd47f38a2f139308f434589c911953f9e14e829920d5272600a8027047a4eb434585a313913ef60438089053a0a648204a2fa0ae0a6c8cb4a2d8b2a22d2514c2292961282634988b491f7528c1b5890d11ee23ea502c08d011216c42c548fba1fa3f4405893b7004e0cd405e8255010e022447d88a511b625040ba8a05126e02447de903a940b236c05e802704aa0a5c05886970d1a1a4c4a48311141123ee87e8fd101624edc19a8fe711f628145148689145a22d447389bb02ea08a47ea4a2d810e16544608a0d11e60244177822920a928a6046808b0112282444e88f311ce24140ba8a2e940b0a5c05880bd07920c444efc6cf0e2d23ee14b833501624edc87e8fd11fce02f4046808b11f60f2418886910d12270c50290c5145123ee7f3808701120f5c1c889df0d161a244e188c511f62814516809102ea0bbc82049df810e02248848273119624144e489df01223f547ded03d04c23ef2884c31b0dee50ac1bb4fe7852e02f405886970d1a1a4c1888fe7141223142cb8a049fcf22742cb88f29413022c1148fd513be09cc8c68fe304c646024efca09119523de043808911ee25160f981a091ef02c400a8369268e02f40138255017e02ec00e808922124404a0d8335079e0f2c092869713be16644a288f71fce28524efc0bd004e0954475893b13be3f9e1148fe6a213167c2cd812513b544064df8599024a26da7f3c08b1faa42d41ba91851fce098c8cb50b5a31e42d419e91809fa302340448fd0a1ff0e449ef509986361e8496c837902ea27bc4f6c6fd262124364b694a3121a4264469817514220234044858d0a6616844f650fd804a00541b48128a18b09cc24391ed218a0cf48d95099810e02240d081f314460494849c59913d942462f38273090e19ca7eac0870116022481d910b053644327e8c5330b193f3e19a80870116022415e83cf034128be1398487223d243619a8fd51fa202f4013825506d224340588087002a022c0448899268e28bc81d910f2122442c7e7829b07920f2c0ab90fe945f022c0448229145e1a2c52082731fa609848894fd59fa2255c05e80b1002a022c0138089066a09544869093045228bc1b4868b268e290484c827322253f464ab831b125a3f541b48fd0a127442419e90909fa324b44ab80bd0162021c00a808b004e022444c8335057a0f3c9a38255121a426487e8fd102ae424a84cc33d1f8209848484fd58162021c00a808b01120de43d687bf06d222647ea82bd0d321a3c1128a2f296229027eac3c9079e42649a3910102ae3f52a5cc03300d552de31586f0900f09cc1be866f0f5f201c3d754b584525132a59d4770e0128260ba8a08a963179c30354af877e1ee441c8706a95b1eac3d154ab8dee0d0c38094a78e622102a51c0bb004a054ca5094a7029605949a094a92946165c2c888c2a947528c46054a98b6e176aa50c08d01125282894c08b011244a48f483752455529e01280bb0236052aa52c0bd01620c42a51c087011244a483b819122b5528629c85c10b1d527e16e821904ad5276079821105ae08f43488310a9370b5ca495499991631cc1ff8c60843f087c11086f0a92f1bc4110838ca92b020c1608752a927084412b549181ee147a9f2c3e527c9523e130820b045952360db80cca91703cc0dc80cca91348cc22f9242a90f139c2295485805a516c29b8128a6bb03b49ae54838bce1c0aa40c60928ff4a94380547d887a00c2a3ac05f28e951ee29c8a06a8f351a4066808907192706a3c898f08022702a3cc40307fa26929d9d3b306e151de36394718e5a20f29d9d471063e4eca9f5c5e50bda373a9d9d3b328e206dc10281fd0e1a0e34044817d27624faaa39c6870d1a125a9f5c3af0b6e1c542ec856d09ba4faa9d9c1b7040a))) (q (ReplayFast.packedGroup 6 0x4c5c1b284f512a2091451a518787ba504a7f9c06300c201747f9918704ca46e2886d3052606443298bc64b0cb24432988ca3505ee25fa09bc70d06da04da959c25f04c24002814c06300ba40a431190188273018c02f90f124e60cf431192550e264a2a09bc84b026e1c34959806106c64c4409c91d123ae018443080c3270646ec1329315866a462209cc861018602cc8948263260a0c54913813924414c46436806300c2017c02e8fc9203e3fd419e9129202604e43898644a567030442580b3040a1c3402f805d06c6471c9598fc9203e3f848ca918d067a0cd480991e704be4004a079026a56703040598205238e4acc8ca8261066a479a959d1c700be42ac19a91e704c223d4889843323db166447451e780be01748e9d0bb1fd6055c8a351c780c2017c02e8ff5223f43040ab914a90970dac386443380c6017c298856a86cb250c1228a168273031405993050ca6148209bc70d06d6017c87a9287204203040598137040a45ec0ab806123aa030c8e38860826f018c93c806123aa017c87a928706ca408438680c300a60d9c8e3884b11b204e409b91d30e2a1c2488f865308de489447e92650586036c1238435086600dc9a251d380c649e41b291b3260a238421888fca38f098c9469383244947064a18a17048a23d2894c861225221b2810c05d20490d9603091d500be018c2b688ed0e1a1c641b290210e121c5406180b304c64dfc912502180be018c2b683c911da400e131922486cb1c2438c871500be018c2b6870d00ba408449b86d1281e194c4fd900311da27d417b824512ea0d9449e51b3818a02cc2909286a363031405985210d26146a8d7c0b3018a1b5c29051aba31a09148cac8f503aa23728c7c25f200946364a181d5125d46164cf887703aa25ba8b0c33d22c1460603180610d5a1912894c245111d447e06180b327e9446e1d183d6a233018402e902323a609848d5511390c223b409a88d8a21f098c1309194a21b24cc12289a6a217018402f831d06b144260318061220317bc3214937818a02cc49b50fd80c2017c1d3835aa1c30b0c40b4005800a092a862c1ab035a4c5a85ad3150781426637586ef0445425614a9093864a0e223e1c20b05a2092a3a4c0d1099a15f41ef84ab09121f5c3ed87390f861d2403784070452025a202c4c30946122420287c30fad41ae969844e9eff139c2274f7d8bee1a1a7b6c583265538d699382548ea7015c0d887529c330f2c1c34db787ea1bc20b0c1610299359e027847f084927a6246940692d7039403b496983aa11962bf8706822f1bcc37b811727be20c42db82e708ca0d444f48e3512d625a46b38e110d760ed4066859f1c02143c2ee89c70b422e1a4f4c11727be20c437b83ad0de616dc1a88db716ea51ec4f44db7822e1bdc9ef8351075a16846d54bd98bb251d494f4a2d83f6143c2ee4a0d81ea176a4fec1a102064caa232c373022e20c49ef85b70de61bdc1a889e9022e281429c85b7289620c49fe84e308c919fe271867f07ea1262232d3df10620b9c2db94a90ad251d44e3940286a316dc41893df295228b42ec934106a214c42b3854d0c6e11924f4c2e713fa16542c985971dfa36ac4f489e71eba2f441da86bb138e177428780cc93fb0b9c6e08f9714163d1c50683b50d7616842cf80cd17c641ac78a41178de61bd437b8db713f627f47be81171eda16c438c871507220ecc1da83ad0d3e1aec35a8e19019a3dfc40385331e7616842cf9092900f1b8c37085890b0e05cc24183790f5e19b208bc6f30dea3df437b8db7100e0ecc1da83ad212a16ec4fe89fb019a15c42ca8f090b26165c79d8bd925f2045c995509593fa27ec38a86bb019a16542cb90939e122f64835c50f13ed201e37a86e10dc61bdc3798f7d13fa27ec6db87190e2e16f42dd869f0d7a1ad406688071c320c941c3906b0b2a3c22835d06b0d360a3a835c02b04a20d741aa81650299201e7bf85951e121a6c69c880702e605d497c8bd8a0af018412b80270199415641b87ff0c09410e38b86cb0e1141063568714a07b14c4378503b88fa4acc2405035808201e2818c4011fcf179c3024fd5874e1c627e9c3ff0c093f3e0d0804701453ef635085ed0cd910362068419006128e600b93a4946708a417682a68097012c0534a238d321f92480c3750e1a2402133c8050f0e099a480c7e50d2a240434c865e92a746c48e0866b238d240605e802704aa1f9434a83751202254c484887f147124063f2869506ea288c3478900920b28bc3034901920202fc05e89050d7e1a849274a238fca1a541ba80bf017a02340458a2323d6490434786bf146619ac9274a23817a1f9434a8375017e288c34786be944702f4013825510fe288c9274a2f8f7e208a511c6a10d1e253a43fc24523891f9643f87e4943b432c8db833d24051f9e3f387ed0ab122e60fc83d490ff0dd438688b910fe28745028a10943b23cc2cb88d2917321fc45c8a1d14463f442c88a10943b21fc45c9093144527be114860893a71afc38a496392c640d4251903092c7129c25590e0928306949e049378da2148247bc31107b122e61ba870c90ff0dd447b887f12c622e445289370b4224ea49bcfd1128205d4043808b0112446482182730122253c3468936917323dc43f837512c622e44e9859706ea23dc43f88b912c6274c7e88a03143a) (q (ReplayFast.packedGroup 6 0x4a248e89261248643c491085e1066a036c131816b0c2e15548d48425086600d4250869b097e422414f9021236504e62a8842f0272504c031927b08ae030c02f80530046004c91c90e724e6117c06e925b066a17848d3816b006a15542448617256e10942199219094212dc34d84bf058649b484084c3262104e6031927b085e017c03190e70aa24e442eb916d02ae036403091cd247204e425a935f1fdd12d602f806321ce175c8b681a702ae036403091cd018a030c06080b300a6008c39a873b0ee207640ee818f07724e0c90c82c30776494c38985b1281249f4899941f032249b484084b5092d52fe06280b30972122428e54bd8d360c42500c033140152ee1798866a7eb241c17988dca723018c93c4fef866a469a217c55100c601747f7842f20314c4614f90210e4910be7fb805d08ae030c030805f00a6008c0098fc91fea407c8138459202a0cd47f5820b0bc205ac2aa84890c2e4adc21284332002128425f869b01c60b0c12f8fbf00720a7c217902190ce04cc4904fef80ba40347f790208f371dd43cd50218166115c062851d00ba1b5c8134fef8aa2408425c8feea3670b0c105829f085f1c9404b842f0e861dfc1254fef866a143425085d708ae030c059806300be0174029802120323f247f08feb202a069c01e90270c1a1a6c34684bd203a0c441478fbf099640047f780d31fc61c92870c25f21c13fbe030805d05860b047f74fe385360a7c7f1509393f625d41798920a0531ad438b4a0185361c924eec0c301660c524dec181212524de4e089b507fe2772306c0c501661b5c259851c8aab008c00994ba8aa34c4409c81371442018c03089370aa211749c88a01142e4fd421989f10dea1c0441b883d0ffe1cb430686470d3e1ab43628a1e8aa301748138937262204e409b8a2100be01747e491b30a96280450b843313e215442aa870107f2018c0308837107a1ffc3e9860d08c6191c37886ad0d6a0c6450f8a1b105a13c42f389bd0836284a500c431086627c249bd3110272115c06280b300c201744ec94bd1fea280480a84590802407c8138a13126e1482500c139026e28844ec805d297a017c7e4902526220fe438388370fd215242c98551140217044f84937926e19248148a16a97b04e498884570046004c9c894bb884e1a5c211539188b6117422b80c50166018493392612396148436e939122c520be06080b300c605ac0ff8205031e067c1dc882f21014c4609c941300c6017480c9239066a4c448d3541380c601848e6539184c623d2988c26111e9463e3808727106918361fc85e30c1a181450940078f961f243ae874f000e04f209cc5cf02713fde02e900c8ff31bac2b547e7a31e3fda09cc1390ff21f9a8d9c0c5018201742a685310a66173481247f988ae46c23f3c7e700ba407a2eac0c301661b643338699062104e69c893110fce115ca098707107e21043fc87bd0baa167419a80612366501c36b8138a8571794302413981b2018402f90f123a24a1c8d48157034e00d4105806b03ae1cd49a48139077e0b3c00551b381b2031406180b300c2017c8d9852121e247448d48157034e00d4130820b00d6075c39a83b9269204e418a9220827301848e8805f21e20b0c3af81390495504e98887e708ae04dc06280b300c2504c29091d1066a46a4130890aa83701848e882c304c2017c87880c1016605540ab917503fe08140c7819f0772206c8445413a7224c443f3813700c20cd44859407a80e098413291d10dba46eaa03d1892352098c36e9198a7eb115c06280b32512460429053c180c649ea9c8c4570fce46c494453118fce115c8d89242a2bf10cc4ff4a2ba46a116c91d47e7a622115c27a84ef0fce018c93d845f24b64e4409b915f14554e460318061239a008c00984250c36469c13088e4a2bf1a5c34889ca94571a4c8af8a4314564dfe2f390550e0d4d5e19e82cf26ad4c463f391e780ba018c80c47e789ea1f9c8f3859913cd479e8f3813709ea1f9c27789cb08b2117422b805d2622405298bc3cb04094c4620d8666a3cf11748d5c05d204d1f9e22e805d0fce409a244c02300261a4c3488424815f02bc24447e788b2117402e87e7202946561f184888fcf115c01180130d26185c21246fd8dfa149c3f38548801f003c0019390a31b1c4c1ae515f8d261a3451e512986120f62098c12503fd04b6098812d26890256a0b8094a21b0dac3854137909604da1b2c26104c6479c1e79198826f0d94a1b813709d6030c06080b300c6017c02e82052372443443088d911c2471c8ca847f0cb642ac8bd8315120e0cf48aa86c322be1c4c8bf510da3720304a1b80b3040a46341b2870d0e1244a443b91c7066a4432894c0c30166017c32d8653062a44a48e3826321a2055c8aa51298166030c18a806110ea44a498b8894a31b0d94a1b80c3018202cc030805d1fea1c34384836b040a3f848c2865b0ca60c548008363225246ac988919486cb50dc09b870d0e120dac1b180c10166081422b806300c2017c02e802300264e947e490191fea3f8422c901526fe46548c68365026a109c0928433117625d40e889f0a74b018c030845d274a47349bfd37f260a44a29d2c06300be1174873815722d94dfe44384f511294c5e17b91baa21b030c059826104c646648868314a3730d8c8854a358ca611fa1b2c64b0caa) (ReplayFast.packedGroup 6 0x54fea6294cb2a7b138c38a5535886254d2a9dc3b10e3154e62cc8b6eaa6b54d438055378f6620d2a9ac83d10061892a99c5e50de61c0aa98c0c703f954be38f941eaa5b14342ee552b83964ddaa94c1f90bb536de1f98db6aa4f03dc1865525aa4a549c5da859b1791549e2ce85a31de954962cf85990b422eeaa91cbd30b463bfaa90ce4d0b462e3aa8fc4d70bb1547607580a0aa370fd430055198d3e0e4438d55178a82060c2c45515875a1c62a89c3ed09be1262a88c477008a11faa87c001133d54360e881cb161d533ea678b96aa17074452f5509902a1efc7f35507a7f6176aa82c3930afd540e00089b092df00044b749a9800226a2a80c0c9029553fe27a86c4a9fb142c06654fb8a7600c2a7cd37b0e0153de3f9881ea9eb0fd424f54f3875a1c72a78c0f5034153be27586c4a31f17b4379918ea9db17bc323542f8de650bc7de54eb8dd6159aa74c35729cf06ec0848186a9cb03d429054e387461c62a70c81310421b12392c05b0e49537e07b8314a9bb04d498454dba58e1bc2a6cc53d0de1535e3de83be8fbb038c3ee5489a91240329e2d3c502e1535601080c305291ba62f686e88ce7200440a8672a9a7191c32086530899534628385d88aff15fc94c54cf839a2b1a456c001115953360008992a993086416e8294a8cb11a4323865e8e9300d43a4440587be1012a28c1c528c950260df94088e430374390475389d61d4a04bc039012d1c8e02c872286df0dbc93d540183da176a13bc2cb04ed41560d9905482c306d40b053ff81de51427b6c10927fd25ae0df8f6c807f00fc4b552f7837e5002340c68125ed4a9e16e92a681475304a6480a2a997126c24c802f07e6281c14954c98032006c14780cb093100163118004a98f06042c554c58302530e2c486ef0719530605b80b9051e00bc24c54bd89d20b8406654bb83e61772a4ac64b0e11523e1088254a83f0c941aa541b87461c5aa09c3a70e2d504616b825aa81b084412c53d18dda190a9e0c6c9276751c438353a581b600129c8c6ef06b14de61e593b2a6bf0f3c8104683863e0e22007c4e305c21a0c35f4005801e00129abc5390b82159a9a2c5c128954ce62c99338a3d74904927866b23d54ce62d0859f1771295657a859714a94c6e58e8af108062bf298bc0f701e6177a3a9c45d0ea54c462f7863ea4db03bc18a442fa04e10bc93d45658aca0d6292ec4030802317a92ac60923e328bc3634f6d82223db28f3c0e5281946ce5a88b5b08062d4a8d8c213047946be2998588a35706fca2451a981ae132439251a78de20fac8b1c5fb00613dfe3188f7e80eb03c423a80748e3f086438f50e182221614995505583324a72810c0f31fef0c3434a83149fdf0b5c12b4fe3810203ec0d5934494031bcc2f289f1a0aa1c0249bc51f08f1214610590e08f1f4de43c79494905f150c378482780be43623bbc29f104e1d0c3bb948e904f0a7c049481185e60f1a3a9d25d08be49da39dc6d906211cbe26788108e47020c10787228c1b1ad432345d58c32199a2aac457126d1546a3886c4896b0cf43af4097853e025a244c83d0e0d09261058248862709cc94a41398e5e1c1a005c06300be1bac2b740018272169ca3a806100be0174189800b091200048f384d12002407c7e48ff501c60b0c2a98851066a1d4c7f593390416097c124833d2026176406080b3096a05ac98b40018912000403194130b4e017c939921921ce131c13182c3066a469c2ec882f22da17444298810800312242d3947500c2017c22e91d121e2488419a800123521764a0d400b88ae017c2aa800b08b61544a5f90e28aa304e400584570626155422d85510aa6115c2d39475297e17548b1455180c252fc8e5400b80c601848e6806300be439c189855508ae018c00594bf2821002e09c81b10aaa115c06280c30166018c02980210586002c0ab916d297e49ec92d86d7104e183428e869b210249b434684cd051e505414d91f680170b0c2aa826301b604e40d883130aa21cec2d3800b08ae018c92985db02d60f2c43a89f10dae49ea4f8c0c50166147434d94bb11291cee22b91af0e75000626880530362154c42880db04c60b0c3a593550e6a0004035473b8b4e51d4030805f2782489c8eb873b21ed15462a885548e77154c2eac26311d9155618981390b4e51d422b80c5018602cc031805f00ba004c010900120323f242a991ab0dae147434d868d097a24841478fbf275a3f8a189c05d062640342a8c0632472122422b845b297e48ca244c0631fee48e422e924286270c4c09c436f88b6499a189c5a708ae018c18985db23620dbc4ee86d924f610bc25a436f88ae46c41e4836f091212d62d3947500be01747f0901f1f9217442a989f0891313442d3947500c2017c029845d22ea4744878925501b2055c2a9885126ad0dbe22b91b100c6479c93d85d506de4c6c9d29272885f11749444313818a030c06080b302d60f3c10285d927a21b6c34d83128273115c0618551085e04e422e845b096a155493092430bc2122495b455588ae116ca5f80c5018602cc93386dd297a147225ac42f0272154425a845b08ae031406180b300c2017c0298021297e499487192672396458c2eb86d70c1a036c16191670a3a497c0d384a10d361a3425e84cb051e41f450091f0896b116c22e845700c2017c02980230026)))) (q (q (ReplayFast.packedGroup 6 0x3cde2e2848d0b152116571869306ce056418f811b2b7258742cc85911e6e06040be8179029657dc7a1961710893d0e9e387092aae349c7a38e610ca61104179825b1e860c3c64386bf2c55585e2c885992c52589c1fc84131cc258ccaf455f7a9fa04944ea4f378b22166418f95b902362b8c349836702b255c41c68021005e09b438f821f0442049479b8d271e8e39846438f412bee57a411495eb8f6e1e4c1504f3782360c7c092868307620e441c6961d2b9a587caf58af91b4a3cdc09a81d52c2e0f02b0fd4fd07221a4cb0f85c50e2658b4a6983f9097e06840e3962f2c6b0f04b19c7b72c631ffc7f3562f9cce33bc7358c4d0d42580492ac22924a9211642284132c4316447a04845ac42589442284fd264a1afab10c7150b9a13f427284e12c41587e349961ea61b397c6b6930d158158b62e28581019a0274260562b848a1a848df44418b9211042b65629ac4a1c5427085ccac4f211438a85cd09ca5882b12c4e31b6e127aa7ec4fd29f92116260809d2c42018c4225623805e150ab10c4c1276a11e2b0fc7150b164c94007561d875e1c5c1709434ac370e8c18f836b286a58441098336ac2f056c3b187b8abd704947324ef1824a39a2571c591023657ac1b385990b360c7cb0d81812b9a585cab885c70056049481a814b1de22b8c6398d9129ba3a82b0dc1251de558561f58424abd70564981869cabc7369457c81351e6d577e679822918a1571eab8838d00565302a65c3f108a953060178543043d4e5e17790d5848a46ea867c31f06d657aa83ec3fd24c2497c253907c85470b9471a4159a1aa433c092831f2c2a060408d8af7071a09b434183911a52562498093450d22368c7318f351ea204d417983bf0f6e1ee43c987630f4a0a8c150833f011e06840e38c8904c20562867d0d5024a58543488181268a4c04ac4831f25ce046c34192d527020e3416f957100420e4409195b92b8e1a5c37880a30a4a169c867943f272e0682867c30f2982433c979c59b1df9433e9798d15150e331c6928c0d09e604d417b90cea5e758041df87b90fde166c5718ef125e63642a60c30f1c9a39ac6778d6d1582397c2799601026a433a86ac697024a1664af0961503020c7c341838d25ce046c98080a30e264d14ac481250d224b549c0859906e25254187859f2bbe2ba47818d951e36578c86a4e71861e3a2c67a8d73158a39c474395db21ab04d435090d48147162ca6580a329820324ad256198b4e1562b0bc1812a7e162ab0ac6972c114dee64382f32c061c1c2e9937aac271cb43dd5611874650d4acd828eabff0e44aff82a0ac1f10c493d560d8caa1c22b05c5a70e2958260928f3eac0f13c4af656058a764ab2b01c2f72781580617982ef189957fe1369434abfb10fc31f55fb8cb21c22a14d42910461b12afcd4710d9157de17982ef18a157d6270849aabe7089413555f18a761bc2af7c4f32bdb0bbc9e055eba5ce0cdaaf4caf52a86579e7a382f31a4d579617986c68833106430f4367864a0eb4ab995872a2a1c5c1b386810ac21bc240fc7b3103d578e68d82ef18f157867a7859f1e39577e7a895dd8b3e3c7aaedc2f305de314a980c3a3260157662708498aba717bcae955d785ca0952aeac5ef0c3d574e222863eaa8707541e34f3faa863bd677a859b0b223bca77acef50b2a3cfaae8c5ef0de1573e750859b1d6d57362e0947a933300044cc55cb85de0a8209cc1390a9157269a08568ab8f1bb42fa9570ab8b16642c98f8cab870bb41df55c18b2639f243bc00110ed56fe944917d0ba24a32adec02104460a1406655bb8b223d22adcc089004e55c2adbc59115e956d624d953d89c254f2ad9c5ed0d4219ba1c5c3890716022cad455b18112022c1c555afab5200c4ad6c17d2ae156aeac4817d2b1255cc0bc814caa5f02e42e64167875a55cc1c381672a5d56a6195832d0061569e2fa82229adf1c0437b86f51add569610281a0a6030e2c0459300aa03032c05c8310a5bf4b7c24d95010add568e1d183d4ab43166c2c88ae6ab3f0bcc1df559d85aa0a3a980c3a326020e2cacdc2e10e2d36c637a86f71b6155ce19283ad2ae60d72accc3870d021bc2acbc3e709314d8e02b93628e1f192c387559583de0f5aac9c5f50bde41aaac8c5250a99563e298854cab1b190c320958b89ce11321b3c325070e0e2438f817902fa0d9aac4c325075a0e22ac3c325075a0e1aac2c5990b223d12ac1c2f303964512ac0c59d0b362f02abfc047013d55f60a5856ea83f16742c88be086cf0d74a0f8367029955eeabd85950b223c82abdcf8d0b363c5aabcc5fb0de155de074809eaaeb55d47c6859717dd55d62c8859d17c955ce38f8386aad71bacab55571871a0e2416f828eaadf164459d556d972616445ca556b84a2191aab4c5330a9a0f9cab3c04f08495596746859d173d558e2cd8be8aac355845e2859b17dd55862d1859d1e41556eaad859b0b3a2ef2aafd55f1ca6168c5ca555f8b3616745c6555d8b462cf2aadcf190b462f9aaaccf430b2a3be2aabcda10b22368aaaacd270b2234a2aa9c52b1a492f26aa985910b2e2f22aa9cf3f0b3a2f1a395c72b0e015546a3f8fe6aa9f14a42938f6eaa931684aa4554d8b26167c787554b8b2616647c455498b2616645ee554784da0e32aa2c2290e05550e2c9859f0b323c32aa0c5110dbd) (q (ReplayFast.packedGroup 6 0x332b0dc50f09fe0332a9fc0a32b7206042d883892ae254eca6383af004254fc97c8f370199584608d95aa9b73164c6dc52dfabea4b7aae0d2fd07b1567e37891638bf2458aab9d5790061555617790d0aa8b06041c450b387f256427c5c6f713b13bd62d3871a9b5f014421289db805e08f24ecc5e72a89122624486068147049405148198dea1bdc6d746818ca258e2338c11b150d0cb63c987b682b314eca2d40a382b20cb405186711e960564340930103023dca340c1591ee63a1418f8a1303025624341838d1b8a0e441d8857f0b3e071c78c81a11e6e0274a344671865a0564338930103022b8a338c0a302b20cb42cc8e651a56166c5718ef7030256246d2929910821ef434186930722567c7ab40a3865a028c0ac8f5902b2028c2cc8fa6865b0cb434095551032538c2e4930102f202241d187172b9a056418f9611286a5894acc8021050a15843389573033a06641eb869d273258f42608d4b1952371c1fc82290dee520240cc9d90d020cb4ae690b313b2555419695cd0d0220644ed954b286a09b42c98f3f0d263e2cb1b962a903357344ed83ad07223bd4b0d88189deb0bcc2c98db90e571bdc39549dbab9a57024ecc32d2b9a1a047a789d913b63bd479f963d87461c5c980817929c61724338869f2b9a028c0ac831f2c2250d4b12959904420a14136871f0abe1afc9bd8643033a0fe433394fd098158aeaf392929deb1a047318d291e9e555419695cd2c5650d41368ef50d263d441798c890452579c150562b9cc657341c883ad1b461bdc79f86931ea256f6179872aaaab0cb4ae68681014657147a946818b321a02244c7f7091154266e086931b2553066b886f72bbe520a92ac5c90e2924167cf86931e2d1a0619695cd02b20c7cadc890526020e8ca7181790e2e50d42e496110d3e5894170868104da1c7c01082132b7a19c40f7819d07ae0ba49cc869d09820fe49bd8d2f1ec24954646537baa1257a2482d4c1065a57342c895551e7e3984349937b120958a61148f359e6a1c1a3c7c2c10f1d530619680a32b9a56ea85ed5990e2d0cb6196930102fa06041d19435298258427d2c26d05413cd695294b0865b046c0518fa5217a3cd4ad5832d0b263d9c6dc962916093cd605190bd1ea63cd437a8f4f0bce34a4aa28c88ac5304d41b890d8ac371a4c79f55e18fda20d285ec599023642f2adbd4831cd142f67d280a32b56578434194350e3e58a4b1590bd2b6e56ec94c81d5107e1d940cc815b067a452aaf0d5ab1f4a028c1c89629217b56ecadb962b03aa15fa7d2c0a30302562418f92e70f7f4b543b1c11b06e119c635992fd2b2a0332051d61b014619c40ac87630f7d3dce2c98f848ec719c40ac80a30ec6167c78c47638ce2056405187631f0a164c3dfc1251e951d8e1b380a30ce205646e287bf1ee206047428d470d263e94179831f02361a0c973838d161e0cb41c8871f026a0efc3dc8ca5061e1d8c85b90bd1ce309840ae40a3ac36049405186711e9e39c434995e09ce3028c33883672a963a246a58fad05e6371c08d8b13063e06043df92e71ee60cb409a830f195208a485b40a39ce2028cb045639888a1912738c84b024a1a4c05186712c7239c42c98e631ea20bccb1a94b104523222b1dc2f723e252c2b1cce7d1a7a3e2c1799635296258de1148c9aac6b20143ff87bd104256b61df88fb0d8d53fe01595aca92f1c64867d6170b9942ce2c98d3c9e0734f4738c5931a5120662c98f8a81470604a7f80a28f7f14e40c094968147060486781250236060433896370b3e0d9c19681810ce20c7c341961d071a55c438f8021005e088440c80a315161efc57448199b2a1efc66540a386ce0cb433880a31a3633d469b8c130d2604d41878d4d102b0bdc86840a383020c7c973838d2ae2088401780210e3e58743418367065a19c43df80a318f23c0c2e28713045204d4a6990b3048a3c6a3dfc181071a09b41d883911e6e1a4ca3c809d0342071c07a87bf284657a4241869f0982534c1fc96351ce11efe40a88190f7e1ef41e08a2918a558de6948e632c720c7c3db838d0f2609b464482292c6d58e66948e630d060e441df82ed1911515e09a86fc865b515c0a7802b065a55c2b1bc2ed054158ce02693a0ac5f0bdc363562d844a0cdaaa1c2f32a8558ae2cc9556ac431664aaa55e98bce19baaf3caf5296153fe29c9497863e4c36a4b957095eb1e5c4024671ac3619c2482c59912092b8e2cc96208ce3046c338474d8e9a1b22338c1250ce1211617992972c260efa338c6710b322b8c3498845120b16447a34845908a2b8c3498905261a1c5418785911d6a2bd4af384f503aa488495d9154a61b21145718693120a1a7c2c88eb52bd2584ca7f4905908a056457186930b3239047328e6b19de39a427a85e7189a580411489050d913bc67bf856c8ce3049442295cd0e122b8c0c08f370d260d9c0ac831f1de21a0cab8838d07220ec43308021005e09b438f822128d2534c04e869f0e2606842c581c7090619c440a88190ec61ef42cc83c1261958a62c88e60908b211477881252b093bc608d831f15c61a4c1b381812b9a1a0c97392d5024a4e042cc8ef09abb0bdc6ae4ef1861e056479c8f551de23d846978da915f6323417b8229026a42dab13c5ed0df61a84b0fc2450c4d585e38b95f789d21c627a1c5cd13a5) (ReplayFast.packedGroup 6 0x59ce1718256ace31394227475fa2fa409c91390f70ebe475ab37c31d0de159b62a0817f2cd657642c6566b8b0e162424c817f25a559a60bd8588accf00047f288e0a423045495651efacbe1bc28c1c7f30cdd443e1f296609fe307549bb4fe59fe23f948879182a34348448d0829923dd59961ac810d821a1bc2b31c1150061598619083230061597e193965eac9f03242274ff19fe2593ab2fc3290061146e26d851aacbb3f2c2a9901aacb70004470565985ca095a7f8c26504be3fc2b2bd00f241a098c8e256558dde0d52230c4f108c1594e9159651a4160eec8ad564fa36e443c7ff564d829215ba082c105020e1bc2b25d0cb067a46dab24c0b901920812b22c10b0ad54f3627793ccac87026c0d05641938e033404d89fcac7f15042c4563985b60c529e6c3fd24c10e7e1cf93ccac6f004c011805d00c610a423c5611940e531cae3c53f093156e6009802300ba018c214847cab6f0b5418855af89ca11fa721c6f713b231826b4c56b27ba159a55ece431ad204d455e559b88fe54449a355479aee2b2409a8e76aa7f179c7e955098cce492a965d2cb098153fe0008918a9eb06042c654c182d211e29d9c4b90bc14c3e2ec85e10b76271a978c3e508a142f6282851728f13e6e2f3866c82cf04940b34f1387460e1a182c51108fd059e18f81671e26028c47981f302f20e8c1c383d7060a1b6c14794bb00424c3a789d53f02ce1a74a7f80a311e6241498083a32b3642f2737c5930b3e364a4f2c13521b1059e18f81668337111423e41678336059ca9f94f50d2639bc4f28cc98b26167c78949e58b261a4c36089e50b3e542437b89d918ed279668c8cc908062792737c69329ea54fc33886931cde3c042ca8d910dee27646394f018b2a3452737cd271b421bdc4ec8c869b7b165472649e58dee55420cdc1672a7e066c34e491d9e8e165477e46719df616547a2419b8336028ca7a86710b263e6c6df8d411d021bdc94c82f3107a20d442093c10e5a1fb43de811b09d61b1c4088b0b0d3e071c41885dd1ed6169c29392f08ce353d4051819b2b72164c338891d022e350c4ec8ca093c70e442bf491d8b261bfc48e8cc90dee520c11287638ec60cda48ec59302f2247449f89e30de620646de85b72c82586cb1f49e393b2309a48ec2f3253220f4420872d0f7a56b2395c8fb077d19c62c994c083e314a42938e6e8337066c7b08e691a5e3d141798e6913ca56e4051817929ea36a437b92990e5620d41c887ed07124f7c08d8f392c9a247457d419bab72028c0bc94f50ce2066c2db883127be590434f839103e23c046d589e713c615fa780c2f327661b1a0f8cd6d12e61bdcb0d95b70bba08940f88f01066d066e33880a30336045c4ec8c8e923b169c29592f0833753d40bc80a329fe56e4ae3959b0de242f41c883af123a0bcc39589392c9a58e42dd849f2b5e066c6d3940187f2280248ed59b0de205e472f89730dea5934b1c95510b76127c1fc819a8ce353d40bc80a32b72349c48e8cc70dee4a643389551106e20d441f83f910261fb43b294010b6e20c4b20869f2c4a57a40cd9546a803331c48e81792aa6349409a855902b6169c0e3964d28020682a7ac0a3075a4f7cb084167863e059aa3dc4032c95515e2db9040a80312f42ee4af58b6e2bd49ef52e98b62281a482c3a327bd059e0b3890525d2028c4cc93798b5a51ea974c0a30d3a1c248f8c6cb106124164828166a19b07cc2f04f6fa5d2468a780c1ed26f12c36114963a920b56e405185b7106257340bc93df2a2a590434f839107462bd458689050b263e72482c0a32b7216dc0bc964110621a7c9ef83910746545457a8b0d014616dc9ef951515ea05e4adc964117b20e8c418869f2b9a12842c989051d06351476a82f323e240c2586cd3313d639b4464961b1eca177417981c70d8e584c1e14af58e1a50042ed81f126f128d657a82a686cf56e405181812ae24be401080cd091a16bca634167aa7e059c1b389999332164c2ca8efe93333d242cf8f1686cf05e4a9f80a329fe56e41b3869d02a626644efc1f30746277c1eb499981461a74ad58a350b2616544da8998946b1a74981842106ce28d42cf96431ca2364c7808d1902362b9c63b813505da433436c90e4946b028c34e95ab13aa266646485bb284e59120b3c179014656e44cc816703e60e8c1eb838705aa0a3c010964882cf059c2c98f630bce39b44f58d3302f254fc05194ff2b72571cacd8693217a1bc4b268f6507220ebc2dd82f3077e53d43db819b0ffe23fa0b3d53f141e05e405194ff2b72059cae3959b217a1bc4b2683af0b4e16eca7a819b07f2046c5864999aa7e028ca7f95b92b8e566c37896370042008c02e80630c0228d44cc859329992c367a48f6f1b86515c586478b8f1651320bcc3b102f20e22b26d6412c3606642ee564b88023ac2b21c4032c8556ae1d786b38d661c5a0b3c0a32b7256acac383ad02ce1c5c1709649ac361782b23c5bb0e3559164e385e0ac87100475248c991921c52b20c3af070e0b8438d55538a52554aad7c0a302f2586c2fd95af2c7e16eca7a804f033558fe38a85dd0d76271ab1ec5290a563cf24f1d61b13c558e61f583f5033528d62838a34ac6f05e4adc80a32c3a586c0cc85e0ab3705e42a1802307d60fcc0cd83af2b360e1a0cdd61b0982066c04e85dd0b76))) (q (ReplayFast.packedGroup 6 0x4424391c723144200044cf88c52bf6284a462ca170e46288409b80c5018646e44a186fb23821afc34f85e50c4e20243ff94b50d1e2492391ca1f142e04dc34f86f30e0220f439687232c5e25e2391c137018a030c35f8a170de61c0441e88030d3e2f248e086270bca1a2c5094137826e366c50f80610dfe1c8c50b86f30e0220f441a88030f42504c4a191c11b7e1a8450d88c506820c6c4b083a323921a2c32f4dbfa826470450b806123b2189c32f85ed0d16286a391ca1f0002267c03080630c8a19345098d9b10a6017402986472826178c37685f712861c5c50d86f707220e8c38087032aa22584a6a8837107a20d4112822b06361cb43d08337068220b4a5583cb0792097c12182611ff20f8407e8fdd27821b1c39181a701c24f526cdc06100c64314a768a130c8a287c000899f0ca628846df8d9b128504de510960b026d431650f8979142e02cc061831505ee01848dd82f700c6486431192289b7f287c4bc82f70166030c18a86030dfe018419c8dbf143643148e0865f2379431603180611b9f17dc3234dbf8dee25e4000899f2c0613ac031805d2aa236d61fc84789b37018c030805f1b36191c376835d07221c1c42094130f7a1ed44bc4d9b8d3e362e4a6897917930d7c87e494d8e0e0bdca3b48298c7a5962266c5a709990356aa48bc8812f035404b4161820205823f7c02f29091dde0688776825b015c09646a9810a1aa23a8c0570ea11f460d290c4800f015c003400380d6000c12547b1860e0c0c06644638f62118c2f04609809e4bac09444858c8a19042fc844c88c7118c6cd85070a1a362c6eb84851b6a18246bb87d1104620a43f787bd129a253c2d385b11b7e14ac98f8dd50d7a1c5c61783910f69253e38a82e70e3125362318d9b0a1a375c4a5894f2c3616f43048d770e320e4427596dc8fa318246bb84631b3614346eb84eb2dbd18269ac84631b36141c6c584851b6a143c27f8155129e252cb6787170e3216f406686bd1baa114c617807b086201a480c4551ad9e0f5a242c7b12951118e23183510b3e36a2231d6e11b6a118c2888d8b2ca21b443568dd508a6583a231d6511bae13ac34f84632ca637642428dd50aa24c82242c6bd2db5118e6da96e1094213ac9ac81550a3a02dc05a80cf01ee03c435f815126b2375c34f8d8b28e2376431084a1129a5b9c38c85b11b7e126c38486330c96373c61783ff00d24c24b3f90011fea118c099848510a21f443ff8608a8e31b14a388704adcf1ec4b72c7130bb55b6e3d8894f12965b6c94f56538a225b8499296510d7e0b9cb298718adb716f42ed56d78dae1c22b28d6530e294d66b288aa126b20db46ec55e18d7a1c5a9acd6d726b235dcb6d96e50b4e4f7c6da85b11b7e14acaf08dd70dea13ac61782f72bf357e438055e1a7be36d428893291b16375498f95e126415b963d885daadb71ec42ed93591aee5b6c6eb83912dae13ac2d88dbf0b2a366cb6ec8452db95b6eb6b87b10bb614346cd96538b6216546df5359a6b25946b6b8aa10f62253c4a596512dca5b6c6c585012ca60f52b72d3df10620eac1d484dd019a03dc1ec56e3a8161c6ab6dcaa10e1a36d422b87b12ca25b5c4a7894b2db6375421896e32ca6114c1e8927b0dba1992b71c7b10b76176ab6dd6db2ca65b862dd96c6adb71c5c38c83d10d7a16f49cc565387565b3c07893c4aca32a843868dd92dae1ec44a58d772db6141428b851124961b4436e88312ca659443838715108230bc2de87bd2b864f14a348cd1257a00fc15e56db8e1a37643d896db104620e438086f5295236d2b6dcd772dae13ac6eb96db0d915b7e94b96dd8d363342b6bc7b10bc1108e0278422a87b06dc17385d901ea4da23d8c7b12dae2dca3d8c7b10e321c54173894f129650f44e356db85ee30bab6bc7b10e3206dc38a82e72dae253c4a596db154207dca1e80ccadb7063c0aa96db03f95b5e3d896d70e311ec62d88dbf0f6204942d88dbf0b2636a2b6dc0f50bb15b660fd96ce8f63165c5b943c385e60f0a358c6b10f615b5e4a5894f03f65b3c2dd943d0e295b56b6787170e320f54b69c3d32da30b6ca4556cf87560ea406656cd87521c5c16d936cad9707ec1eb56c98b621772b63c4dd0e295b160228078ab4b022404395a4ad870224046858cad830dbc81356bf828e1fe2b5ed2490aa648e2b5dd65f29b15ae60a08358ad6f0e4c1df4dbd9b7a39442cf8e60ad6b164c2cf89baad671bb41ab56b18026008c21156afab9e16642cf8ea6a6fb0ca4995438b806205f41c5477b8ef64df2b56d1ad204e09848eb56ab84224c8ab50c1a1022a5a82b54c31d28b55a9e13982a0ad4b16b4a254dbd8b2636f2b51c299077d5a860448030ad3f0224045838cad3b5a747a9859b1dfd5a762cc859f1e41569605880bb2b4949be046926ead3707141c45699ad32478c836829d23315a66b4c8299053e4192b4cd05905364642b4bcc370b3e30e2b4accef0b3233d2b49c59b1c995a4608d8204ad1f02c405e830c82ff05fcb1f568d85aa0a42b45c5390de15a2616a828cad0f0cd49255685837605329a1c0c726855a0e0dd810902955a060de932aa007409480191d4acff473c80e8263243949be1f38030899b1334937567d87e6125ab3dc35906aa07040a65679acde5816a6c9604acef40349058263238559d60a2932306ae) (q (ReplayFast.packedGroup 6 0xc2a63c3a71faa504c1ea83d3297f13a4b68547f8922531a8c5c5cb0e3142b60df969a9fdb1ad43204929848a24a23f3d0ad0fce3fb2856d0ad04c609848cd50ada31609948de41af835606940d790ac9fbf036c7ef545d981a0bdc6984fdf81be038c7ef5309835606947e1479b81b60b0410680350532099417e879b04591546198838c80d701ac1328550a0630ab41874fcba8fe40c2506c04f0a992496081963e913f123c1fb400589a600123cfc1a901c21d523c4d5f70d7d1db617082948e8b1bec122885288a713642294733a52a0e4c399473fa33e483412f91c48dcf5b3c38c41df8dce156a0eeca0d0bb101ae01a806a8157049405541db84c64302055d653124a077c40d81dd0772173c3b6829701565b9a0d1c1db0ee21e7a055c0d30072024c39f87450f121dc40ed81a3015606a40d281a72dd651241b9945d218e0e0c86e476daca624940ef881b0eda5b9a40dd00d02ae43623b6c76d038e176c2f094bf08de173c1dc965303ba071c2f085db124a077c3b6803910360a7407b8a3121ee055cadb8ffc9037034c44f88a101264f2c3a2877103b606a40d390dc8edb4c240ef8925038e17840ee96530772173c4b2876d2dc2286c14f881b169e09942378fcaadc3071c9d3c33507b11db60699653124a077c0ee83b90b9e069c0ab81db0eda4032984c1c72ca624940ef85e10bb60774b7093088edb1db419a8741274e286ab73c33514355b8622b94bf89b65b6a984c965038e034c1dc85cf07b20cd450d93a710361d143b881db034e4c2250dca1b1fd5206e06993a710361d14055877103b52596868815720011416993825683bf077c0e385048edf00a421245058bb6178426d96db07b252fc25c854b009e1dbc3488425005214123b7d4bf0972136c027851d01621dbc01681050c2210923b7c04f06620fac37889650849077e1dc85cf03ba034c0ef876f0e72071c2f0965308ae11bc0369026a7bb03ec0bb4925838e176c0ee80d32ca60ee42e7892503be1dbc39c96e1020205941af93dcadc317842ed84db07b212e4b70845708de01b48074925838e176c08081c302aa2492b55c21f05190776b7483a303b9426e10f92ee8aa31e0417e41dd838e176c0c791ab2d56154422b80d32ca60644b7484db2db60ee42e783d927025bac84d81a703ba1dbc39c96e71fad5bb637f8666adcf00cc19a96e6add73f5c0ab909aadd3071c2ed81c72d56154422b84db2db60f5ab73cfd7224a4444035c26500d55b6e25c96e08aa35aac0c8818f2ca6071c1dc85cf0bb6136c09081192db60f541eb835f0db603dcb7393dd0aa15b9e0df9449271a50d406182ad06215b6e08c81212ca65b6ab70c6db2dbb03dc28e56db838e176c0c883b90b9e5b6cb6e8550adbf4ebc21256dd8bb6071449256db838a063c1d19448924b52a40a643e387c6132c21c406d806601b22a8c0d31fae426c01981a702ae24940ee45058db6141428b85509b031bdc37a8d80ab2f02d4064851c89af135cacb56ab838e1782b3ac0172ce90de618d8378a71b4e34a1a5685837e0612b3fc1c302a159d60168424aca7071cb28c4710bc129765f48a5d03aa2e6216ec21905ba0952b17d48f008602dc9a3560f81de0b5c18a410982125a1226fc0ed04090fb626f83ed08a9582e02b8059068916262d88588abb30594aa4c101029d547e172825aaa1f07040a854d58b5e547c2c3548585d21b22a3bc14502e1518626184f8a80b044c01853d58f7a0f129d2c5110bb14b061b092c0a3830d8418e96ab23814b0618e811b23920e9c090804d06ae4b041ea5393ad0615ba9acc6eb0b1216341fa95d8a67b1bbc2b44a2f89e20ffc3628a2f0c094c7e29b854ca4c714f42b551d98c7a11f28e4c35f27d147061b09674a3731704a0250c598d631b43508c6e9ff3188c91d428985864e9213ec28904fa028a7f9c1b3030936fe349869b061d366e07193929b174c9c12c4a218116021c15e88d6943f132c1f184369437055c85d4a1781b601ba509c20503aa267e031805f2156154c8b64979862a3f924b0c15722f52536031805f0ada24f2007c00f0e3522fe2c8859d117d250e06280c30d1e1a5435f492986360d02492d33d00d923d622d9262918b018c02f85390b8215ba443c1cb21450be6a30806e825b23d409682f914420004981899e90a70c6c1c9834085f30be450b86f3125204b434a812d0ffe0be450b8925296a1a445094723826a430a17cc12d0002267c09bc651230104b617c812d0e122882096c723128600044cf82f9143e231450981370d3e018c02e86f70e02366c41e872d0d8e1b1417b84eb12f211ec1b483f9110e520409682ea8e47287c09b869f00c2017c8dc831d1442214c1ac42f98e4604dc34f8a1f0002267c3298a2105f2362c4a1485386be25344bc42f9943e1c8c000899f0ca628844628a13026e1a7c37b8701106e20f43ff872d0d8e0bdc4bc8d9b06d2221c096896105d70ba4112825f1fe504b650f81370d3e1bdc380883d0e5a1b1436382f9106e204c00087230c42214c262812d07ba10e43e487e10d6a13dc50d84a31f3504b617582f90dee1c0441a87a1106e1ffca408605044e08ac12f86e50bd204b41a24d9b943e04dc34f8701107a1cb436382e9106e1ffc391806100ba3f941128961a9621ad450d48c58e462314326950e918b) (ReplayFast.packedGroup 6 0x51be1ef946ea9931a3ca645719816e0952b1cc3e508994cfe34d851c8ef30b54b98473d8da658e2117c261041600d49ba822f0ef21cf2126c24d006a4cfaa2cc07728b25c6299bc4c508b24cdab9bc6310d7e1a2c32e4f7f87ca3dfa21bc0f7086d55ae31d86f0a6d318e4378446988d24efa193c3272ad655e23a7c4c905a61d3a50bc263142d10de16d9368800f001c21b5735843e0a5221dc7610f9e10eab99c55308755cc61548310ae5f139c22a572d8382054a3eec3f1089d043636187dc8217042c086533fa67e01ba27dc4c709f55cae236863528b2113ab94c05d01de0332a2fc3eb28bd070e0e1814cae4f11d403d537581ba01ba52cc4e114b1050e0a1835689af038c168826308ba00121ddc4b109ad068e9ba83bb0352068a7bfc4671efd5c963498fceae475c8c80a845d24c15c8e22c845b203d5c8619b971f809a04a2314d3212a6e18a242bc265235918a62f286288ef75c4c0c54149829215a203ec07d059a19ac26788570ef55c7627388290c7a00bc22a571b8c8e198ab8cc01b089d5c5e2dd93ec8fbf0144214448b8946518433587df0faa122aa30c4a328c14d569aa8007001a10da8cfd19f238a09848075713871a06f41c341e783ce177ab88c1e70bb54586b899710a29b42bc8b0914cae2b16642ce8b36ae275c4c0ea81cd16615c4e62981cb16795c4653a8a6b03a2291a087c10f03095c3e078807aae1b340c2d08b4ead6b117422c9016a60f03bc03d52958b42168c77c51e183da28c28eec27323b540fe1398a0985e61cca501d299260e4a524b3c273011a021c04580890122418c81f848702ea259a460c01d010e00a400a802723ba280cb5088c10b2a2822501c6931289275e22a8476937f1054ac749bb93ae26fc2c889ba93af16542cd8a02936f5ad44eb8595136d477e1af83a706ad47767e8801d010e00a40128015004e5a840944f7d811a022c7be51838dda18fa8acd6a704e6460c3c850d784e61cca830d15902ae435a238c08d010e022c177827320c2477c25584a723ba11c48f0570ba70e2402b84c0bd01761f941db5387811602249c356e78bee5b9ab83c5390b1d5c16b828b810b322df2b82c59d0b423822b81c02d0a7e5a162c696850b0d5c06731859d171d5bfe5e9859917dd5bf62ce8599179555b6ab685970b262df2ab6cb7f0b42381a73ece7d1c3616745bf4e7d8b2e16445c045afaada16742cb8e7c891b12342d78586adf7166c2d18b80a83f03a40504f89a83e2fac2cb8f88adf3170438a56f788063f9ab7ad2e107b1461e2418f9a901f1a543f2478181ba461a180c78106010936105826104991cc619f8731101d5bce34a80a2ade307cc2ed5371a6e24c82a0cc52f00211f063e287c0897712eca0c56e98b924fb2b69c5172c89039607580e508fd59160fb85e0ac3f190432384450ccd57de141828b0479579e37d961ea45b471486d833d2459576e1b59598ab5306e4a7155998746585c38c95a90e2d0e161c292f72b3156a6b6995a2a98f07142e6537fabce5a9a9bdd6451ad14a4e1a48716960b163ca01856e95ef0b8c997825504360cda574c2e31c6929661f98581093d222608280308fef0d541ac81c12cca40f40a6478787460f4a371c58d2356161a20ec889025a2ba4346869b0f0e12dc3718ab1014629642cb85a1160a2bdc299840f083a1634ad48103234d1b8e3c383f915d21a6c545868d162657dc587827325261b8c58b8fe70fee2c541b58ac52bb658d2371d5511fce4dec37187fd0d3e4b6438b839106ed4a4e574869b15161a3458982730f0e0fe43fb8b152bee2c3c7f3937b0ffa201434f92d90f2e1c5c1c8837706320c6c19b8a9d044a222409694c7158a4a4c13682732b0e2ac23c3d5f7161e1e1c58b8ae90d362a2c3468b130bce4dfc244478795d21a6c545868d16261fdc58a95f7161e1c24386865314ea2b5c11482ef296220143ff8787104209acb74845f24260dac18756e98fee1b2458a56e18c621c52574cae92dc2167c57b569b8de2191c993969aadc35b8429981252dd15bbe13f838cadd329642cb8b04adc32224096854d2dc2102c20b96610232469ab70c7f72bee5b8433396e8add71a7c36256e995d21fdc58a8ad709e2146494456e78d6a18fab70c54d009e57dc2a69325084a0fac198870ca77700649dd569b85c60d3c12a4b01808e029a3fbd5f7161e22240968b010bf217ec3fb869315d2100c57b8119024e00c23fbcb010bee2c4cafb8b0f1fce1fdc41e93050e0e2c5ab1fc2e3069238d29bfc22914e92c065809305162d2c06afb8b0f0d261a245748b1326fe1a24589869515161ab4afb8b0f0ca218fc2228b010dea276453a537f95ae0ffc9bf55f78d2e5a6c57496e12bee0dc418e95d10b2a167c582853315ed57deb7095f70d322a2cb4d8b170d222c54b1f85ef06be2a7494c883d0e5a1b1c34f86410e2e0b741e483a30d164794558827316255b86afb86992d362c5c09688890d222c54b1f85ef241a0c3ca638a9d253220f439686c70d3e1904b68d36f265a5aee1908336ad3757ec5748691162a2b5c278963f2d364f0458b569bac7e2ba43488b1515ae13c428c95f724461c2c1b596538d320c3ab1fc691162a29d41778699151557de3488b150c9a192c53a95f7162d581e20d854cabef2b5c34c86971516581c57455b7ad76))))) (q (q (q (ReplayFast.packedGroup 6 0x5f560ba87a8afa70e4c9ed8744afa35efca5687448f530e4c3d497bea6b70f941a3844e85ff13cc3644097812e4d6c17f539d81da4e723b7c0150edd52a62db871929525f3e0db9770829316e40a457cd973e165c74157cbace21fe2be4c06308fe25baba2d2b12cfa15aaa5cd74505c64e428a0d1250d864502068c0d1297101f60c881a501a601f20d6c1ad03564372be3c1dd03fa176ab93c0f12e4d18a63798628af8b16745bd57c38b36168c5f657c1862a0af2bdfc39306f15ef608792ff03095c06b8085a10b322e525c0c1d503962e02bddc5390b824d14a018568af7317049a297b78e3206f4bb8550baa163a245f581cb16255ed65288b8b03aa2ea2bd9c67f0b0d1aae35596f8af631bbcb9a43478b920d1abb7c6b528e53dfe2fb8f7eae8303d4ba0573382025dba268c4d12e655c0e2479702abb74e1caed53e183724f826cdc4c91b3559b6015966c82cf180c0b35195899646527f6c5f71fd901b6068806caec7067cbb141b3833206ca0ddc531141906360dd818c897703ac25d47ef80521fbab02c31d2c095196a328666accb0ca4b3257af8dea54d27f1c0571fc559b600b966cac43173cb1055938be6564aa9dc5c72a754c660269318ae7f0e0c0819680ae475c8cb9f925aa57b403495e9242af5b4104bbb9328aa17542c0e681d51735542ea858ac8af570e4cbd05753826a5d4abd4c1ef07b15e9e37d8928af4b17149f653ab89024eac23f57a384a2088abd0c31b13d9513ea278a26a9d3562419283ad29d15e7e333842e924f11644935485a90a0f62bced44507761e52ba0c4dd27295cfeba09272ac7f14cca31c04d277146a62d88714a0c3077428e85d8a013418480450b7823e5012852c0cd0b8a1adc2c5858710861baca7194f30e3a514c3435055a0aa03342e386e6a0ab17149ec45c38b8659a27bfc6b50d0e1a3c9534d0d8bee17ec14a4d0bab92176a682c56b020235a266cd3572df23dfca224815848a04d41a24067a05a019a282c35706b20cfe171850480cf1c2419f8cc30e1a0db481a8a831812193c686824500ce3414aec813521763f24860826528224342033c33f0caa342c3278d0d1986019c60482451a06205400c802f084e33647e3d78104b63bc6171871699b31a4c68084032395205619f864f0e1a0db4198891b1232096440a8115024600c4a7d83f11ad12056386833f198630243278d0d048a0db4541836b19d62d3c0e5914b19b2080219fcfc7067e40b440a4cd9a7be1c249c0883128c616dc29d8ef0902b344440a8c0902aa40d41dc830f0e1a0cc417b90a519b240048cc826123760b74a1a838d270258fc4b2853920aa4552852c2f719860e4c1df87bb0e5a5cfc3634815909620547e3502d86c64fa240ac15519d63414688931d1986552409a8c09061e20527e3d4371505245e27596c880cf019c19fc84b19d5019e09283b902422d3c08c81271236246498e870d0662302481a979d1a220c3c03385312b1e567c38482d38c2e1982033ca8303960bdc1e387bb0e5a1ee43d28cc3122e3414aa48135216e3f1c852826100ce4cc42d1833f0e9a1b1c81682d3073646a2bcec331024a2d3c09386910d265e74b0a9444af3b165c683579b85ee4832bccc3a729395e5ea4c8718adbf563c02796deae7f1a7cb9f8714acf30c74b3c5795a3824fa2bc9c59d16a55e460e8874caf1f0564018578d863620b2bc5c5c10a722862411c8230ff6579a0afc05700aa057abc4d377187d5e1e97e83d6af0b055c7df41d782ae069c0eb5783ad9e462c35857818c66547abbfc5bb2efb1aec38a547d8ad2159c0a3947ca9330f541e994bf0e2d443e031910ea8df133ca37538592c6437a073c0e7293231ea04ac0d7006602549c24fe9806600e401d8fe8aef70fc42265779803200ac094577785c64f3aa98c0b72a615266a4c80e707fa31a2bbac123022a458a92ec04f2785039e92e9498814b039c052577386d20cdabb8d3530e315dbeaec81652702462c0a5576d808e0682bb5c0b7076d5da605880bb04055d9e13995b2a9f7041ca7d576589b215b2ab9c66f0f5e0ddaa8ec31d2d5255ca8b4c103030d414e82984ab22d145be023951ca09f45bc255904e8367040c0d98186aec7039c050c047014145261f88450a28b150429f92aca28708048ad4fdd81960b6c16a94728b6716ccb344fdb805e1a341494fd99fb23f6c7ee826122913f6e132825f1fb53f668a28fd904c6450aa36c03b01a60644a368176ae4b1a54b9257618056005c11e575f808601e251aca350c0d5d763f8861eaeb713cc36257598726072c2bf44198bde193420c5757809a4722baac1cb08c92f562d08bd4aea71c1c0ad8765107d5d461148488ae9f0d849f45323863a0d84991574d888a4402ba5c069201d527618e91c906be0f4c1ea8355009a5272ba4c1f70bbd0f0e17983c32c261b1aba3c1c708c959362d08ba6a327167c78850678b96593282dd19320de416c14c9066a6fb0c949be57458dde0d5aba1c0c704ad5d06b91845f20315cfe2db85c11a121644683573d8d2a4cfab69d7172da60332b9dc0f725715ce640d915aac0f14c4b0357318d421b12b7fd6ff0b4216747a955c58d1a1a6c05155bbab8a56ec7a9548d8dda0d528acc6a10bda45629cac2e72919466e2be9394a327464c8f2829d2335464e14f829b2325) (q (ReplayFast.packedGroup 6 0x115c108810d07bf4cbc38b410d823618840aa83390de243ac245875b021a06ae1f1933724bd04360869131225a0f7c0d5448b81124a8c819916883571324892911d226244b436180e3091504362648057010206ac07d810d0ea21f6e07091528faf010c14d877b8c9a0ac49d0475b8f961f243ae87e12696366c892413b80860a6c238864d0666421408d8113274218bca2c847502aa05a403e933b08ae0174158813a89a741fc92c443ba25e448c8249415226d04ee31082110d1e04ec04490330ef6061a09dd287227206ac02b808101f610ec8fa925922d61bc452c926b099e51bc3eb87db0eb61d5409d80df06724cb490b443b89a649848fd86f107ba296421c927f0f8e1f54a37413d887604f2238c2112ce61a7c38b446b81c2455214dd08500fa04ac108903908d6421403e812b04224cec3ab825300860a6c9d0811b022605b4038816900ba0eb41da90eb030a11c40439241225648d48ae90790d36064425588b488e3458c01880cd087e4a82235c043210a0844089805d04aa02f417291632bfa00c214dc21121be4cec348821104724ffc842816d02d20f6408d869723ce1a2c038807d02561d5c89e882908d64c4404493872fe611c444e829b13122424176892a85371b0c14d9132913b455c8378191224d11c645088cb119e22744538471116944f6348869708ee52f426e96e4a10b0cd4b178043268e02dca4980cf017202c43f593b525c201f4095933b08ae0844032805d227a5164326862f0c6643ec9d0833306ae40ccb4d888907e60f6c3f79085075a5902842c2970c6618842e682b120c64af4905917924f24a3c93286c3210945e60d8924d24720b1c02d5173a432484c912921d24424494251919aa27b010c9a380f126765fdc23b5085a66e1f1c3e487410fc24fe4a309084a0ff015c90b907f24d645ac16384cf034e5052899c6c322f143ee2b587f90dde422a829d05322e543ce89d8d5f85da0bdc6af5063810601fc0429062a1df035c0709050a1cb0bdc1798b2aa15f0f7402d508babe256da04cc0572116154c943913d251e0264912508ba4e644cc93e921901330204086407d8132058c04c821100fa40e6a0696730ead016e02d84d326c901f68728211267643cc04c804300ba046c0b4807d08d610fca028089010e02342608111207242bc845909c80fb52f431f93a10112022c043808d1efa0a5c87d9039215e43bc864807d2139439699d90f3270a0264038804300ba18f41728477291e13743ab816921ca1a5cb72d6e50a3d43963ab863d08ee0b949d090e5074e537a872c47709ba43941da80cca1cb0a5c044808b010e023484e90e521a640e487490ef21921c4c0d7805b09960b04a0a573face65aa6b2c8716a70b010c9aec6910d2a4e82879d35d042243ccb39940d01321d5e18e8756a6bb058c04c53518a563982879c043013211d432693a102d204842f0811b21e31a6ca9250eb811a1c9485b50df84aa4cbcaf050338de240be2a0853f00610d4e92686c32415026604c962f06a6010c9a380b7292602c4108805d02025e3cbfa472587e65aa204cd02f00864d1c05b949301e24cec392809926a21c5a817c09926a2010c9a380b729261d0e31987168223258c9c287432065026604c962f063a58bc0219347016e524c058805d06ae044408191628223010c9a3962f016a02c410886f10222222429f973f2b0e4caa04cc043268e02dca4980f12676026431987258c7a11da04cd7f72c5e010c9a380b72926188407880cf276a4cec22b805d297a4e8414b831d0e4a0f6cb5487ef07e6063c817809912c64e143a1c4af21d5026604c90f109861d0c3e4843921cd1c960219347016e524c07880cf017202c49da92e126ba0844444862f0bee439487990d3207242bc84e90fb21d2437c01d81a509920b1c39250df8942258c24c90df095e40cabfbc043268e02dca4980b1042218ec21f8888a67711ccb434bb5a6722ed231fc2110c7e17e485b5271810602148fc44c3898a13242619270a27732fc60e82f318b9422e0c888b48537021c04580890536422c99d913aafeb058c08087eb02995fce19a924ea6230c7498885ef07e22222039c0ef00e60d5abf8d4df01964e3abe1c70d260a563c298812106c64f94682572b8bc206e42ec555d8a964b1aa60ca310a225302a1ec719287a176a254c7ff10263f9c2548fbca667166caae53099c962ec40e88edc841f083c1648278a20f055c9994fcda00a1b0c8114fc1a6123f340d38fc0a13f441c85881a5213d441e0d581a7220d3c7ebe18bc30b3a3c7aa5ec64d26215166236972b0c6a00bca2c80b704ad505ea0b93f88703022ca5e410f837a0e04087533381b6015416384d326650a2622e8288afdf02d40648520a72b0f4c1ec81f5272950b6990942d2b655f2ebe592c4afdb015c02c90c2afd75c6403b488980ba010444457e981ce48d2bf3c5a30b3e2e8abf2cea90b462eaaa91c65d24953fe69278ff92389488ea9185a10b3e2f128fec09120710436264810c853747f4845829b24454d0e0e081b507aa4d0abf1c717297e1c62bf0c6f1020e517abefc31d0de2152c9e1538f81ee148250fd195271e287abeec3d32db20f62a4ccfd5074e0d7ca4c4a3585da08a451a57db8dda19027e9c5e51fa55f662d8871885030a0411157d7aef6191a8c3c813230d) (ReplayFast.packedGroup 6 0x25bc0058987057e0f76981898a857f23744b7800b130e04dc4bf9321106e1ffc15f865712f652d434a8912857f25bc0058987057e04b402e97c90a120fca15fc96f0016261c09b897f00ba1444be4865712f6179415f898b0de6018c23c83f913e1002e46e83dd01861b0405983150016018402e900287bb0f742d889770b2625cc092859711510f7621580c5018204b42e6859b12e225bca2383dc885723144bb94750b6e164409642c78b6e51d2005c96f0016262c46e82c72bf625ea163c2c712fe17942d3800b131651d44ba87150d3e1c641c8836306da24bc43a81352bce091439842c792de002c992898a8017169c163897f069e260c215800a869f018c03082eb8bee1832005c2c712fe25bc005864d12f623742d385e7069e018402f805d0dea1c0ca59826504be0bac2a98fc480170b1c4bf85a700c6018402f805d0c8a4404321869f12f6178c00589750dea597438194b304ca2372163c5a7058e10ae34f8714880f188c87343f38b3625c2163c5a7058e0d3ea3a8974858f188416386f30e0220f439685a707e60d3c09643f38d82030c06286bf0b4e5d6c2d4897112ee286429983dd8b3225ca163c5a700c6017c2b6897500c6017c163434f8de61c0441e872d0d8a13ac2ec42cd80c2017c1b8831d06b90b1e93e855321f10b061328ff4857f25bc288805d0cb65f2215ac1ef2c850abe377902f05160e32151c3a32b62566214dc6f50dee24f209dc13b204623d493b41b18d76191a0d5cca30b2a320a0b6c6ed0dde190c1519182827f199c321413d85be5ec209dc7532d6a406a095c59b1ac10436b13881f0d8d037e082854b2631034e9ad856a815b0ed48c540a9af065b3c38b4099872624a4a539320810b3f9c2158f9a80e7532415e400d8cd6481a004c7972d4d001e0218211000e01dcbf5975f001202c402e831d07e242da004c2110086001cbf58077016e524c00686330c720024039407d8d1657da039c04300ee0174058831d20665d7c3ab87130de214dcb7396252fc2010c03b80f1273a00fc26085df1e7d01c6933927b08b24a2202dc2f718c1015e8b990d0801b001cbaf800d02da48e2006c043000e01dc05b949300ba5d7c05882112fd618fc3178057001a01940b692bc80af186cbef400d800e5d7c01f800d02da41da006c00700865d7c03b80b729261884006816d2465003699b800d0f8e180c3a093a1052e4fe2006c4af007611641ee93370f82101a004c00702c65d7a003c0430422017422b933b00fa04ac842815500e205b414d847528b2001c15f9493291e188432686510c5e18cc19c93a102360ccc3ab800d00b6002404382b5055e479c40684a10e4a02b405480570356486416091f680af1f2c3e4875d0fc24d2c8a084f8801301740218211210a05b414d9459000e0afca49948f0c5e18cc326811b066601f4095875700b6115c0aa807108ea194400693a1052e0ce4310933b0012015c93e9269211e505c0d54057859a0b1c02b934b0ec21f3c0d592190ef247da02dc48b2d35015e89287792241003694582cd058e47ec3bc92208013421400382bf2926523c108805d21d5001e8428007265e0844b39829b0ca20024960960e80130024842821100860a6c00396730c9a046c0898121274218cc317816d0c424cbc19c834f08ea05a400685a728b201f4095856d0362055499d845700ba5a6c1f9848b00e620341ed805723ce128404c813f0eb21d843ea87cf09a20214935847124b251bc8fa40578c66188419c81b102aa115c831805702760214877805a80af133432693a1052e18840d8815500ae115c238843b09a603ec2a9813c80e700a42c5854280130844021829b000e1decb394007a10a01f409580070eae0b72003c29b001a169c00386330e39001e842829b28b201f400681b108ea05b40aa816908ae08447f7940d04ae596419c80c7001201cc26380850aa6001c071846a810b021407187da810b131c0d880570eb644d48929103223a1b0c04184fa80e705549239209246e13540d88553000e037c8ba400da10a01f4108800d281a59cc0424009823601ca003d3550012001a042c12b0ead01cea1a9448801b0a6c842816d0086084402e862f0226046c19986f1001a0224245903305ba4cbc1c3818a801b01cc250810d08ae4cec03e8169210a055414d847528b21884317821102360ccc8f380d30992130c0d3858101c2003419c90de801b015c3ad807f0eaa1d443e7800d087244c4253904480ff01fc04290468eb702049b1458184220a6c199862f07e5130e261904d07e7023437883f31111130e25384a32095034e25080d322ca45dc37883df209d034e84481a701a6498403f84a1095642bc93a926b07c71bc41efc58109c259f2086c07309420a6c23a908526760434319811b23ce4a2c93484af211d0436842816d04220f8a039c29b08ea42140b6821100e60f7c08684712cb2491a238c63325150f7e14d978107bd0436039810d05365164842816d02d201f4021821100ba04ec1f1d659249904ee19c81550256115c10886210c5e18cc08d83330de243ac24584c3213e48a40719285010a015c3aa87510f9e03ec1f19134821b0a6c842949b265a0b5c32892c124d901ce14d9459210a05b40b4807d2676010c02e84710ca218bc199813b0fae0434996960f074e01ca086c3330d3e))) (q (ReplayFast.packedGroup 6 0x1ffc47f8478810b596c472855511f2196c483868f1206018c02e86a10952208436284eb08f20fe425280848aab134c00084fb11c2196448544fb89a61c2448544d380da21842aa89dd0de6241c38088410f7a16a427d84d311f116a6005805f00ba0bcc4b288108aab134c000855511c2018c02e847d0cae23e22aac4d32cb623e432b841511d2151426183050d265ac2182c06300ba0c12269c4d30aa915e62bc94188aab5004031805d2cb6241c23c85110a1204b42cd88e4880f018c030805f080e4302269c00111c24c8441b87ff0bca18141fc86c10c061bfc310806300ba197c23e426580c20174132825f1fe9081e32f87e6826f018c02e86570609035e37980d680db06641b08199000204dc036836d136101b606180b31fee000409b88e100da24cc005820729fe0bb426986f70016018402f8701237a434c420833d29ad134e00088e1001653fc37b86ff0e0221043de95c307224ca4238c6910cc5081e34a806c81af1a84a59406d824204dc00089ad12661bdc00586ff02aa030c059806100ba238418a929905ee20dc41e88410f261e1439687bd01ae01b43f38665040e1a7ca59420780c60184a7640d7800226b447086f70dfe018c030805d0046004c2138667242a486c8de90052bf21314122878080db002c17b8001109a014c112823904d653fc15395e5252e570c06b806d07361ce43a74137826e080e19a8198839f520451241378406081c08d813708e20664000800b018602cc030805d00a6155425083150242213c4f388b711d2134c17b8fd925321bdca5981d1039e2104afc84c90f7a13dc1df87e307321e7a2c0c00b120e211446a457f87f251122aac11b026e048445b85a31369134e1b689ea840f002c08d8137024222dc23884d313d61bdc030805d11d21554096820703a23f6417494f889f71a6446a448b8a3e58da09bc11b091611c494c88410f7a13ec09b89dd0016018402f91bb21a20cf41df44fb826e002c2d0889b05ee2332245c13708e20664245836d09f6030c059806112160c5486a44fb9486002c17b890a89170664245836d1475122e27d8653091513ee2a2806300ba11fc2618507221256e209bc4fb0b4204da2aac6930afd13ee2aa84710b02002c03085a90a221424096820711ca074427d45a98a8a1a4c27c45818aaa1a4c4594137826e231a2bfc51109f11556250854509f2144426144fb848a452a27cc06300ba11fc32b963688e311c408d88a3099a141c26ac5a31269134e1b68198898716640964471825a04840f6420382d606620f6c599127106660f6806300ba080c0cc847110fa130c2698479288a141c441859510f1134e386820308e2225c0f6819910fa10cc44086f507f2105444584d19402223c1a795511121130e2388203033221f4092820308e204b42ce885a88e3017402f8171098604840cc910b127211c40e389e3001513362ec85b10b2e24fa261c1990e1a04844f5419984061c340cc88970236122e2d088d08333080c0f6800b0b32122c0cc812d098617742758511112a580c43044c38b62164c44141998406122c2cc812d0016030405981c703fa066442a82c711010666030805f07220d6c436839310e20664341448b8b3204b4005806100be01740b8811b038e442c245885521b2470c19e85a11145122e08d805d00be05c424583910e320e4400580c3016643fc49e839312ba5024341448b8016071c1e087b910721c042bf829b0b6e2532235c52b0ab110e618f95448407080c15f43dd87264022101c20302aa1c3406080b3040a07f40cc83dd13d610e44ff96a50b26283a21cc70d07ba209c09a910b12a90f7606080b302aa07f40cc81c70016030c1ee86f708721c04235883f10820c7c96a8389071a1d943de8391056250cc0ad83c50d1204d4849446b8dee1c0441f876502b604d4a82895c887303040598155058e08121eec0c10166055410282c7038e080c005910b053624e438088410f7a167c49a869b0d26243c40889508407055406080b3057e04940fe41ed83da080a15fc05f00ba5ce2101c05f00ba11aa0f6c3dd0e1a540c00580c1016607b40fe8125038e0004a66820312664a6442087bd057e53fc40889ad0b3e1a4c4c742bf8d321a6c15f420380c2017c1ad839108c907b609094cd040607b42d088ac84070304059811b04050f76885800100be017421c89a507ba11ae0b8973910ed0f763869503000224cc00581c700be1bdc03083dd0e0243648e18841067a4f521eec2e9000223841ee82ed0472246221cc0010c0610e4a668433132e24cc413813508d511c602f843b21b111ae0908876887748ac030833d238510e601180130a8a109c919442b9136168447443dd80c20174b3342bf938215544c9400b92de0f744bf843913161bcc15f842b0cbe261c46e80c301660c54005806300c201747f2823912260bbc90291b70c4652ca21cc00b0e190f761ee842b857e002c06180b300c2017446e83152cad0f761ee800b0ca619344c5897b221624bc37b87030bce0d3c4c143f380c201747f243dd857e002c06180b300c20174112897911b90afe15f897f026e25ba15fc2bf07ba002c06180c125aa4fa41db8716857f08944b783f30cae25eca9982be87e7002c1ee806300c23fe21eec3dd125e002c88543dd8016018446e86cb10fd0afe1ee896e8017) (q (ReplayFast.packedGroup 6 0x63c04f819912a2255448782ef03a624d4048906c854b018402e801300423f94b2b86190479074e487868d0d2e252cb148946839f0d7c0054199801606641b48199039e0b1c44a889711024a6437b8837107a20d439687a1054a16c4441852b05f21a7c1b2888f0e2e002c1c883a303a50d96005806300c2191c38b85e307465e3443842f98dee1654a59887905de1a6c43342a5912a1c5434f800b0e320f2ca7785de83a724a443841cf854a073c0cc806300ba0b3413285d708fe11e41fc8617058e27fc4f99299254a074a132c06100be017419a8fd912ca099450d42cd8016017c02e83cf0792471c19a83651f920cf480942a58332002c030805f00ba0a920e7c1cf0331076e02f805d03b63f220e7d47500165bc4030805f00ba073c152c1351f92430419a8364839f176445d85070b4626e20ccc1cf033204dc44a9299107a1cb4101800b0bc213aca4242038016018402f805d2cee43641e6843a8333073c09b800b018602cc031806100be017400f80132e7206640f9812908664a6441b883d0ffe1cb410184150d3211f418886191fc9080e4fd806300c201744f981d307f2153423c847d0dd613acb75946483a73f9c4f789f90d1e24820e7c1370016017c02e801f0026225cb9c81f30252457c0ccc135104d04de005805f00ba07e40b841339792002a036c31f1e25014e349869109f21b5cadc400b83320cd40298199018601740368feb04ca002c800406d80da014c0cc80c304c6073c005d35f001501b60998053018601848e39189204209948dd400b801604dc51889dc8017002c099812d03aa030403680b3040a014c02e81d2826f04cc029806d00020304059805d026e08148c281d39fc2471c1018261228d04de09b80c303a64e0c81085e083a7014c02e82a503a60004005900105ee1a544d642a583320a9419a81ce854b014c0cc806104ca098c98a41db80c2017c0ed90d083a7014c005819929fe0bb405980c3061a017419a9001039f014c030919904c246ea09bc0530332030c059806100ba04dc18683350fcd04de34a806100ba014c06180b3062a080c3f3413380a601b400580c5018602cc030805d0046004c010813311163fdc09b87e7044a08f415886950d1e1a6c44a889109320bdcb1d921f0cd6479209bc13700da04cc445887700a6002c32d8653112a223c17b81cf10ce58d4a5a41cf8016014c0368877026e196c44a82f70ca6223c06180b31fee04cc445806100ba250c34788910d4258ec8df8261200d04de0cc805300da0dc418e88970016018402f835d072204dc44086f50e0221043de95c3077e219c17b8695112904de03688c5110610cc2c9887c826701b409b8133025a23142c88882826f01b443b81372bf6225a09bc06d1102002c0cc887700a6018402f805d0dfe1c141b88841063a1ef41ae8391077e570c17482f710ce225411c86570fcd04ce005805300da066443b8137112a0bdc06180b3062a018402f805d2bf6225c1b88331066a1f9c1ae864d0722223c9b883be825f1a84af24085a6921cd450b4053800223840cc8001010a12a40e98907025e01b4031806100be23f409981cf059a014c15288ed28ea1fe43899464854b12a40e981990002021448388fd039e014c275806d02660b341c8858108de018c0308705107a1cb4362869f0c8e1bac34d854d11ca0a6e2cf88e8839f242c099c65311c1014e0cc8001010a074c097806d00c6018402f86ff00a604cc47694750ff2191c38982cc82670004031805d134e27d423c83f900c6017c219856b13c2149409c412f91fa19344704053800223841dd829b00c6017423c83f900a6038e1a7890280a71bd4380883d0e5a20dc3ff808500da0004031806100be017444782a5144a073c30286c70d8a17ac2f480e300a640647fa8fc9098a04cc428405380c6017c029803526ea0be439a812f0f8a202c87343bb85361bfc34f81d30952018c030865f1b9e240a14dc6f52cb60936031805d08f20fe4aa888f883a712a4042806d0002018c030805f00ba134c322869f069e442432187f903a60a6c23f8877135a265c4d489a50dea520c87b91d7204e52cc09a80db04990a6e0e9806300be018426984a90c861fe42f186eb069e4424322869f00020174275829b09960eec27d899713f227cc23e86c507f258c441044fb89d651c21ddc06d000203040598023002600844d689fb147a0eec382899f106e08140fe88130a0e59ac33689cb090e282a265c29b25190eee0e3806d001622540ea85db02590a6e275806300c2134c322871309a612a40e9890700c6017c03086430ff24f441ae829b0c8a1a7ca1441d380c6017c03084d3010a190c3fc834f22121c2432293d100da0664000800b016601744d8889710b227fc23e847f0776142427d93e10e26471c1ae8955066a04d485d90dd21da439c855820b07360e6426581d3102d13ee384806d112e0304059805f00ba43d427d9025040a2582284c70900da225c00580c10166169c27d8a13025913ee384805d00c600044d8847f00da030428395b9024a5f1a269c08511f912a6042800100c601742549181134e11fc1828509025a166c4e244a991fa1944b2d408589f6134c485965b0aaa196c47c85e50952235434d80848953241c06180b3062a01b4430800b00c6017c02e93f50b5225943a687b709d6) (ReplayFast.packedGroup 6 0xd962c9964c859b0c6419b42bf859a212c16682bf1d7a39040fb8deb0d36340c1798d030d1a3aec1398733263a35fa182d3a12cf50afe16681f7057e1a6c2c98ed31c8a341c179931d1b06435c3468ed0859b07dc18283651d6a37ac75f8eb90d36340c16683910b22165c75b8ba30d1a3aec13983ba859b26541528d7f059a1a3475d42cd8636179c139957306ee164434f87ad1d6e20c4166852b1d650d961b285931da90eee9b6968d0cce47fa1b2c1f7060a0d942c9899b054a360c34d8d070d1a3b447c58c64873b16eca5d43658b263b32182c1f7060a0d6e6f58ebd1d7239043468ebb0d36340c139962b04523182182c1f7060a164c7668ed51da2179c34d8d072ea231921a7c2f718d10c1634681f6801352d411482ed0012201217cc22520590b3618d86f710010b1e000979707565b543d897a8857f164c6f642a58002526214dc0010e2a5dfc38c869f05ce53bc4fb42778d3e20c2132c02b2c450936b738fed25623dfa121d67d07be4f62101c5b7287a20c20fbc1f71d4a164c75041f78b2a167c75a41ed800206045038123055d07ae75f947b1dc50666378815b80024a0209bc5330b620774a6a854d0f2a1764bce84b10d121472099c0010b622814a1e91a8826307dcb64412d8d721c5a071c0e31021042e00095da81c71eec39695e4818b17042b440c380025314503827f205d030638c871507221a7c1bb86e50cdd02ce35a871480c3392c3498e3e80bf16c456b405d881e153201cc039053a0834049874704ed014e1e69020804700040919662803f0944320401d82020532005c10b02990006005800106d61c3400040138bca4c8441b87ff2f1a151ca15400180a600044858861002604b409988d9253220fc3b2805d222616640ad88e9039a049444d40138046014c000886112160074005806100be004c474801f038e0f3c1e6835b11b210ccba988ec803f0004485801d05d228c42f0890709d64f02009c00b0002014c00f80130a8a04a40f9859311e2018e2d885da80a70004029812d00c604748f6406380020484215405d858e10cc00081ec80430da445c401d8002596c00e800112160084060812d018a02cc031805d08fa0fe42cc88e9082a104c47c851f1402460447e40c188de04b40f694450b2223c200ec0011216002c01084eb01c6008c288850708de014c48388e510c200741af81990e0220f439686c505361a7c000806300c2153421986eb2226191c20388fc803b002c06180c100c2017c02e801d07b2206c2eb813117b2153447693912ea62362071d65b01c60b1c47640e380a6141c472806300ba11f41fc82650a9e002c39496f106be169c46c9113024a1bf4474402180c60174011847f0046000401088f900c6017430b847880430004011813703d6002c00980210c06090c071868d12061a6c11e91c903320932071c00b11ca080c152835f0332554407142a580161ca4132c5a31135090e00088fd1402080e031805d1b6907ae02e8063004611e40968137000207ac8f641ed898623a20f5c3f9082a23e421988ed0dea1c14aa8883712061ffca15834f11f9066637b88d8826f000448541318016007c0098729139a04a2011d65b0003008ca818001004604cc49986f7018a02cc030805d02621a5434c868f0d3607acb9e89a50cce26a44c795510bce1c0c11287e722320ae425184af210d04c60008023026624cc37b806300c253fc09889ad25320bbc41e94b310061a7c09b868b1352589ca7689a6826f030c05983110046018402e8013004208f433387e6826300043488689134a3e2c4d4405380160da409b402380a606640968023024a07b2011c0230406442c029812103320304059805f00ba0fe412181312e71090e445889710da1bdc26842038d22008c34c80c30166018402e831107e61864b2b41eda88a22fa011c05303320314059806300ba080c01184150d2e24da088c1350221008e0f682030cbe014c219800b033204b406280c10046007c092834f04861734a23853309320cc4b4294b72835090e00580c1003e538c0c291af117d080e0f680530332008c01086570ca21a2436586010866031406087150b9a14cc19886f083db014c0cc80c50166018c030805d08fa11fc20a84130a3e07b436d87e683db004c01081db8d2a08f2029c0b3033203040ed81ed03fe002c1b4819901660314030805d0026008410180532cae186411e86950485014e06180b3056e014c1884203833202cc00580c500c201741f9919f04061a6418482438d36122a101c0c301661cea0f6c1db003e004c094800b00be01741b4817083d70314011868f0d3612620edc00b03da07ac0cc812d04060f3c2cc81db026624e20edc12d10fa090c4e8813503b5090e462859113a9080e00590fd0986080c49c41ed8236066409681ed0b3221f20f6c199057e04cc0f682cd04c907b60f6812c83a71a2405141cf8636090c1ce83408333066434a81990a22018c02e80230026008434986890d2208f418286510db218041f9963708f20cc42a586f08333002c0cc835f221606660cc81cf1146002cb7885b1127e164c0928938839f073c0cc81d30d3613520e7c1cf054a074c030805d056e59da152c137031e0664030805d003e004c8cf93e9066e04a4377854d08de13320e9c0c301660c44152800b06be030c05983110026)))) (q (q (ReplayFast.packedGroup 6 0x794154890509aa3ada0f2c2a900be004c44a88972b9e57140f248978746008244ac2a91d660aa4568801300be0e8cad88667054a1a0c6bf81352d0643da430c30b10c11b56445889107461a0c8b481e90b7a0f5c2ef86d50e3522464ef888e81535ba4054488f8d125bca430c73b0d62591a3c3c3a3219e538a1b2c3a32b620da442642a986ca004c44795c503ed07961d195b1063e01b434183692ee61e1cad182a9009a084c16a81e503ea044c0d98031051e1254430488f86ca5aba3a6c1fb0bc10d96009805f11160e8c03686830e9a0d92445c5b129c51d360f996f12236178416a874c89ab5abcae284d48cdb17941b3c0911469017e009805f06ce3ae4349866d2fce3a82157ced70b223b32000c001055d037e00080de870300041c04883800243ea440c0012da921fe000903290fb000481742a380020a8a43cc001287921de000908a90eb00049ca487180024c62436c0012fc5219e00097dc90c30004852485b80025d0242cc001216d2156000944e909f000482a484d80025e5a421c0012eb920e6000914490530004a7d4827800227da40fc00122c5206e000959e902f0004bba480d800251f2405c0012a39201e000978690030004b6940a9800202a23f8c00128bd10de00084368fdf00048f747e380021fc23f0c00127191b9e00086e68fb7000498f47b180021ec23ebc0012d9d1f5600096d88f9f0004a0246b180021ac23e5c001297d0e2e000838a8f93000493747c7800258123e2c0012d411f0600092108f5b0004b3c439f80020e7a3cfc00111911e5e00096608f170004b0d47818002597a3bdc0012c811de600094fc8edb0004ae047678002469a206c00108191d8600087ee8ebb0004a45475b800251a23acc00128f11d56000941c8ea700044e347518002509a3a7c00127951d3600093a28e8f00049cc473b80024bf239ac00110191cc600092ac8dfb000495740cd80020332372c001253d00c600080308a6f000429b46c980024a6a215c001085510ee1d693de86cf017c009869306ce10ec336c6950d12059a215c5b727be20c41d886b10a2e5d221f9c001063e5ba42db93df2b560ec485e974928f10d9e02f86930855017e02f83671d6e13540098eb72b8a166c750436780be3ae4720836717463af42cb85a31d6a3a8434691a90d363aec34f83f31a050d9e02f8eb900261554750859502663ad2061c2b12b0e0dc202fc0c300be16845c5405f802639242aa805e8187030c1b381f68caf0c7c2fec3b1215a1c621b3c0c306ce16845d8436781860d9c2fe869b0d1a16841b2970d175e46a434f8b0d1665080e00082028bfb030c21d450985ee07b60e583c68187004c06181ec85c317f4af841edab8a5aba061c01305c21554061869d0a124e1c2d881ec8187004c9c385550246030c284463fab1204241ab46238cce0804bda917c8c1b20c42db93f309ba41822f5c811252e16ce0e389168b5316c450c458180024c3a2aac69b0d1a059a284c5930b3e3a921b3c5a117550b86009859f1d52164c76685b12a760604974947f29861c54377869b05c20d9a061c5b10185052ea8984990ade00b40a544fb8b3a3ada27ccee50d2a52d468744d38b621624ae3858a8963167476b401380261a4c258443b8b42167c5d0435b80021c641da88c8818314e49ef85b31065004e009884b01820d6c258443389d64a5a1f9cb0d18c10306009884b018107de2d085991751030621980c1086607dc2cc8e4683ef07dc258843308760fcc34d85991a123b0cbc596f91db61a7c5868c6687e70fcc00984b108661a6c269870c89ef179437c878a89a7166468482f3099a0e4c1b18d84899b0efc3dc87a506da0d8c56b97a11b090d2e1a5950e8997210c2c5448b80020324acb89f680bf167c71f401383ee004c75f81330b323b7a009c1f700263af4245805f00263af425881f7018200044d784cc80bf004c75e81f700be122e2d880c080bf0fcc0098ebd03ee12c4245805f0183166476e405f8002392c4d7805f0996363202fc117253220dc3d597bf02e6162434685251dd6016e2f3978c80270004258848b07e607dc219805b0026170402f8995018252646bf40c18d361a346818e431d75017e000859913463b0c29386f500be52646c2405f8e0220dcbc685e70d1a3b6a009cfd5002635fc37b8701106e1eac409869b0d1a340c75d82730181004e2cc8d850dee004c3808ed9106e02cc76d85e72aa2151cbc6405b886607dc25883f309a6170402f8e411d6e3acc37a805b09ab16745d1405f8b82169c25085a10b322ea47238ec30a4e1bd438088350fda155c38088410f7a20f439689a1133a134408d86c900be131497684f729f20efc3f183950f3d134e21981f709a60fca02dc11b15a2075402d94f889a7134c7208eb70e320e444b48ad10b3a046c5d144d389a61bcc37a87150e321a7c1c885991db23b0c0598539100e3b6a269c7010b3220f4723872d0e2a1a7c36384d185ee319a266ca2d099a13fc37344cd8b621762265d1a90e320e4417383b52c365d1cb6444c386365efc1c994ab0fa20f0407d819302ee1d9c2d244b188665aba254c0012efe1b9a245ceb9086610ee2cc8ed6886704cc0fb442b8b3e3aa21f9cdeb03ee04cc1f94407838e5b221f9c5991bdd0eee14a876d05be1c5a15fc3612f2907de15f869303ed) (q (ReplayFast.packedGroup 6 0x226c009818911c21a340f2859d0b2e3b7c76d8ecb0dee15fcaa8455987f215320f2cbb317522ebc37b85912aa215fc5d34189826e004c09084d1031215640f285970672004c1a88d81072e1cac34d868d1a0e3b444ec8c648ab3004c09b81210312134419c83511b02226c5288ba50e0a04d441a87a10fda15645d3888b0b622de4a2097a08ab322c42ca852b1742156434685a70aea2ebc516942f09522eb2268c1371136004c235c46b09a2167447889a305491346235859709a23f5415285b11335134623585a311d235f444585330b124fec466446b91620a945b2434595be3bbc00983511d8e226c5d889af072e04dc1528d8d0cce04d423585a91be20c6c3118d1118de1c041148837106a3cd43ff87a11dd652d41a284d11dcd188e77789af026e0a946c683970d1e3bac6378f350e0220d441f87a10eca39c41a245a980260d447638adf135e04dc1528d8d026a199c44d806d11161a0c16e8c6f2d0645a48618245016a16f42548ee688d70d447638391074637c4bd087a30f560de40b9817511fe3b4a0c4c9b3026e0a94333862308d6004c44d8bb31be616a41a88ec915c2363c09a87190b7a16c4b3f8189213911ae09b89b30026199c1a88ec915c20a946c7813511360c7c971888b08d631c4b4191691a260bbc06380b50622434a311c9b3026e0a946c7801306a23b24570889b17660e441d18df30b5222a41bc45a982e605d447f8ed489a308fc7f644c58f121c5a235c3a30d0601b444582ad03660f5a1dec7fd0fe657a21cbc1371136004c5d5859d0b2e3b5c76681e59116228a09bc013113607945c5859d0b2e391c09b8e44869f591406641e591fa226c0f288f911360794009834f072e08042ce8ad718ce23842cb869b1d9636fc684963f0452560a1cbc2012f6a2ccc17b88e11b7e45520f2c3970b5226bc1e185bd1136079423584c515be072c0998709063e198463784d10722188c688916905da08a41c683bd04da57aa311ced30d3622e22d4c89b08d6131409985970e56319434d868d05ee341c7688557ac6a28a2268c31f0e2e1a0c97b94b6898b2ec40998ba716660bdc2ca963517421a6c3468b4f14522eba235c89b175604cc26843979136004c0f283970c46080418f93870b3a165c56b8ecb039614cca22812702321d9c219c65d22f90e5e44d81e5002611ac1cb88ab0026226c0f28397086611aea9d85b12f8d10ce2cb8ed50e0e16a4219439786a22ecc5d88a51174a1bd4382883d106a210439687ed0f7a13142ab81c716ca176c09a85a70b6211aa0f2c1e511362e2c00983970b3a391a266c53110350e5e45188dc83cb0794386836d072e0794384889b00264c742668df126123b7456f8bb11b1a229c3d48ec702ea336476944cd83ca4c7438683970e12226c48388ed0b3a22bc4788ec318ce0e4c17b84cc920f004c5d4890919b216445d34397872e0792472c6ef0a990e5e00988a306a2226c98e83971be22b7c5d88d8d120e3b4a1cbc90911ca165c4748ec115aa0e4c1cb490996f229445998b65174a0bdc1c993db2f55241e0e597d492073b7c2ce8bb283cb079447ec121002513462cb8ecc83cb226c0f284d111f33b742ce8bb0915f16742cb97bb1d9513460f2889b115e16742cb8ad71d96072cbdd8edf1d861bd426848af9136188a455c5971da5228e29985890b62541a395c5970b463a92268c4d129f110ce41e88410e5a1ef439581c703962b5454184332d911cae40883c111f2341a2d4c5a30b2e1a6c7588acf1d4a23e4baa4557aa2a0e542d88b4f174e1a6c26ac595174111ae2358ba6898b2ecc38388410f7a11944088391169e1a6c5d085952fb22e9a258c69f23510e5e0e588a2872b0bcc39595e4869f12c45d541e580260d4444d834f11fa0e542cb85a303ca2b845678ad50e0e16c429985a9235220dc3ca8add0d3e461a0f2c1cb03ca0e4438c87170b621a7c7698ea501c61a6c68341e58396119426a8ed51d6246a434d869f03c90e561a885cf17662ec445788ab14a22e9438386f5107a20d4420872d0fda1ef4976890307220e5c1ca87190e2e169c2d8869f174e1b1429585950aae131495a49038e0e21043de83bf05ee2cca47fc5330b1123f65bc8df315525d5447288f987225f621a7cee31dc22eac7628ad90dea072c1a794f891eb2ea452888a7174923c65b2859d1b0923b62ce8dee91d32d942cb8d8291cb2de42cb8dec91c323842d1859d1d4d23865d4859b174123765c585971c89236635a871c836b06d40a848d5817203240fe45c98b920332468c553143d21b61e6886c895712ac46884a7094641c2468d22f095e41ca255d075247a12ac91848cf874e5c243eb48cd8b625b24259879490f316f443c48cbad024cac464c5bd0e31231e8dc86772df12316b40918b265522fea1f9681034122ee3c585809173165475748b784e61a84ad994f72bc922d6ac7853126b63412459c96522a922b61d995e0915352b4bd048a787260754451d0b52f41226e0928012912f4aa499a871c912b1ad49544891ac9e211a43cc6bf0e391b5637586ef2fad135672584651ddd122e05d80c7019206f40db848b104e12f40d043c390f21c520f2c4650786344a02fc0c90d7d004e009805f02160792154c5bd10c25b2c35841e58552004c02f81e511222e8c27d801300be1b540f2c05f0026) (ReplayFast.packedGroup 6 0x25be7838595288a3da24b2c5350a99245e48b89639e36167c7a6496192c24bcc7a849618b3257724aec59f1e2925569b08c1a8e9f0f542ed874f0bc1254663985a3166d25362cf8b349297040c97349358dda1bac2828101029a031c0e08934928f32ac2cc8c8e928702dc065851e927f12ac62f493da9224c2c28f41498a62052249cc0b9275524de273959a926b17d412b948c926729740e581d1162124bebda8b8b169e4ddc59949298e6217cc3d6471f8be65f2a1c7d5870e3e0e3a490d2fb020923261da88c89233167c5df49178b32166c77c4913805e006c11e490f8b463bda485d1af09c2240a484c59f1e95241e0f0817b1f9d170e29c85c2920714cc37148ffac6623f600e835891f314dc37848f58b26167c63b48f18b32167c63c48ed8b2a2f1a474c3b50766140a46ec5330de1233629b87ee8a07140c28a80cc917310fc2a1956a8a8314fc2a084991fe6162a3b0c01b0ec122d621780128af7049c2bd463f823e08f2192c3250c7d22be2c985991c3522ae31e856c91531bac31d856e914706ec212958e91371bac2b18642910f1abc221864491071364bbd48618b263e5a3a6c6e50e9a033242ad3a10a1920063728480869f5dfc456834e8fe7040c0c547a39faa13a4a094795ae425de40a388828f130fc423e457b823200c21c7c325075a54541ae85bd021205341c7802b21290d3e2bd86e5069d1cae2d087058b262f7a194c3292d7119ce192867307111b3e1929589075a19ce084835c8b530eb44de411d8b320474645457f8b36166477b457590fa202a286d6652cf513eeb7e85a117cd13e618e836109ab1cd419b448590521bc2235c53b10350e5e0818128870b14dc02e41f7a04e5ab442b936f244d074e0fb81d317450d4e39584d5174d0abe1a9924284bb14c468541d383ee13ea0c4c50d0bc104deb418568822307cc47988552de1004e009884b0311018610f82928027062498e813704ba004c099888f072d004e0c49437031204dc0098061260a22d2030c57504ba062409b831f0cae1a4c0a88061111e45a41c682af05ba1a24ada92e72ae200649dd8067014e4c1438486d7070a12146248abd08d638fa030c25d0312195c0a8813700261a4c9c3831f0aea56ac360870903a61d443449305024a178436c95b504b645a4052838525ce55c49dd806709f204446248abd00c211ae11489632171044627c846b02222b6c567866d14d90446088822905da4662088cc630222317a27ccd8715b23b140888ea8890b08042ce8ed918ce3b0c6c28ad7048a04d4443438589f22e9a12ec189263a04dc0c4825d2f4a5ee4242869307091216356864f2f5a12121c2c137002609741c286890a660494bde95690b19097600981890afe09740c4813700265ba4be1870884bb16a4a1b812504ba16742cb8eca8c47229c63145a99bde16446f6457f83124c740c49437026e004c38481d30b7a049436b90430bc254c41db446b96ca36246108d7d27d60d9a1c2c5c70e3206f48d7425d971623d45b241d38e121c5436885d883130e140c48575026e0e8c009857f0d124c042358d130d263ac40e98bb301223b7c9948ee902425e640368ae12d06363c12e8c710cc60734122914d014a417a1c2c46b11362ecc1c285a908d704dc0c4846b0d2615d42bf888f11c115fe1d195b111161a24980857f10c24db48b4457f874616f4ad485598e361b3c1eb44f997422eb45b28baf174a29445998487026a091485f446b88d604dc0098693024a2382268c6952f3111ae268889b0ab2004c09b81890d2a0d4409097990d261a242bf862308d60c6c38284f90b463a8a27cc31b0d2a5e64344862306a2360427c82730ce60c6c56a87891d9e4ca41c889ed295a0dda3c4c701106e1ffca5a8c6489f30d4434a97991b021a2476885b120821c0441b87ff09f231b2382cbaf174e09cc339c5330b6216243ca817309060df43d794228c470d446c08d071a1e330c29985b10b121e540b984830e0220dc3d5881306f254647cd457f8d2a5e646c0857f0c4619cc2cb8ba48ce70c6c295859717422ebc24385e70cbb09cc33946238b2a35f22bfc5951a01156644d8b79026e1a4c2d18de889a304dc0098693024a5f920c4c55909a2062457089b3026e15fc44789028ab3156426885a98026228c76a81370d26165475845a789ca5dea2bfc57b0afd134626885598312004c0908ad70b3a1562268c0130242134409b801303121a2456e835115a61bd434a8a8313b229b2268c18909a115fead588008af716f4b8844d1826e1a4c26885a31d5115d634a81368ab3004c0928a5089a3004c5d5811d15b10e162ce8ede831306240c78385026e0e5e34988e0870b062409b85a3070a062409b80130d2a168c1a8818f0d261a24bf2872b1a023ab47518e3f0b621bd438281cb20821e5441b94f91d56120c40995330532508a1c2c6931d61062609b80130312226c5d98bab17162ea42c88ba70a6625a41c89329175a156450043458af6508a0c4c01306a204dc34a889b17662eac5d28b4f0e0a20dc3d5881303122d943448baf1f162cca0c4c1370d2a06241d695872b1254540f2c3850e2d06265a78bab026e2de43448baf04e657a4a11869f0e2e46a41c88ba70af60dea09bc137109604dc44d81891dde2ec42ce85971dba3b4c08b85b12a520d120c4c4d1072e))) (q (ReplayFast.packedGroup 6 0x181272acb9714b607545f34459a46a48ec22c92449a4b349466389e5150d392602793c883834f7c2db883303824cf209bc5390b8204dc9a241a3a4a2484c0d191669c8f4ff4a898cf69217240c24c80c92892242a4dbd6c3136d043e377810f0b1139161f58e43809e10a2720c1272c2938fe2988d689c5f1aec4404e1d8816153270dd5e30b3e365c782813515d5385620083ff1be9381605880bb040a23026f7cba91b9f37bc6e74ba58b3a165c2d18ba49be7179caa885470e4d37be0518ba89bdb064c1be4deb9b9216646d54b9d9cd616845ce4de99eae16845fa4dcf935a16646e0ce6b1b563d8469889a11c2136e640f88f89b6b4e1c18f8119099936cea50853910352f3e7a7859d179d3686887881a9b0f2a34baa8b5a97bf16442ce8bde96d32da42d0859316d92da66d0859716d135f629985b12f6e162269ac8410f7a20f43968394955f36942cc8dc49513351c2cc8d2a92bf552c6c3434596921674665405b9afa1bdc3808837107a20d439687a10fda0d142c9895b12be016c6798d352f562a224afcf6b16165eac740495b9c2a2abc4af85271b65016e3d5831303e2016c73f43458dee1c0441a87ed0f4220f4396883710261eac6d4895b16820d147348afb2f563ce21a2c31b062609cc1be83451cc1256e7028e07155a256c2958db3826a586414d4da999de337469297ab150d366e94b85d3102136564c18d952a9609cc4574d959b0e09cc70385911c11363eaab85991b7136265718f4a9b0f56147a749ed85e6352a0efc13503be27b26c2d4350eb31a0c0f2871887630ec41d787589783111429c8bc09b073ce409a8afa9aff4d4472f4d7d8b625b24be7871893f756044fd85a31e39102e205857a96ab2684bdf83932a0a064c5aa97a11491358629a857a9aa70cd420695d49a2707cc08181a09a1f55244f24d098ec608cc6844d0b8a4e5e3441b4d09902e121244fcb0f0b3a296a08ec11d194910262fc843f081214fc44f417baefe16c4b0884d302f65dc2683caf90b42296a483c0b5120d23c64788c890b3631ca681d74d2bae574a4aec59312b9340656589e51cf133de2d68a3a996f16c463ed77f0e2a1af441343ef805e0fbc3644c718b2e3702634d445288e14cca6a890308161262631c02d093104060b881012e59317e87f95c298af2dd45fe8b5f173a0c4c5c3441984761062620c16d087e1e5a616c4db2d8d2fb62db93df0796177a5f4d2f70de126f64de89b98b4626e25ecc1fb2bc203325e6cc0d102231325e4c6bd0c812f1e0fc88c2978317049c9944a91db4ce447685a30b2e3bca59acb350b3216845f44b359e9a16745e64b0d961a2f0459a4bc38b222eea5e0c59516752c362d1859718ed2466586929512312e8e5d18bb5979e167c5e04ba38b42168c77d48eda67223b45da49a993522e8a5decb3f0b4631ea5d7d6e307ad2eae28085130fae12a42de95e10dc92ea65d48bd10b3a3d425d4c5990b422fb25d3d3df287620c2080c10102e12e966e48e8b0986389a5d1cefd0b462f424e3c9c7066d15663778e352fb5135618f84d483c302d41d581e10ab25c923b6d6e9015202d40f7876c8ab306fc2ac4ba1a2d24b9a5bcc5ed090e19725b7d54d1dee16547a0499d933a36925b2ce0b0b3e37f25a7c73b0dbd284e74285991cc9170e2e185c12ee1243e509890e968336947aa8d2b062639924f5c9a32e025adcb8242a98e260aa2484c6f313d515fe2bf89091e31243e4878bca961b4a545e64add805a006c0944adb8a72512c2c394032a2615b256cc1bd2891105e20b840b0f2d2b566fe85951c392b4e2228ad18a62341255ecd610b3e358a554cd6d0b3e35aa52cce6514a3167c72a4a3d947a36542cf8da29487371c2cc8da8947b166c2cc8d909477170c29c817f2af928d6377937a944b0cdc0918796943f07140e0856c93ff27fc2ce85a31b29286ea9085a10b3e2e3250ccb630b4235b24d1c9a31b4616745b44a17a66631e42ce8b34942716842cf8bbc941f0c7c96a9433070d282e19b8a07aec25c7a443c3a90a061b7c1e4873b15ee221a1d0c0c7051e0e84a1a49ff96ce166c5b749fbab022faa4fcc9f91b22168c5b449f98b42167c5b3495192a216844a649f79caa168c5cb44fbadfa13ec7a549f5934a5c54644465d863619724f9cb410b4631f24f8c5a32ac527ae37a86f71b65279e2d6825c93c716542cd8f8693c332dc6168c171882268462b441f883e104401849df93be2f0c2ca8be293bf168c2cb8f14821f16c408749dd9f6a37446a98e2f13423a4a087c10f0e31275e20889d5864215ea4e8c5b904b9272e96a89c782420dc24e2c5a30b2e364a4e0ccf71d2209cc6f249bd97be16545de49b98b2e3c3a4dac8cb02f616c4bb849b38a7a1cc24d8d10f02d926b60518fad1d1637246a689a11c4d26a62d0859f1785269e6d085951b2126962d085991679268e2d09538934309cc50140c1ab9a03024cfc5931cfd26762c98dba932f0da41d0839f132b07d43b649938b6246a443e94210b0d263e084937d06b9262e37585b12f6646a24c3c59f0b2a349a4c1d6211e0525fea1f81a092f75cbc9f3871482870ed40a14979a68e03c405c89d68ce70eb4ac3949f0ce525de082812892eb16ec1e149738692088a172c4c50e2e0b941ae467fa37219fcb7c46b387661aca4b8c5b70bb9) (q (ReplayFast.packedGroup 6 0x44553812515ce028c50981250dee1c0441e8803106e1ffc2f394b113b208944dc8cfd122a33bc66b8a252c4e5e3467c85290812577a573caa7024a1bdc380883d10061a6c559962715ce2bac576d6931cc52bae2cf85931cae2f047284ae793922b9672f859f1c9d2ace735859f1cb52a9e6298125151b16646264a5b8b422b024dbd779063e4b544db957093ef33d40e6915a93832cc42ce8c52936f08ec1cb4573a06a4032008c69100210df618d8814815f29a44d08a6480231bdc37f837100221c0441b88410f561ef40578695136e27dc1be857313822e0c4d08b5a93835d640e5978919c50df65cb8de513820c6c1bb837d072205d4bec8e7e93ef1bdc38088410f7a4b54349804d236250d41c889f71b0e570c5de49b7802202bc37f837104020e622e4d32f05ba50d2057c6f700221c0441b87ab015e1a5409285c90d262d944d08b410b3e34722e4c1250dfe1efc18f869325ce06045b744058dee1c0442087bd106e1eac05185730b92338c61f8ff11c410bc608a814f1c364362057c011024a101473240118dee004434a9551290602bc349815f92a208a48d985a10b463452057c0110dfe0dc437b955107f226dc0af8693015d057eac78a310a9a492ca6088d50a6a194422a40af80221a5437f83710dee057ca41822525aa4a6441a87a1106e1eacaa883f9136e563c5aa88410f7a20fc3b288130ffe1b0400980af2a7e18845bd8aab05e2336a4dbc15f00221a5437f83710dee520c11292d51c0a294473e89b7138f5c0c4ea89c694a34a6442087bd106a1e8437b83932a0a214c1df825f22c126deb7d8c370452336a0afc69500221bdc38088370ffe52c452886f70e0220dc3ff94b10dfe0dc411292d50dee1c0441b87ff1fce0fe4a58812f2b1e1eac2d18693157e057c6ee412f969a08a459840118dee1bfc1b88a5b2532520c41a8225024a1d8c3df86ef06321bb4191869500221a4c2978e4725be37cc37b955107f20494a418225025e26dc9898a248a5f4a6441a87a1106e1eac37b94831be636a418982291871004637f86f714b6520c11287630f7e1bbc34a806106320c8c09280110a9e1a4c07ec6f72aa24a6441b85e7105a0f8441a8df3253220dc40994310dee5544a41803d0bce03fc478822919b9004637b9551253220dc2f3882d07c220d43d0960b102650c43d59483007a1bfc1b8814f21b247a407e820d1be636540088d250ae214bc18981351559296e37b87010d2a20dc3ff94b1024a294634989b9937208a4677859f19d927b65b7937916c9272637f83711a1d26e6626859f189526b634d8d6a924f1bdc38088410f7a028c4d68927164a38e47d681d52a0926b657d8d2f1ec2550c7a74927924e0e4c2cc89ed077d249e6728ab72a863892490cefb0b363d3a3fac5991d111e3e49081288d53167c6ff46a79026028c31286270b3233d474397671bc5189e2cc89ac8c4b33bc7358e672ece377a2e5c5292f1915e62d08b96880b1a4c52843fbabf2035c2798fa0825f1bdca419551007a4a6441b88132862179c41e872d10061eac3ff854f02ce1014097801307f6249c07f8dc10d263852097c45702ce520caa8803d295215e40978dc0880b34b41898e0c825f04bca1797311a52164420245798d26170c79f4275840602fc5d340ffa53220d43d088370f561bdc18d97bf140609d4bc6960b01fe15e22e4c9a1072625a46a345ab8b3a2b122d2ca35087a1e5a2b9ca8d06262aca252cfbd094a5cc22aec5cb0b9110d6b87845b201d0cee09a855a85f73744666812f1b99091e2cf8cc483931bdc2f686a1231e0cec3134059a53220d43d097ab107a1cb440186f70bda10d4097942d0d42035c31382fb00b2091c3c781c92ea5156eaec90f6899f1ffca588fe7044a0fe496a8aa709075644bc644358bda1a9c21a8624873339548ad41df97862ee20afc31b19da393c1398ded2ea502be00989090e0220dc41f876510821ef40ef84cf0b4602bc0af869315d5057e2f6975507221a4c782855d137102be4848701106e20fc3b288410f7a077c26785a310261ffca5883fb0b2e02bc0af94b10bda1a4c5728ae72f5e16c4299869f0b0e1c6c24183912d46508a0afc693150902bea1881cb2eaa0f1c0af839b073202bc2ad455daf5e16c44e4455b8d265d4c68b44cf8b46133c3498f22899f168c36088130ffe52c426782f10d262bb2178c1cb2eaa0f1c0af839b07320bc414c94230d5257a2267c6931a3d077e4848701106a1fb43d084cf17162e5c5cc8b91149e179c21881352a6a077c2ae869f07223bd2267c9090e0220dc26780130e0220dc3ff855b14b654fc3498a528ab717b438088350fda1e8441b87ff0a8a156c2508fd317ae10c4bd789bd0b6254640ef455b8bda173c5d68431026a5ebc0ef855d0ab61a9c1cd85730b561fd42d24bad8d262eda267c7ff175a2fc4a9f8693177d02be1788299284657a426780ae9cab3954a8694cf1d09249e35089272e6132de5028cb693a31444b95471f8bde1c7a467c3a3119d02663798098829305244e84ea18c9a5d3200fc5fb003d0fa61f4955c8fc30c748ef437f81ea4f82040c02d2cd901fe040807e827b0dfc09e4777873e1f82019c0330eed39c627397368f8f0c74b9044a78dd61f1a04ac4a7012901ae06d806a800b0b4400247c18f8228921fdc3fb0bd2) (ReplayFast.packedGroup 6 0xf407f80110dee1c0442087bd107a1cb40bd8399163a223453b439982f61bdc38088410f7a20f440186ff06e2101424182f72c4e07b45f883991a1e2f5a241c6f70e0221043de8b3f0396168c408897d18f5101637b870110821ef46598bf50396168c9bb92c91e4d05ee37b8701107a200c2028e9318aa589c747403d81fe004437b8701106e1ffc37f8371296208940bd803d09064b5426785290d3602bc1148a870b422922267cafd0b422982241ca5b149d00f60bd86f70e0220dc3ff94b1044a03fc07e801110821ef437f837109064b5401e84cf05ee580c1e383bf09d6071c1c996c92ad9133e96a86f70e0221043de89510d360b340e585a117990b3659789a1165500f637b8701106e1ffca58822525aa0b3401e448382f61bdc38088370ffe52c407f84830452286c34d812f0b4233ba241cb310b4231320bdc6f70e0220dc3ff94b1044a03fc07e85cf002221043de883d0e5a1bfc1b8854502f6120c3f692d5099e223617b95ac899f1bdc38088410f7a20dc3d58a4714d2168c26747ed8dee1c0442087bd106e1eac53092d50b462ae4267c5970985120e37b8701106e179c37f8371099d05ee37b8701106e1ffc7f383f92b1e52c411280ff10821ef437f837102f6120c96a87ed04520bdcb0181ed077e12b41c98b7b0d362d2a3f6c6f70e0221043de88350f42223459787ed0396204434d8c04911b5eacbac8b388fdb2cbc2d18c3689071bdc38088370ffe3f9c1fc94b1044a179c37f837125aa120cac786ff06e2343c6f043739662168c625417b8dee1c0441b87ff1fce0fe4ac794b1044a03fc00888350f421eac37f837102f64b541b9843d04521a6c5aa8ce6887b2d14bac8c4486e70fe4a2289de82f7563c37f83711a1e39e207fc0fd00221bdc380883d0e5a200c07f812502f62c744468a7715f2589c58c829b0b262c1a0bdc12501fe05ec07e86f70e0221043de88350fda20f43968803087a0dcc44f89b905ee580cb1386c7078e0efc275869f038e0e4c41896c91c1638ac2c9895a937330fc4d0897d8d36305244fc37302f610f409280ff0dee1c0442087bd0dfe1efc091889f05ee0efc1c894350d3646c244fc31f1916164c64e869b0a9f06049734373824a03fc0bd80fd0dee1c0441b87ab06e62d945b7831b07265efca5581732d4a386a1b9c12501fe03f437f837106e627b470d954921b110f609280ff01fa004437f8f57087a153c34d89dc8a9f0dc42c98f9126f2343c7bb443d8b3e3c9a1fdc6a50d461daa07fc17b00221bdc38088370ffe20d437f837129623f9c11281250f7e0cdc18c80ff087a14a434d80af04520fea294c6f70e0221043de852905ee5adc556852f8b3e2aaa294ca710b3e29ba21eca7b263608a434d8a9081ff1bdc38088370ffe52c411286ff06e20cdc18c87bf024a05ec008843d007a0bdc07f869b061e482a07fc17b002210f437b8701106e1ffca5882250dfe0dc409287bf066e0c6401e960305ee3f9c42087bd106a0efc6f984ad072637d201ec6f70e0220dc3ff8fe70bce20b41f094b1007a204ca1888350f4237cc07f8e10887b1bdc38088370ffe3f9c2f394b1044a1bfc1b88337063220b41f087bf024a00f44099431106a10f434d852f0a9e37cc553443d8dee1c0441b87ff1fce179c41683e1296200f44099431106a1e84b4b8df301fd05ee07e80110dee1c0441e880302f63a4c62a9627087a3a3a14dc5b1053510f64be8ac70dee1c0441e872d0dfe0dc414d85b72cfe27947394405958e1bfc1b883991a1e39ca1cccad32a1105ee37b8701106e1ffca58822501fa004441e8803106a1bfc1b88125066e0c641cc8229080a589c6f98cef1cce1a6c0bd8dbc880b2acc34d8cfc87331c0441a8df3189903f637b8701106e1ffc37f837101fa0e64202843d2962227a21ec22525aa2944526859d156110162d58a4e87331bfc1b8801101fa080420283990dfe0dc41ed86f70e0221043de88370ffe52c411292d5087a2ea417b89ea887b1bfc1b886f70e0220dc3ff94b1044a4b541ed88410f7a151421e82f714a22e041e3443d8dee1c0442087bd106e1eac5288ba5170d101637f837101fa08041cc80fd2e0203f437b8701106e1bfc1b887ff2962089496a955f0b5e3f444e343db840245848ad40fd802214a407e812505e20f6c587859915f10f6e37f86f70e0220dc3ff88352962276411287630f7e0c641ed869b07f737cc54343db8dee1c0442087bd12c20bdcb0196b7156213cc55542f194ea166453840fd80221bfc1b895090dfe04941ed85290dee1c0441b87ff06e20bc4051840529623f9c4ec822507f21d8c37783190dda14bc2a780fd2b4a289421e83f7091e260a178c011024a0f6c29489b90d361bdc38088410f7a20f4401896105ee580cb1396b70dfe0dc41fd89c31e460bc46fe43fb8dee1bfc1b883fb09e6285471082f1863e048c68482f093731bfc00886f70e0220d43d0883710261ffc2f394b11fce50c434d822504561d8c3df8319105a0f844b096031be626e407fd7ab01fd26e66fa84f31c110f6e29486ff0dee1c0441b88130ffe20d41b889b9014610142f394b11fce50c4112803d0ec6569418c8a250a5e37cc1ed854f154f03fc61c49b98d3623c2294c6f7154e14a456389d91502049434d8ac10b3e2afa294c6ff06e20044a8486ff06e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf60928e690b3e1a4c72c4011802200f453380af14fe58a454f80e11496168c34b8a9681c3004401e8a9514ce1c1c42087bd015e29fcae19377035220f4396886f10d6063c1238aa32c06579407085d307f5091e008803d14ce091c057c011007a2a5438388410f7a299c34a8aa305ee580c27580af149616741e38597153a071cb648a9a815f049434d8a990b3e2a5a01ec011007a0bec1ca870710821ef41cc80af080a0bb40f68372880b2d242848cd28733004401e82fb072a1bfc1b886910e0e21043de8399080a0bb4b1481ed16e110165a485a30d26331217dc03d00221bfc1b88395080a091c18782fb099e14a22a7d2d5286a08947d245299222334c3e082f72f36035c00d8ccf0c9a330c03c80691ffd0bee20282470e0e20f439681250a5258a44a48aaf133a0bec14d8dd08a530c3c2948cd2848f1a4409282472c5236942cf86931b2d091e6638693048d10160578125184a167c3498c22872b00f400886ff06e2307c66083951af20c3c13b4395983e3304b1486911ae902be38388410f7a20f43968c31072a300a01ec699015e00f400886ff06e21a54202839987320b32202c70710821ef41b981ed0b460bdc34d8d9c8733236c6158b2d0bce12242d18597044a308c61392d5066e5c0c4ea43738e0e21043de883d0e5a22345ba42cd984a168459640ff9852167459640af807a004437f837112622d8c38388370ffe02bc96a83370b46165c6b58d712e06275450c40af844a08e4a588d74807b1a6401e8011015e1a5407f8125059a374417b960301ae13ac6e68cb71b761a6c2ca8d96859b1c1c41b87ff1fce1a6c1668d9d1b220bdcb01859301ae13ac6c98cb71b310b362cf8dab095a580a07fc1250d3628f2057c1250d360166612859f184500f600881251ada167c4d640118dfe0dc437b870110821ef4008803d00b202bc202830f01fe0b341b985a307320bdc1e3819720d2011c34b80a687331a5c53743738dee1c0442087bd107a1cb48728a4714921b1c47d95c2859b29ec2678a9081ff1bdc380883d0e5a293c5358acb15020bbc2d586c70b2e1a7c8d48ac2815f016401e80110dfe0dc405780ff080a0c3c29486f70e0221043de82cd0396168c408869718150b3616690e525aa186490641c99656167460940ff815e016401e8011080a03fc34b8a1a81ff0c3c37b8701107e1d9437f8371073207241b9827719d60d4403480ff19e110f634b8b8c86e72cc41b985970836511462841c98dee1c0441e8803082a26fc92595490a9a343c32690d90a4a072473a4399861e1bdc38088410f7a20f440182011382589c1cc843d04ee27da21ec92f169a2e5427a95ec87330e6421e864d241a457417781cd19e910f62ce8e8687332d345cc82ef0c9a4832057c059007a004437b870110821ef441b87ab0dfe0dc420280af087a26dc62b81cb2eb20e6221ec0af00b20044202830f007a1bdc38088410f7a20f43c288370f561bfc1b8843d0a9e15cc0e585a326ee1a5c691457397622d7c62b806905da57cc96a454f968a168c34b8c80887b26fc9058d0f0a9e325a1cdc5ef20790e6621e937719cd02be02c8011007a02bc5ce415d8c6e15ba057cc5b0dfe0dc40578e4b00d215ca07fc13502b902be4df95491a01016601e80110dfe0dc402c80ff07321a641878529031e1bdc38088410f7a20f43968863015e217c53280a310220bccaf292970b9e0efc07086a50d460e6c3b5439981fe016400886ff06e229ac202830f150209de177920a8437106ca2240ff80b200f400886f70e0220dc3d586ff06e22b2c53d8699061e2a441768313241a189c55c405980221bfc1b88277073210141878529002210141878277073203fc092803d0dee1c0441e872d0dfe0dc402c821b24160bcc46b8c0d0d2e0a6c47a421b8cca48341798c1718121a5cb9884f11815016601e80ff00221bfc02c821b04e9016601e827707321014008830f0dfe0dc402c864d2a92483486d82f30d4f04d4607405980b20bcc3534059981e016460b46a78dfe035c90689e10c4f18643df439984ee03fc092803d00221bdc38088410f7a20dc3d586ff06e210141cc862704ea317c698892b0f82112467b85931a85189e37b8701106e1eac008812504ee10141cc830f0dfe0dc49058d0f0a9f0bb469c44cf85da482a1ccc6ff191e306c1898c450b261efc18f854f194109de07f8125007a004437b8701107a1cb440186ff06e2101418784cf0c4e589c1cc86a70fda227c17782770d8d227e37f837119de24543e0844919ee164c67947ed861e199467c870585de4832353c21b24160bbc67c4399a416343c1cc4627807a03fc37f837111be1f04016862711be080a313c6ff06e2053c4f28c4e899f1bfc1b889890f8200b426789890405133e37f8371029e3402202c699007903fe092803d00221bfc1b880ff0d320c3c20284cf0a530bdc90544cf824a00f434b88f0880b00446e740ff824a00f400886f70e0220dc37f83710d320c3c07f817b080a56943e086fd005a1a9c241c4491ad1086e3268ea11a06086c11a8762880b1bfc1b889c924160e661778cf082f72a3462940ff8c4e39aa07ec665249500f600880fd01fe00f40bd8d070dee1c0442087bd107a1cb41cc840509060bdc0f686c717961a7c8d487048907322c2d08b3e87332e5c2d08e6482f7) (q (ReplayFast.packedGroup 6 0x14a402d80af0b561bdc2a7870110821ef441b87ab0022189c2e9812117460dcc2c985a117c22e142d8839307820efc0e382f32a5a315a313c6f70e0221043de88370f26174c09086272b860bb411495fe8c4f2d0c2d08c8c8ba72d742d081211a5d16ae02d8011015e04842bccbcf0b4216645f543738dee1c0442087bd06e632322b9cd4b0b3234ba17dc2fb1241153e02d8011024239a405785a1173514a634d842b815e016c0088121174505960b280c58a7203121f9c7f51cd10cae9c3820283cf168419541c18b6e0fcc05d81e70a2207021f9c5b707e65dc20e0d71728ae4f7c2db842b26a607043ee8a1e8a1316b428492d515b51426b5293fd0b5a544c7b6856c8987168c2ca8b928733589c743415f8fc61bc2097c7e32be1047657685990b3e394a02dc05b0d2e0e6202dc54f015e04740f686f700b61c0441b857302be130c09785a10dee1c0442087bd107a1cb46f4872b0bd62d6a097c0112aa23f2c2a38013025e141c0b585e08987057c250805b03da02bc2a78573023a173c37b870110821ef441b87ab002215e429485ab0b2e130c28445ab96fa26845a945798dee1c046958d351bd114a637b86ff2906089496a811f02d614a42f085070a1e199c04f917d032e42322b9c69302bf02bc0f6854f0dee243caa8815f2905153e34d8399815e04740f68398823b07b421e811d0d2e1a6c27d854f134a16842cc8f8b16b1153e294859d19123e2c6944529966e3e2c5a9411d887a1a5c08e43198bde21fa08ec01100b607b421e869b01461bdc38088410f7a1a4c6f78319023a1bdcb0182f729f20efc2e983931c410c6637b870110821ef441a86ff290608943b183191be614244d0839328ba0efa284ccdd1f1630e2267cd8915c63dca258cd150b3634a221ec1ed015e5492203ce090b3e37ea1fac08110fa53d443f83f5006110167e889ba87f70744a8243c79f0a165c5f34399826623b21cac5a30b2a166c5ee4247a01640443358ffa83b3166c6fa405b8dee02bc0ec805b048e07b434c83950b4239ac67796010b2e52cc2588e60872b2e3c2cf843c8657164c5c942f585de489a13cc10f0de1091e348805a825f179c3ff882d29620c64b16405b80b607b473280af0af1016e2f381ed015e1bdc381824700b61684097424783da02bc34d8a1a83e307c46bf42418bce1814859872683db048400841d9815e00440909700839f09143144167865609fc070c38d2e2645a2057c11b0021016e6778f8b189900f6a2387a70826141c29a85d90bc220749654011802200f46178d7715421c1c42087bd00b633449bb81d508c6371a02dc011007a2a846178d770e0e21043de805b002200f409284631485016e5b981ed05ee1a546eb403d80221bfc1b886f70e0221043de803d159229e402d8a8f05da570c1c88393156e4b542e48a0f286a1a0c16a96831439016e008803d159229e437b870110821ef402d8ab707260efc17b86951649016e008803d0dfe0dc45648a7900b6297c05785a115f502be008803d0dfe0dc444986f70e0220dc3ff831f25aa049c11282390466046458d944d1b722c8202dc2970dee1c0442087bd106a1e8441b87ab031e016c55b831b07265efca8288531406073c1a183bf0fa2090413c80fb05ea1e349a7877102ee16440ec405b9126049457d92d50466008c2c9859f16162bbc0c0853f091e163201ec6f70e0221043de8011007a02bc02d80e10726059c1238b852a5633920b3c0110dee1c0442087bd007a02bc02d80e107221bfc1b8816725aa172434196830c3248b20b3c6ff06e24b54a1a804d23610386baa83bf16860bb45ae405b807a00445cd80e100221bfc1b8805b06a2343c73b405b802200f402d40af807a1bdc38088410f7a00440578167048e1a541ca405b8dfe016a1cac39507265d641df82f717f90e565c285091c71091e62197591685059e057803d00221bfc1b892d5046e059c09481030d060e44baa869b1769016e1b8805a82cf1bfc1b88011007a4b5411b823304724e1c34a853702ce387437f80130cce5d7cba541679686168c34d8c7e815f00f40088b9b0b4602ba070c5a11cd1016ea859142807b1bdc38088410f7a004401e824700b60494070816706e61a441e383930d2e1aa21b9c3731a5d059e37b870110821ef4348839881c31bfc1b88247024a016c01e86f70e0221043de8011063e4b542e492e70d225a0c0c0830f01c2059c1e382ed2c95059e6468593193d038669785931a81016e123803d0dee1c0442087bd106e004437f8371024a0e54070892702ce0e641e38391072638e4b0193df09d638b467287ff296a016c71943c7ab8635741df4399983232ec62182f32d6d059e0b3831f25aa4b9c0c085931f1d038637f837100221bdc380883710821ef401e82470d2604941ca879301c232c46a882ed2b860e441c9854f1c5903860b380e10b3e34846ff83932b850e567aa8c8d1a5e059c1b9d5c30726383a123c011007a1bfc1b88695024a1a6c37b870110821ef407082470b3e3cbc17b83bf07220e4c6ff92d5056250d2123c6f7048e3d8477d82f72c061654a7c84eb080e3d1217dc59f0b323c72123cefb1e9e16540ea89691e8a54141c884391c1d0386646859f18fd00f600880e119f600f418786ff06e2004462c82771d35038600881251cd2167c057c69b1cb1) (ReplayFast.packedGroup 6 0x1ffc7f384fa92b7409c93396c108be4a24431c453277e17e400d89768feb117c9df928881e70a2407986ff03621fd433296ed0d2e17bcbbc86990cca5dfc4dd83c30b7a218c4dd83c32efe0d7c2f089ad0a3a0f5c05b871304aa191c47bc3312ef521b618f9571009e0e5a3fac2892dda1fbe34b95248f97472c22d91cc81e70a24b7686ff0cca17bc0d8977913c61a644ad89b70fca0a4c436833727921fbc377801b009e011c07985e103f617643e583d3138611343fa40f3866e1bbc079969907a60f6457489dd2cee3022079c0f305d25ce41ea82d911ee113448897230d3e3604a598ade90db0a2430c96ec8f3b02dc06381fe836306c43bfc36900ed06c60d882fc84371a8436341b18efe0da41e9821b051206c4b76836925aa4fa434c87e510d91dfe1b481b1066e086c14486ff03ea5bb437686ef0cca270c34c88ce843706c41b493e9020304041ea41b186d2492c4f683690efe07d4960879d07a60a2437f82390cca183c99781b10c62086c38a49c5a70e0c7c43f41b18362233a3cec2890dfe1dfc0fa89ed0cca08e41e695e106211dfe4f6823906d21ce696083d1820227141e842fd86d2492a001c0db05860bf43ce87390efe000a4f6c36905125bb492549eb8276004a4f1d549063a227a4f0c23d005e085cac649dda5ba1dc447ec44d2e451f3618e8355074a0c7447e407780821f3403b80ef07b11f2e3e583cd0e2d03ce079885b83fe031c18847ef866e1bbc2f787ef27921a6400a801b277e1a5c4d683d907a6216cb4d47efa7d21fbc4e4c6970a31271e1f892d32ef527160b893432789270e05f8e2f0e2a1394b4d49a1824240d44d0972293830f3cb6d84db0bb526fe2ec842f09ca58e230bc6170ccd0dbe1b7900e93770d7c9c38374886329f464c8c33086204d48744431993210c465c49b9a6024aa24d6c0f727ed269e34e9577098126967e6902a93430cc44cfd77b133b13942ec4989a48a403c22f9234930b1c5438b83ab07464b3427289030b991b0e94892270d864a224bec0cb11ef02e496e88f691ff472418e83a511fd25762fc85fb0af52486a2a94870e290a26490828892b704143e3433b826a3262151c1351ba50a26425828906be55244be82a3067643dc4ae813512b525f63338697244525a6b3f871892bb16845bb495b8b422f6a19dc5a114c50a8e57f8f3d067636b2144c289109603f4bbf81332a121a64bcc82a32ef21a6434b82930fca126c8f48881109a48fc0fd866b07b2493438993168fa31f44919493185de0abe114937e85130a241b596fe851324c414482af07aa03cc0ff894983721c62157c9310e1a0eac1d383cd02a2456c86c8949055e2ecc2d08ebe92932c0c7ba81cd17b50abe15784f524862474b9d84d92d790abe58b81351b950a261e983d924160ea41d592dd03fe24740769243055e403438986bf2496492431086330c62131cb3b91c3051248e2498c70d165229147c182a52a9227946ed492192420da44e692c10fde03bc08f8076925f09cc69949278b42164c5f24921a84a5bfa180cc2d12390346926900d2416470c83b82d101b60c04068491da71e53941ec49118c8e5a6c99686ef066d086e272844d00522202034c21b104601a247dcf310b462ffa46fc5971f39235e07a851e913f0cdc02692be911b11043ea486f8c760d62435d77f17561784b95886387962f62411c84b17fe16847b18823007a3cc409985951f39217e16d86be907f5dfc5d5884d105b1f542f0482390962ffc2ce8fae903b2c846ea81351ef51fd6389969a8fdb00841b489cd05b20a94bbf83ab2e521fba034c21b00d204843f647ef86d207e408080208fdb50943c647d1a01a116c91c40698436212c5938bff1dda1f441af8cbd00d21fb481a90268fdb376465e8eed164e199c2d08f630c2e0464ac7814f206a53747c047d1a4961e3433386190c2e1efe47283368f1b2ffc2d08f628ee34b74a72421b84363a723aec8232eb5086ea1b821b0402542c744915b066a1d742cd8e588ebb1d7434b8e908ebb451c62c82290d3633ea10dc21b264a4c743ae8e590b3e39a43b887090a62563c2338d048ee33a5c6bb8c59048a551caa490c11f8e43da3aec21b263a35dc9928e971d362614a6888c32a6223543ae869b18b2096c9cb8cfa843750dc5cd85a10b46165c7348e591d02086c74d8985263a1dc4aa395490d3633ec187955518b11dc6386870903760cc408c84cd0cc11dae17b82f318150d6e2db835a8ecb3d1c2cb8bd08e57257448e472793c63c442c88f1a8d531aa42d1859516ad1aa65a885971a311a9635285a30b2a2dfa352cdf90b2e2dea261c4c31ca2165c5c64629919218a42d891a90996138c24c84d3005a0612351ccdf0b263372338cb3b0b262cda314c3ad2fb1189e5c785971cc1174e4cf8e648b871cac7a08597179504c6464977f115a1e2c09880cc8b57165c2ca8bba8a9f2cf42cb8c9a8947516c40f87ee80b7128c25790828023016c008846300b600440578b730b3a371a294d5cd0b8507b64e28b670b2a2db2008c01100b607b409080af02662da221ece6f134d07b60f68697087910ae6638599199507b602d843d0d3607b4557842b0b32332cb148c288857331cb148c2480b7016c34b842a878337fc2cf8e0e86e73324338405b80b60044057837317e616840908f5486e7))) (q (ReplayFast.packedGroup 6 0x1b2cb8d457d80aa0dbc3df44edada22ba41e9436f8aa61c442ea836f00aa13b447b86931b5d13b62be871101b20dbc02a81210a9a1bac29a870d0d2213b4ac681a889db1a4436586630dae191c27685e08e230dbc348855300aa048447f949c86df154c02a836f0e22175447b855300aa0dbc028823d0666152c967436f80aa154c08c854d0a6a5e642ea873106dd17569c387e486df153429a86eb0e1a5e642ea80d92b1a11441b780128fef09cca1647118aa65e62024c04926d515f62a98055024215f48e4833725aa552437783210fca15ec3fb86930e220f9c1f289d71206004c4ad842f0db6246c1ec495b8d961b641ec92dd25b61c524acc54d00a91fde02a857d066e0c842a991c925aa1f942bd871107ca275c207884b00261464bcf47118afa1efc02a46c9a4ce409c22f92888afb1c4434985530afa1a446d7457d8afa1c4402a85530fee049c34886c88afb1c44348895881e73f5c7e4901d1f7e405481280f31f823f842be80fb28d9256638886930aa6244c4ac805108492566386866300aa048438894450db20f6496e92c32081246e96e882a8e23015442587110aa619943fb92f12a4608d434b84110a3215ec21782319fa24e1c11847f7824206a40938333046a1fdc4b2891a8fef24d42a685370fee255605e949292375c2c2bd471180aa154c3888767046a186c208841b060215ec05f8fd1270e113421782308e231c442a98055024e04643b382350a9a0f4c29a853725a602c446747678e1a5422388c70d0aa60154a52876700a21c4447bc2350eff10442bd476780aa154ca52870d024e1c4411a87da8e23199c364d3a113c1154e34a85530d3219848869522827b0f4c09e83d88aa701542a981270d2a0cdc34c869b0d9104f6bb1813d05791b2637791c910961534333876f1361154e34a85530472198438895228d4f04641998db88aa71a5411b8233047201542a9869b0ede59d429b83330ecd174633388b48aa70adc11b8233047201541e9811906661c342a68667138e0e9c36442fda3d626aa166c6670597262400941db884a0f9445a41b5a29643048e691cf23aa44542e885530afa3d9a079d0151f7e12bc80f405580aa40d43bf805580aa1a241dc82cb23921a9cbbc80f3204e07dc8d682fd22fa076c1e583cf24ae489c3cd91ff05ba475c166833d036a43da436ca71080229da17ec6a701e60b2c8d69027006a5de48e481f70772075eaa490f702ae0bf40eb46a786d2076a324ca4705fb168453842cb866a076e92580f380aa212c068c68b0ccd0156068903500a9029660186a714c9015602a80d101e64724bbc81db0d2202920edc25928ce4ca2052c0f3014a0154b5688b124ce1a4c07340a581a203ccbbc82cb03b6029418f92d52ae238640d9828f11161e72052c1db05960344079977923920154149886d079e0bf413181d32d321a4c05242fd84b218d432480130dae1a4c17e486d81a203cc16597790526076c8e4805513c64cc436c969907a6519cb3b8c0314ca279460742c1a6de519c1eb41db80aa1a440ed426385824acc7f5826323310b068dd82c123111ce60278976841b1ce460c85ed182d076e10681db00aa004c43688b18d261082436c0552e4623dc431c4e527d91f2e027877395ba109a39ccc1d181e30146018c0d1212342c380455b809e109a0e9cb2b0b423032079c0d12ebe034402a81d30ab61ce41e780f30dbe1a4456e958b116903ce02a869101a2156c165805501e6218c3a5d6c100251ce6925855b83a6034402a820d0d221a4c56e8421051213b6226899d25b90f4600982fd88425c8a165c69500a90a26b91801281e7014434880f2841b1b5c02a41db80aa1b641ec41d380aa034419a833322521a4450541b18926163a0d4c083002503461b4924b06d201dc0684161841a3fd2068c36900aa03448e483370dde047c0b089cd07b20f4c0fa8ae9027a59dc34a809f2d3207220b0c6d900a90346026805502c20da44e683d307b206c434a81a92662074c1b4815507725224b3b86c10da203420d8c2112ce619240ed416180aa0c241b481b102c21ce2123c04d25a21bc443885f3047906c60d8836902e207e40e94231935626444ac891b1162259c4cd41b180aa1b74184804d035206c2106d1cb08be47420d8c369291106a630d80f2801b00341318246801b476c006920e80d31f2c7fa405580d240d402a406986d201dc02ac055077206a40d891c92ef20834813924b00d207dc53c8c2f192a156c0ab9752841b212c33380550d2e2e8a0d8d687109617520d4c369035206c410691c907a207d4925836925aa47243f297730dda1bbc332884d13862202106c2fd0baa06c602a83b90dfe01a20d4c36910961a64a8440f393b6109a06cd32d265e0f4a02ac1b1206a0152041d267204e5b0422f84532511015614481b101e6409c1dc895b0c065de44df89b7239246b4724869910da015414991ff0f36489c1e7936f22fa5ab453681570ab501567249027235a00d48e48055077221b414991ff01061e6c106922707920f3c9b7925722fa5ab40d482cb01b208c44aa8773278213b43a549dd87ca10ba4dfc1b112b65de407989b723921a5caea82592d5a25424dbc0f32d0d19ae335929092b703cc4db8013137e06c4079895a937f108425c89be936f0a240d880f30026256c1fc8707106e) (q (ReplayFast.packedGroup 6 0xf5c9c084f10cce004c933917d204e43dc0ab886c89e31a4c00144efab1e006219ec33d09de13d4640433d995613c463c400380060da496e882b2ec60d7c9a0879d079615f4bbc86090fea098c19e86990d160a3cb4c8c0d1826302c9e68c08867b098c073925121c6472c19e8c230b3630a22bec00306d24b74415835f26820cc44dd80190a620464093815f024e046400c8531066226ec1b584cd0cc6034c2a941db8cca076a001c3d727020da41af83b90afa5de430487f504c6000c02380a7052e01ac34c80e680d7438c80a91cb242601ac8b3400386d2098c304938100320ee400185f501ce1c7c30f45f5a1c640548e5921322ce3dbc035d1a30586055c035400386d60da413186092ef24e0419889bb00320ee4001871f0d161a643488519090a1bc400d8539093a0e8497796991816303483e8c088007098c33180e70c42438c80a91cb2426459c7b78157000515f60938119003214c419889bb10360f5c298938101a61532238d02721ee45f4846913f02ae250201bc4710cc9006601b8019023640d2245c1c5091500de425803680ab23fc00940378afa1a5c01b804f0032049402a857d084e004c1f288fe8afb01549258019006e0494091833127e115660928420883740dcbc2905080ab00dc02a861681b717bc49a403781b6492c00c803701b626ec19a84118c3e0b462fa85f30045036e01b869705a2036a117d00d248646748f4907723860a7411740db8032049406d841085a30b4406d948885a300dc34b8019024a036c168801908234334b57436f959e2b7c5708ad714da57bc54142d1806e015433285ef0032036c86697230c6a1a2c34c80a30c3205820ebc3cb0e2d058608a812306620446bbd89c701960a4411140db806e006402a80db03e65bc426d86970d3226b428e80eb1a260684099911b1195036e02a85190d2e00de00c812500aa0ee408d81610d36036c0f988f302225bc4866835f09b659fc25e850f0cce0684813926722fa0cd40df803703ae02949c596ac81b7036c2a982d101b6058434d841085a30154bf781610032046c25e80db0d36472400981512d8213649c780a482c30064092805502c207ccb7890cd09b6147433380f7204e499c9d3922710ae039a0b0c0550a32154c06dc66700ab006409286911162006408d869102c21a5406d80552c661f3202ac36f003201540b081110d22004c4c482d111050dbe02a86910e95036e00c805502c2049434981110d22472419b801306425b04168926701ce467c06d836e82c3015434881610d2a104648987c900250dbe9b786de85a31a4c22993bd0d9a02dc2ac416180320154092869106be004c19896c10d26220c93380e701b61b7c1e496ad2652504206dd71d2d59015602a86910d2a1b5c489841b0025015600c86c10772049442586910dae1b6436586930026012eb9186630c4218d4131816101ce468c80a926924261f0c16880db0f31006602a8121206a15f402a812106de0d7c08c814f0fa6104400c89bb0d261c4434886950af6012c1f288b50db602923fac2c10f3a09523e9c05500321a44208854d002614d43e444618d261092208c0190d22104400941b387ae06cc34143a1863e55c41d09168800b098400244118822006423087118d261a449dd446180aa0dbc4dd8d610822046450693af00610cee53e833b186510462088019005e1b5c20dd72310c61132208c36f06d601544dd80190d22198c08c87108033104423089590fea1f4c230805502420dbc1af8411002600ac0a780190d32106c05388e0923706cc8b495970bc1238605283cf135a178447047f58fa61044190836f06d601543fa86648fa7118420887d31236256611a801292370dbc01580191376210c00947d380aa0dbc1b586670d2e511423083528703088c1c0864688c30dbc208802f06d6118411a82170422199c3e993bb2b1a4bc447fc4b9085d1f4e1b7836b0822118411a8667005e1f22230c41108c223fc3e984b927751f4e23088ff09761f4c02a836f082204841af802b029e1a6420d89ad014b423491391ad204e43dc14f8857014923fe208832108c201543e9842f25e21fd62a595788fa70dbc230836b0c2d1186208802f08c21f2693396c10fea409a3dfc7d7175d1186208801906de0dac02a86670cca1a6434b80a7288a118410c86352e4626b4322d6990d5111861b7836b00aa1534208802f0cce1a5c34594450cca1a643058321044611849df958b13422612230d7230c8e565c94e89b8883f04d463a44118f7e104402a836f1376046420f801288230dbc19a805506de26ec2bd805506de1efc47f864525e210bc1af8259024204640a7836b08220fe4207851913821f9c230464580aa049c02a836f1376358408c87bf11fe10441af87c90062207c1f2840f02da10bc25d85191382191416e9369057a1a1c34e4645885e146432284dd20c2423495d80ab22f91186218846112121c02230c83d0fa620dc3ff8461285627ca230ccaf196631ec2308c9288231efc02a836f082226ec2bd48ff93760dac3bf866691ef049c42147bf86de01544dd8d6112b11c4609383311b7115f619a836e8aa71b24009436f80aa048481a836e8353198c0d4436f86de1a24925836f0e1a03421b7c36f239201542a985d5066e15f44eb884b064215ec207869d07ca1bb437784ed2496) (ReplayFast.packedGroup 6 0x199400181210a32006419f831f06422404009857b15a20f944c4433f802e00dc093811903fe000c19b833f06be08cc1f8906a86bf5404489844e867f005c0ff8665059b146445a41ff800600dc00c80170a32049c08c8db503fe0ccc266839b0ede0b320ffc127283e000cb68851900320cdc190833f0cce07fc8cf857b084a239c04684aa867f0cdc190801906161124511857a8617046400c81211c7d00de01b952486134d042b542cb8e26159a12ed699014d07fe224816c806f048400181ff006e0ccc19081190242005c28c8003003215ec12e866515a20f9447b82ca84bb14c424140378232049c09080170a32000c00c8337006e08e433381ff099a5034b2b8013067a4a220ffc0b1017607fc1ec403780060cdc08c80190a621754123401780061c3400b83092f3200da097c31d0f29034e40f8646818b013c8874037802e00ce18580190612175405440178032005c01991c926461a5434896328067000c1ec801703ea0064019880f015100ce1ec81f507a606dc00c9387063e265c96a8113268200cc01b844b09ce111c36f87310cc500de2b685bf0d121a545d04033a77a146c2b6401780060f4c1ec81b703fe02c4152800307a60f640db81ff016200649a08017009e182429881191a0a368406940178032000c1e983d9036e1e749a092dd10561d5457b9677018a5d14a44893e8007000c4dd8019002e1a4c019869b006e54040f985e10bb603dc25e85b90b5a1ddc689812e806f005c0018693006626ec00c936d091600da097d32b034100de0f985e10bb612f428784ff0b5a344c0d0839f265500ce00b8697002e000c349836b0cce00cc34d80132a024e3c36481250246277421340338066000c092833124b900ce1b5801700061a4c333835f0772489c19a8667204e063c8d6879b002647fc36496c105ba13648eb8521006602748464017803226ec0018037025e00644dd8003002e00dc3168699135a433400c835f06d60da44dd8003002e0f3c01b862d022a048c19a83310d32210c3f1868b0cca028cb46825d07420c5c11181a10c6a5a0c4b5856c806f000c2ac8017006e0f3c14442db8db60b6ca5d42898bc2176c07b86db0377136c28e4037802e0dac00c958f0cd6199c19f4017806e005c00189bb003204be09292eb02460cc409784228097098c47840378006005c348812513760dac00c811502460cd419888430d3219946d98f3f219a000c9b681f30662045400c812306d619946d98905006d005e0018559002d00de08a8123117d005e0018125002e06ec1b586670d82005c3318003024a0ee4144863100260cd40254017803226ec101800313760dac1af8019006e56541eb93bd0a3653ac2b693b10056005c19181b30026198cb6040378a320f2c1b78037277a03ac34a80190006045434480a3237223140d0436f8a3200dc3449512806f146436b874a80070dbc34b836f0d36000c1b7857d097200dc4dd836909e20062335c9bb0c5913c6198804f0f960464349840f099a5404278457d86de1a5c2be4611a50619ac8ff457d806e154c00180370e9613641e480190db64f7c9c742d785ae38d21b7c57d06de0da400c8611066240f4304457d806e00641af836906de0cd430f95d50af918b618580a886df00641b796df08410dbe01b8553006e000c1e4801901ee1d2c9ef93bc806f26ec00c8037065e137436642db8b7216d439d425d8de218b46b440378d9a1a5c366836900320dac4dd8003066200dc304868b06be0f3cbbc82c107921b6433286990bde0e8430b89ad2b3a041402385390bc20e1c0c580390e2e0b6c9e98e71016a5c8c423836f04c2097201ccfd72026407c7df8ffd1fd63f848778191007100de1cd80368d9b000c1e4836b0cc64ca43334261a3a6098488f4617a5ae34122fac1270999142653a859d148d137630784bb8de257c44d94471906213745d34003866a000a235c235074317bc0d9433f8a3206ea12ecb3303ef167463341bb8842154a0d9d4d908d600c2035c5f72079000e0358697000505263188830814f30442c98c0c8007000c00c806b0d221832035c00306d6029c333806b0d361a341b4835f00320524bbc81bb07964d0499881f7036614e42d6856883ef0a4c82d81f703a506ee33383b907ae0b042ed85e127021f9c2dc85ad097a45a42384149866226ec1af8019023209740dd958f099a16d420784b909e101ae1b580a70cce000c1b4835f00320524bbc842100d607ec9a080130d92076e95d97650a3901ae210866707720f5c160938100d50526198836b014e199c00189bb06d20d7c00c83b913ce04640a4825d0376563c266891b108e4eec0ed825909764aec3f38470814f1a4c0538369067e5de4001835f00320ee434a86890a120e8414981f70842039c80b91a5242a1e6c8f9406b8fce039c03540a780320dac3319457000501ae2fa806b008e0a5c053433f80060d4400c400380061a5c19f457d8dd617cc38f88911a0913be0648846867f0da4277804f0ee613bc027836b0662000c4dd836900320464207833f25ba1a4c26684b90cce13c622788b4867f000c277840f02320064298804f06d60cc44dd83b907ae4e043498667099a12fc25c833f0fce004c217844f019227a40c3847089df0da41b584ef09e21dc427ac6670aa513be1b5836909de0d7cbbc87f504c6)))) (q (q (ReplayFast.packedGroup 6 0x416401a8fbe88bf459c8ba845f1fc112ae28985e0892b5cac0fe85e0873b049c1ce448b824e1f6a184c30924a1120e2c98bd4837706ec2ed446b9c6209cc6aa444b87e24b4ca6544478cf20e1a213c81d1a5a09cc70644019ec624bc70943ffa6565a440d043fd823656921fbc5f90c850e9624a83f687430e841d28f5887b3249c7a4859717a5079e0f38626879b1a34a9243a587fa100479443a187fe100477f439f839a072c746439d8a6e38721c4cddb026a3e0a1b7c33f17890d7e2ce8f0c867f165c78b430bad0621241c44309a026116c92943018fae1b941ce41b1909a220456c85c503610bf624a890285b7532c23c42d78d6e4952118cf650b263e7a0ffca550b42164c52b41e99eae164c7c841db97f616847af41499e66167c7b2413f89f6520c2bc40d3a01e45740ab90da818b110c2fb9472814f30042cb8f9e80ef133c6ca942312bd00ce37686b70e2a13843434019866e47242d28003800600641b49034805b0af43479734803301dc001401787e215aa001c0190006005c01680a70e52472415b8032814f00b4268802d2392005c0018125063a5d5c05382392786031405880bf0d364cfc38680d281fb239c2cf88ea81a7199c36496ae818b0a9401640a7af3200b2019c8f30e520b6c51382d903e607fa016c02d0d2a1a640194037944a08cc011402d802e000c00c85d50eda00b4001870c805b175400b8003006e1f0400c86fd0236000c00c80fd005a120a01bc0330032175400b80030ed900ce0018766802f005c001801900664724bab8037139a029c18e869b047203143e3889f0a7a15ac1658504818b3904ac740a7802e000c01b83d3139a0064019831d2eae4724053835904220314b3985ef207a25da062c0332392000c18e8017006e029cb198358814f00644e691c9063a5d5c44f85312b1e40f49688615047900de00c8033063a472400b8003006e07e41e681e9014e5274ac7869b0472390201bc033002e000c00c83d5074a00dca3b80a7863a5d5c8e487c712ee227c0128359293617bc454813f0b6a1ec201bd58f27660a22019c0170006006401b803301a60f640fd80a8806700cc01bc0170006006438680a7006e1a6c11c80d90cce0314b2b835108425fa2062c0a7056e00de0018017006e27341ec934103f6175405380190666013402480d9018a1a5c11a846b029204a4304802d02061a2cb52849d03b61c3433296570d9224fa0a4c77f2b1d03161a88a0a814f000c19b80a70d36031409ec68f0279031600b80a70d3603141e68288818b029c34c801700060cdc1ea86ef00324d042b58021014e1a6c376870d0cce0cfc06287392fd10316ac783e51145029e001833706421bb437792d5002e006438685d5006e0f4c1ec84ed15b24bbc9a093312d4a15ac062958f014e187c0a48664814f199c8cf905b014d00de00b8019006e0b641e681ff862203dc4b84037802e4f7c00c401780061c3401b869b002d07d629892d1275900debcc8036827f0c749d09323141504be04586c30c2228fa01bc0170d2600da069d387101d00360068952806f00dc09780170006034c09f84d9123904fe3328003027e0134a21823103ea0f9441d844f046a08e43e7897c83eb000c26085530472012209fc6650462000c00c83370dde0c8406281ff0d2e047c3e78013088e247436440d3802e08c400c8037025e005c00180d3009a0ccc235883b060213d2069c0030602000c19b80c50d2e13d201bc0170d26005c34b812f027e0ccc06980370cca49743a5413f825e034c01b80170006006419b86ef06121a5c2b383d92e76199445a40d3802a00a405880bf270e1f944078699267e199c21389ea806f00640978003006e04fc19b804d01b20b5c0159779042e034c32186d30d5e21d209fc0190dde0c8c6b4813f03ea02a209fc16d0dda0f641ea86d3122100de00c8017000600dc02682d7046a085c108813e85af0ccc414881b02263412097c01700060064349830b046204bca2182d7003204bc3498121024e046434b82fd089e41ac119897c85fb1a6c48942d78462006419b8697024e03144ea8447123a130434d868d134e4daa097c449025d08c69c3869b0fc904be4ae89d5207900de19b86970cce05b200bc0030e1a006401b831d2eae472400b8519000604bc1f8823105ae4704b388977113e4b1216bc0190006005c28c803723925d5c097823125820b2e18e8977113e21ba118c31d07e214c481e811925a221c4ac9906b011602343b7866700d618dc36482fc825f00dcbab91c90006006416591c1025e005c28c8037239200641658665085e0464009892904721a2c11842cb803200dcbab801700064b04097831d0a320e6c2e8412f82520094097403780061c3401b422f8a32039c19e926083ff4f2400d9671089e13bc2b44037806e005c00180fc806f00dc00b801906be17bc0ff804d066608d411c94a5036507fe00c803700060cdc37782d725aa0d7c0ff8017045e047c165844914461e5a165c0370032000c1af83370dde0b5c2f7864706120cdc37782cb07a908be19092d50c06146430493c90d32011cb449489045d0d7e0ff80170cce004c21080170a32000c4c4433f866e467c190936e83ff005c0ff8665006e000c00c812702320cfc34c94a50fc60d7c19989d711ed0d7e34c94a509760cda19fc01703fe) (q (ReplayFast.packedGroup 6 0x100400485a1173d0026008846b0802214c0ed84590f1a16840048b608df30044aba43678df21e742f3822905da4dfc1b38e0290f3328c2cb8b468f3b1e7471d487597ca16545e2479d8f3a3762437c79d1c75214e2d08b468df32f945e28bdb17122fec5bb8bff2c7a121c37c88528f3b3e743ce8fba90db21b460e44f79d063a5462e8cff1af63a6473d8de70a5608a427b486d99aa356c6748b610f3a35123cccd4d0f32570a431ccbd19723074623913b22b11e760ba97d08cef0bbca5944cb921204fa0c2c5b1099620cc34e81851e6e28b437344cb899619dc8d444cb8b62132c1d587188ebb2bcc5948a7d16462a9458b86a10bda1d721ebc79d07ad21866518dc31f32387c6a28f9d048a09cc8da48538bda19721c4ce3d1f3e30041c4884982ea4272423c5931c2636b47af8f3d09ee3d6230fc9090c3d210e34b88ec9067031c06483ab10f10f1e5ef83c680bf543cb3f805e89a35584268955a903b0dc400986632ebe114480786931b5e28aa0aec8310b6e05720ded3df2d4a06f44194131940a46a409886b50c511dfebbf881c8463100411885931b86387c3bf8e8282a339740a88af290771c5cbbb8640905f14cc7e895790af520ae2938fec903b16c4bdb84d28feb130c4ef81ed0d521a9481f88fa8f5f07445c3477f9a8a40fc7ce44019c2636b47368d331eca1004504446b9d2a1dfc3d7846a8dc739b43718afe8fb72e242cb8e1e8ba72b74bbc85d28dd33a547188fb31eb2374c3bf8fb72a9e1bec18d86e888b32e242d08e12886b48ec91a843508b1146e28d8cfe8fa7237c5ff47cf8d1a1bb23e3c8d50f8d1f36346803c8f8f54c44e947c3ab5e4eaa3cdc94f0d7d1e667138e8b072637223cacbfb0b463cb21d0c6e508f107ae1d081ea89ef0c6c27b446b9f6e3ee47d995b308d63eda3bfcdd31f6e38c41898d54874b0e940184777921636dc481477386ae1dc60e187188edf2904469896d125a273c4b38a108edb262c502887e88831104a4884808ed3544c51d47678026113cb6047658026146422780708a7b14f497f46e39b5a3cf470988a71ea507c667f8d7b1d3239746f381f11d063a7437d8b7882ff16c40bf86ef0dc5114e22996c08a37335428d8d4e8a831a2403185b111aa1504269858718c63fca0a8cf211c06367c4538f0a80bf054438d80c700bd0a8e1518f788eab5d8c8b785e08e974aa499a87168e532c5c2ce8a628e3f0edc262471195762ca45498aa5159a40fc59344ef89de3a52376cba727be16dc06493528cfb19f411146e3936a162236dd68112d61c7233cce3d16523a7c6ed8f83114e3ec2096c28d25de04b2107c679041d06feb40932b037e1c6a366ce5d0b3e39b2361cb610b2e3512277c4ef1f4d1abe29e856126ce1c62335c34b12d119a62e39668896b41448368fbf20ba40dc25a907a89af423c8368fbf2112420426b905c8c870fac4174385824e0e142bd45d5937a27ec2ea87268c6f1c0441b87ff29065134795859f1eb518b628893f28c4f59ec97d850c8c3f187c2e1462588fa1d2a2e9c60129b50e9643e83a485fb0464093803107d6122a0eac2fd0af5072e0ea81ca89e3277c26186a91a6a1c1a244cfd109e107a624485d30c4a1c1c69a81e88c4b34ac2c98d3e8913187c37084888c3f1c04a4188370ffe51347ca85931eb51846aac859323251826b45951b2371180e50289928bd753a4ac481830f8d175637994828ba3189473445bf8e0e079c08b8d350b731d942d0859317c5045e2dc85a10b2e349a060c117018116ce6388b748a4f1ad405984adaeee1c5a07dc01101f65e2c06a40fb92121c0441b88350f4203543d58571002219a4b829701134603ec5d4417782ee557a14dc533024a1b8a107d09b0e2d064e29883310232049c0cc40fbaa0a5efc0c980fa82ef1aa44ef86a502ee07b2060c1a516ca243c5b780c11c360a6c1078a58853736942cf8d96841f0c6c1c994aa834b1a340084177872656f208bc5bf022e2af437b81a50e0220f4420872d0f7a05dc6ee859f1bbd0696700859f1c2105de0bb8df519ba165494b88110b66381a0bbc5930b3e336c2f58df8822f004408b8dbd155216c406080b31ade20dc41e88350e5a1e8455986f715ca05dc7268ac11cce5e845008391095a5bac38d41778b3e149c2b58e56822f00443348177022e1cac38080c1106a1e840d2859f1b563cecbd58afc834b367457897ab1e1105de0c78707106e20f441a88410f561cb43d087bd02ee069449d843d198e364414d92971b4e12b450041a58dee0e4c07d95bd1e0105de3d5818f0b26167c07d8e6f0bd6331207dc6f72a0a0c6c50183932f7e214ca5595bd034a03ec0bb8769041d16fe50d89a913f21c1c41b87ab0b7e17445be85a31be917462d0859f16f516fe37b950507265efcade819316a6167c5a845b996a6164c5ab45b58b3238822bece270b3238422b5c5e52f1915a66f185991bbd156635a85f71062536a0e5c1cb16b114de545859d149114860ea81cb17dd146e6748a93114e34ea277cb1f1ba638c44538f78873f0e7c27781d517dd13d6288849489db55c4276916889e3056c46e44ef959a0e7c5cf44ed818e0a3cb8944e78396038a26cc8611eb91346a998726897312e434e441b8dd61b5432384e511aa13642ee438987122ca214fc41b23a60a7c45944cd9fd2) (ReplayFast.packedGroup 6 0x1f94001802100121bbc6c58321021e38740248bc70d1a1a4c149865f01be2184b1e83230316053c32f838906ce0c8414980031046179c35286e919aa356c37d87f681bf008406c80490d1a000c3f2800906421bbc70e810f0c3d012606c87e50006002419086ef1c3a012206cc00901b2037c0d286ef0df25c0cb6189d508b1069606c86930012043c06f801107b20024087802101be004432f830f06420a4c3778d8b032e0ccc090873f2a921a943e941978662002206fc68d01b3036420080d900121bbc19180df2d0a0234a9281778642075206fc0d90d1205dcab040d98042002408780df002226f4261887910da0364176822926fe075a06fc02100121a2432f830f0642043c0968333160202ae82d86a88093043c47640218d2e0124a9280090646008400183210fca1034472404980120c8c01080030fca043c3778321081a153442140218d2e0084345840080430024199869100121a2c08783e706460c84377868b00221dbc70e89d70cca23da004c0090d26008406f95248013002419b8021009202ac0cb96ff044a1a3426541978d2e02ae05580498012012419b87e500060084090897d032a037c34b84131226197c08084550a1611ea0cac1692de904064be87d707a6216c1ea40df8012008419b804d044a037c11e821711ba134206fc04900120cdc08c804d0fca08d43f188f88093008402480df01f71a4ca9240df8092008407d40498092008400480df02021a4cab041858402458419d90a6820300240108049032a037e090830f01be197c08086790a361c140ed410182420c3c100829b00221244580955f241a41e48ae8f1f032e439206fc68b00221a5cab040d98022376474e886f17fd012602480210d261a2420040ab80425492024c0090092029632f924a80931a5c0048b010d1600e2010c009014a037c00187e5066e5d8401085b1274a0612010c00901be1f940018021274a27442dd873b10cd008606f87e5014a00240248a0b03f2008408089cc8093029432f87f30012037c19b804d047a085c489804901b21f9400181210f9a55240c4869d20760694b2b80ab03e106963a78fdd03f60c42055c1210155037e09980df024223b40d283d8836b1f0c2ec40df814a0024245891301be1a4c3448b010022127440e836f0d86130c43c84f514621f4c17680b7204206d206fc48b00120294505804d047a085c01389130cbe10c40c480df207510c6052865f061e122c0048913281a0134aa48013206a1144b2b843100221a3421284348917002419b40a58012029400187e5066e013411a839d09560e5c094848b020e1622255c1f900422734348810182020ea41d595012e51122e05280030fca002419b8235073a210a1f3c01124450df667e8ce71ab21d1466940a58d2e00243458691014906d69039069090e2022052cb01026600e6187801106de130c4ef88790d860bdc83485951011002619a84d3001219b4bb980a50d26549433689bb00721a4c344829b121600bc1f3848a80eb2a2c6a48d3719960df4670405b8e0220dc3ff8229296a52c45fc859d1f5100e6349866d07ae000c19a86892aea242401c867d00820e1436c82628073242433e8b010fe657641c284d10e0220dcaad822900ae0f3c1e493d70dba5a34369871b007257d4a0382610956016c542405784c605a403a934708da11cc3f580b90936173402b825f036a474233ec701106e204c0e4955b0cfa1674ab7467d995231e461e90911935029600484d30cda0cd4bb983d70cbe02944fa8385a3ae46b4b56825f27ae489a052c0a500120cd43369773070a511c001438581aa19b41eb800313760cd43468413070a15343a59098814b134c32f80090cda0cd4bb983d7000626ec052867d15ba390c81d804112f119f608c812705361a740ea815b0cf9029600480a52a490f5ea08825b05c60f5a1b3c367163d02963f9812709a62c0432f8335001219b4bb995d9108e556c8d680a5211a44fc1148169268e1fac8be80b901e217340c895bf16b1211e2a785910b3631da336c37102420aa6a9281a52dfd075e71b8b891c0619b46f341958d120042004c4d3032a00244dd8003274a28c415481d690132f940488f1689571ffc2558fe72856355a255cd1d0b2a34fa0cac33509a60024bb98003137612ac0ca868d0f9a174a3fbccd51ab633a4bc688092c4d1ba6b1e8229108d1a9619d8c1d188e09cc864461f8c3e045c33882290b8519c633885970b42321a0cac4d3001226ec25583352ee657640ca88ec895716c44928184832b2c0432f80030232049c1ce8185005e1fcc0c4903b032a02940f8436797ee3e4c71882a3109107c619d8c83183a47f45a3419581560296b569411014906260b484ab268d02ae89f908d032a02ac0f68a472ea62ce2004c37102d60484031800903121a2400881f10dd221e41b3886c8013048400488ec89a7134c3f788630006134c34b8691082a1a2cab0944513be1aa435289fb0fee1c9a431c4d306e204843cec68b08b1134e34b879d10c61a2c3488833289223b42d884d30b16138c8d44863800626ec19a8119024e0e743f1868b0e96088c429c25b2a3e3bc23cec69706e205ac090806311d903eea9280fb2dfd05de48481768f1b218c65f446b9b963eacbe88e2888b30044b7f4401802255820edccad0b3a2d1a004c68d0022))) (q (ReplayFast.packedGroup 6 0x21d42d1833e81b3006c34d811701b2549208bc01b001203bc0018117140a2eac0bb411780361a6c06c88ec81df1a3c00840d98036002434c868f0022000c06c80ef046603fe7e8840b288903be7e885330d361ddc4858331027a0c1c0d840d98d1e1a6c06c89ff2ab63e2473e86f725320c6c41b88350ffe090206cc69b0d1e0044001812118d255240778375128a229442e89e5117900f646d886513ca23ba00dc009007a000c3f2801b20824ca43568651038a221a00dc01b022e5bfc08b80d9007a1f9400d8009032e03fc4fa89a30af25c1427d86f725323e2c18d88351be65e4c69440ff800617bc20c81a50de221fc41c80fe834b10643268c40832f006c06a8117801200f43f28003175605dc08b801b07b105de2d896c903f612a208bc009007a1f943f680d9003605dc0cb8717072219c45b485c3022e55b40ff831b29563e2c6c181350905065e00d869f030b19c45b481170b721bdc33b41778036210a07fd7732ef1036601e801b0012029c1e640c58d6a17dc0eb40a78d6a1c5c05985f70fca000cbbf87d50b6200ac017843f0582191a01ec01b001200f4344845920821a2400885b107b1027e3289540807b00f400d82a8805717dcbb7812d050e5aac0158542807b006c0048133007a01ee00883d8807b1a2c062401b8012006c82093290d5a5c240e2803d00060ea432881a4807b03fc00d800926521a4482081c52eee0edc06582d9007a1734b1f812106e259fc0c2873f1fca194481a403d8242006c00490410b621fcc99481c5076e0b6406580b72eee5c2434886ad01fe0dc4aa484f50daa01ec01e8fe512265d84438403d988e2d1c651833b02ea425a00dc0ff01b2002400d803d00061f940f881d52ae900f600d80d901fe04841878371040219e428d871100720bbc1cf9150807332b46198c471932229c62e401b8012065c06c80ff003604843a58d7d0fe605dc18783712a921fd401e86670712483401c82ef19d100e61c4920d05ee074200dc0091afa5dfc06c85ef014e1c5438b883b0b7a5ddc32683b70c8e02dc226977b0036027c19886970071029e34f812101fe03643a58d7d0fe605dc0538711036a2ddc66a84e71af506d605381b50fb5074667f8e9d05de47720dad7cd0d860e4caf296132b8505de1878c1d197a311c5a3913b194609cc0ba911681b31a2400480d902ee03fc0da81da82ef1ad47be85f702ed06d635a868b0bee149c415830f0c8e199c21f8467088611b4a22976f025a084c09081d081ff00240da801100061f9407f93290d5a19441d583a9034b140c36f83c90e762574221891081ff00240d281b50022000c3f281f101fe07540fc869f0e2a1c5c1c883ab0b9a110c14d82270dea36c42ce8b6a844f089c1e3429b8dee00440fc869f0fca1c0441a87a11cfa0c6c1a0823f12ba191a0fcc3c703f2089c6d885911031089e1a289d91f1107e637b83c70e0220dc73e86f703f216442ce8f8913b22d5a0fcc8130dee3e242f389d91f365e342bb8d3c83ab0a6c34e8127091e1e5c41740ff801206940da81f90d3e1c5c1c881d501fe1bdc18d8701106e1eac1bb822704e60722113cca90b3a2d0a0fcc009034a03fc00481a5036a004400187e503e207e437b8701142e20dc40981d5044e08aeb8189d5105d089e7c4854f0bce19bc2c88273182107e6652859d167d07c63268419082a575411a86a6836b00240d285f70d6a3df40da817780061c5438b83ab02ee17340ebc44309c23dfc323417782ee23720eacc3d0b3a2cba0dac68900121ad42fb85270c8e20ac34581a5061e199c21f8467088611b4a22976f025a084c09081b503a30dc47f241b582420dc41ed41a581b200440cbc0030fca03be435883e81b31a2c06c86890189036635a8f7d0e2e5dfc0018bab1059031605985bd0d6a46a438b85f71076149c1db86670c8e0b7c21f80c48013002434a80ef01b20024095c69b244503be09580d901de002434d89f9174624644d4818ba53254dcb13412b80121a6c06c8950821f0bdcbc840d980121a5406c8009021e1a6cab0410f80121a64077812b1202043a095c0090d361a6432f80d901de04ac090818b16ee168c6cf418b86e2062c8e282450f29062e12c940d2d7504ae65e8cb9196a32fc64185e70d4216545178ca318d2004a06cc0090d2a0024077801102421a64480810f07ae1a6c00184571212151432f805f2fda0364aad8a171e3e27fc4fd92990bce554441b883d0e065e341fc8813100608ac11383e12862589c4b789f10a5a148a06cc0110242017c34d83d701b204ac6b240d982421a6c0c580d92df65f120c5cc3d0b3630da087c69b0242000c34a87551066197c093839d031200bc190823300b6043c15e827b0dca06d2087c303079e040637285e081df1a3c00440d99c46385c55882450e4500ce0198e2880b70cdc119857a809307443d440339d1a3e346568bef02ea11aa010c3712495002600486ef0646008406c87e5009200cc346805b01aa000c34996850cbe037e25b83ed096611da02dc1210d26275419881012e0602dc05a80de80670124ab0804901b2002401995250fca000c20b944480670084024803301de0f1c354890900b503be484867c81bf25f47a1403381b20024190812d00660084344865f00921f943778d8b108e065c4408333233e03bc39f404981b2) (q (ReplayFast.packedGroup 6 0x29e0a580090032016432f869d118e04ac09290f711e2055c2bf89090e0220dc47888350f421ffc03a89170b361664a5a8d1480eb242403a80a7296a258a0abcabd015214bc09a859f1bed029e0538dc48297002402c81250d161a444788a3d122e0bec0c5896081b346e42e0876880b304cc00cc05900120494add800901b2055c00c412b822a053a06cc00900b204944cc407791e607cca5d8bab0a26144428087bf119e4db438d86b90621016600c800900b2000c03b80d90132363a03bc14b0012016434686970d3605b4092807712be3cd4114898280ef1bdc380883702ee257c2f3978d102604ac2bb807682ef22bc61c416d8032002402c815781b2000a0a5c0190012016434b800301b2049426740d983e6230a062c6b501661c5c06294c6814f0c6c05340d18b363642053cf711f422054587405980b23cfc04cc1250011016604c8019000600244798203024a01640de8bab2efe52ec2de877b014e1a743568651169d0166004812500b2034434a872a81a3002400c8099024a0164068800311e6080c48481f301b2478428881e10d1252ec2dd880707221c0441b88350ffe1e840ab814b0b2605b42318dbb2dee364a0b6c31b2f4e0d0c58481351ed1052e3d587ff02da052c663416d82da118c5148da482db0c6cbd38343084e0dda0abc0c10b26327c63b96f719390366004812500b21caa068c8f304062424395868907821c0441b87ff01a22b5451486a281a330e42c98c3a80b3006400488f303e6000c36080590d1e20cc4fe809b05724db41d4830080b30264360865f003200244798203024a034421e805912124a6441b87ff01b2052c4c38d1f1a3a34642f285ca829734ac6938d2d2aa615aa06cc611296a2dba02cc90901b20162074cc0b0b3e303206cc701106e18445b785e514025e342a380c081a32af4b4b80d119b6167c66e40d191e6080c48481f305de19dcafc869f09d652ec9b9967f0b7616f406893b52d9a096c06680e9237a434c8ab89a5048a055c55a40d183e6344c0df81a081330064001800901321a642f7864d024a1f940d286f107de3cfc378812501b204142a1409980120264b0440c198e6165464340a999ba37d470895ef1c11026600c89010012036434586990d2224240928611087a1cac04c818b06e50266b4b88f518e632346068c25190e32142f684870a561972019c2f7244d0066004811b003200240578033024a1a4c4cc40338012006401981250d3602bc11840338012049400c80af133100ae2fc83ef0de205b421f83e503d648d200cc68900320dc400480330bee1ad429381770c8e3df422487c080331a24004812506e200642fb86b50a4e3fb47be864701a210fc2218037005501ee01c867906e20c3c13b851a8033002409280190d1a3cfa019c68b0043197c010401986e20024346868b0d1e049432f830f018213dc879920c8013002400c803301325ee403d4099add2203c0548369016a265203dc033003200240e080990df100ce00c80092dd200cc29c85c10d56410438c807b0d260eac34897bd02965c1a03dc0092f7200ce00c807b101e01ec0048033032d01ee019809900f503bebbc83ba81331a2400c4033803200241a880992f7600ca04cc015016202ec05e94a30d12203cbb4934700220dc41db898d12da255c1ee889880670064004853100664ca43568ae912ba40f43238321089215ea019c019001214c41a88033000603bc9e38689036a10b404c83510362285a0daca350a7a35a20d8c9ff0e4e073c4de403380321a4c004835100321a2400880330b3a21d200dc21f07750066004801b000606d422281b100324f1c9ab80d4837b0ea4af041b5803600244808185000600649e380d52f16057a0cbc18501a900660cb80090036006400184452a4a06c62db8185294615b20cbc00900360064001812115a5006600d8009003224040c295608033002400d8901030a0064a924193929a2cda0c2c00310624f7c2db82e707561b942ef9341111900661a88f1f2f760d4400c8a1713fe1c9c0c589fa803324043478003024214c4ac78a0d0232064c20b82470031057e29c85c12df21c6417386bf068e138c582412b990e166464d40ef800614c40908127023216940af40d9a7be0eac41882e7000616dc3728bed0bbe1bf4ae4401b8012006c06c94a92ac9036606c801b0256002407796ff02424f1c1b882010cce4574290872882ef17dc35a85272c3d04f61778cfe82571a5c06cc01b01b103bea5480088037006c00480110bee1ad4293868b2c3d006e00d800901de1f3c04c40ef80360366004956106a2488a00dc0ef0012006c376801101335eecaba401b8132006c00480d92f1655d206cc0990036558204cc01b0012026406c812b2f1616cc2d786f70e0220d442087a10f7a0df43cc95c326ee0e4c3d7412b8036026478f40d998b631146558c3107f62d1204cc0092f72036400d830f0012026406a85af02424f1c34583710cc65e6a04cc01b01b21c9c0f68e7d0132130a06cc0092f72006c3388a170036002409093c70d160dc410091610cc6457200dc01b00120d440de83d880370024418869f037a0d440c2400981b2006c00496fe807300e453e40098012036400d812b1fa208acab0412b80360364aba401b827a0364095801a827b006c06c869b022e14cc4c58278822f) (ReplayFast.packedGroup 6 0x5e47898003270e01dc9b685bb05aa1d32008c009001e00ac34d80108057002418f800f1e2600ac1588009063e003c789802b04fe4b8c16e836500064e1c048953b01fe0e5c02094e30b8a1ec44458263032616740314091863e4b8c2fe916880c72cf42d08c8880bf098c26b8b471906024460e405b84c6285a015c009001e00461d18d84801f002418f93870056003c3b18181071a0854026887f10fa4ba4a7a86852b8a0fd2007c0af01520044b7f809900c600ac004831f270e003c19a805b081e5112007c0990d2a02bc031823301520044007800901b2048402f82010cbe45741cf80a681b30cd403140af80124e1c04c8063046e00ac119887d063e16c4a8b8587056200c424980ae80c7002496a8371005602a400889cb00c5026605480110056002404c80d92dfe54ec9c385b10e320ebc3c585d880c705ac03196fe81bf0c3c10340d9801e0024015963f1395034636880f90d6102a6347868d013302a404c9524815304cc01540998056003cb1f8098801f1a5c34584010d1602a411c823b00124e1c015831f25ce060c3988235063220e42d886910b0e124c00780af870e07741d8400fa5ca003a054c00925aa0dc4015816b00c6272c3ce40819abe020474f409980124b541b8802b02d6018c4e595248103357c09e402b81021a6c040868f00560044abd407d8d1a028a03dc5f70d6a3fb496b8646805701ec004831f00321d8c9c3802b0d2a01f2015c009003201ec18f876302f200ac34d85550d1a36fcbb0801102a635547dc8cb505de046c19a8b1f0546432a015c009003201ec18f87630b9205e49c3808102460ac4119868f056e0e1c08a8011075e00c409283350356026440b802b07e2199c32386e50e2631f204cc65f0d9a5e6c0a440818012006403d831f0ec64e1c03ec913024a008c96392d080f71a5c00c81250d1600444cc407585420cb4ae1403da9c257a200cc0190d36002418f80e100321a34008803d0426272c1ec405f863e4e1c09381191b7101661de94b0807b0c7c2764019803204844764039827611ec009401980120c7c07080190506004408b401980120dc496a831f01c2084c276804d00f90026004811b0031008618796570f19006600c81370012046c010869b00b200240108019007200f400187e50d2e06f403a84090e9601ecbb0814f02460cd40ca88712742213402f83ab1c5e1c4c3bc92f503de4384b9c841d2b7e188431891c321b247a4806924322b648fc91c82c9034e1c8203dc0090032016401e87e5000600e4010874b0812115c0de84a1144a205c01183310de2088c02f86bb2f0218f404086e700f6161497a40818b8e160c97a80cc80f719ac2b890f724f64a0c468928c80bf1c5438b85c50b064bd4467405980421a6c004811b00421a4c34b865f2d0e0084349803d00061a5c32f80df00b20cc4925405980120cdc0108693003200f434b865f0072017c87b81230fca12842b8818f250601642e2874b23fe532c93d91950fb24d3c03d86eb10fa160c111913f04b60b8c0d693dc80f746b4092858d1b1606741c2908d053a083202cc7e50b0e1bac43e88970e2a547c111403d807200843498019002204cc03d40398d1a0086004811b004100b635c86b70199008600c800900721a3c06c809900120494b4e8009003200e43478081015e00840de814f005a009c00a80b12d860dd412a93470dde00f4b3b82b7066d00b601c868f0132002400c80af024a016401081bd0d2a00b435d82c70e0e20dc41e872d01a223c44b0869f00061b1c36282e9015213ac16e971d291e0af49da847e81a3204c34f81250c565e0447880d112c204ae36382e904c64ed415e826d0afe57a417d40d1846608dc197887e815f026400480390d1e0494008969c80430264004801900721a3c02c86950cbe00844808125015e00b638a87170b8e17141d482c70f621f5c1e5809b056a4e9c2c1802c815f000c34a951f11e202a4913830710be502c49b40a9a3ae097c92583352359026601c868f003200245028099196e1dfc5d580028133006450285b100721a3c0048099000607cca5d85130a021efa04cc0590012006401c86950cbe1a3c040814f06e205fc0088763024a0adc86d920d0d9a052417b833a80b31a6401cc0190012016401c85c10166036201cc0590032002405780a9013204cc068837100221b8c27781510a3600e420182292466467448987de81a3000c3f28907037a1a7428186ad0ca25e945a740a98012006402c86b523520494b4e801900b21ad48d48009015e04947be85f70d12034400181bd0e2a1c5c427839103de02a40958647087e28f494c831b106e1eac1bc837702e609b4bb6890d00461e5c1ef957882571ad438a81bd1efe0f7c71a40a9ad2e02a42cc840681a31ad42fb8371061e149c41586470cce11b4b3b88f0815f002400c8125015e04ccb4e40af80b21a2c00481250bde0064348812b015e000c3f281a50c9a10643a5887f0de208d4292841107f201d487b91ff0e0e20dc47887e90a9202a40a580d11b45052e6c18273096101d65d58cb680b301d40048059024a5a72053c75d164d01d6004801900b2052c053868901b20264478816d12121c0441a87a1106e1ffc03a857f0c6e08a40bbc59b0b3234520b6c9090e0220dc3ff83c102ae28a47f38cdb080633720abc5b51c15))))) (q (q (q (ReplayFast.packedGroup 6 0x984ad0841c80b345c4882905122ce451c3a4917a80af00248e480d3063a006c3b081270232005c041880b0a66207c46682510502127434c97a304da1fcc9f480f90696016c9da9035268e03c403f80cf014a1c5434f87f30c4208040b291611caa542c1c2805700b10596882914b228e45548bd9175035e131c42840f98ee20d7201ec4eb28ca1a7c01e40d380120c7400d8761024e046400b91c90106202c299881f119a0944bd1827b11925dfc00781a52062033438b841b0a26065a041c08b010e02c405e97c08037005c34d80170d320464004831d01a603e4004831d002e1a6406980830cbe046419c91c927d20804347801b030a15340a68e4105ca0ecc1a480ab0ebe3fdca6f893881f30cd4b3d850529260316063801c81574ed49eb82bc8107005c34c865f024e0464004831d1192053434787e105ca0ecc06997c70eaa06942a68505003616ec72083352756537c15e4017824e002418e8083015603140b286eb002e0cd442a401780120c740558761002e0314417816d0e96020c0b286eb2f320c3c09381192f4615ec9698087016202ec9a385cd0e324fa41a480f882db1a340624165824e0464004831d0de21534abc87a70bee5b140098667138e12e421740c580120c7405587610106005c0b686eb0a6603143a5816504a25e8c19a850c82cb05942bd40c5849a0314333416d8156020c00b8009024e046418e86f1103617dc0b240ab81060024bcc801704020c3c0938119063a197c06993b9015615343d396c50866489c813885722c1034e32f812700120c7429a854b005640d4054402b805640ea041c0092f32005c1008119063a1a5c06987612ba217bc299868b01060cd4398850d0176001c0a6973910f621a4449885d110a259c439408380120c7434b80d32ba21a2c2998b012f321d2c04140d3824e0464004831d01a612243bb40d38232002418e80d30de214d40b683350e622554286416d8232002418e80d30de214d43459799030a1d2c9f4814d05ca0d24111816d0af5034e00b81270232015620287e2802f0024bcc8127063a2324be385bb034a015400b87cd2ef6004c33388ff2d81005e02a80170266034c126869c81a7002418e801700aa034c37581270d3a0024099831d0ec25e6446497c70b76125c0d2830f121a3dfc35a9029236251940cbc3910bc2071c131887908ca130a069c6f10bee1a7202ac6970232002418e80170ec204ccae883e9024e0694bcc88c9029a0154aea83350e6202c40fe80d310f61654442405596020024099868b0e965e6430c8082802f049c0d280092f322324be385bb02320534099831d2996065c32f801707d214d405340178cbe002418e94cb0a9a005c3d38054802f2c0400b41a5831240d2053c47d014d005e32f80092f320c3c0938119063a1bc42a6850527720fac2128017275612e433a820f0bfe056c38b905b2ce6037c51041978d2e2c04004979911920c7408c814d0266049c0cb86eb0d161d2c1728083066a2094286419780125e6418e86f10be205b43f14193a0b61f9c51041659fa205920c5c02700521802055cb01031601843bb80aa83171bc4202815a830b031c1da84c483070094014854282ff1ab482086410c8e19442d34083861e1912036d03b0087010c03640718cc6004c038970f010501c6210866300e2004a0bcc7c70bbd02ce05983df121905b6278876e82d71bac18e850d2972095a0b2d56102a7285c4fd955b2c521aa20a8c62911d9053e35485d5142e08a4aad414b9472190a0a4c1c306b904f6100826322c2074c8a3914f0532455209dc65f061e04de8d691ff244e475c14c825f03a5045e00986670f9103fe47e801281f35a6413181c880f301e40d440d9922608f43ef860100861a2432f903b0151029605a952e8133250ca6f4091a6d25962036d75f00574d1c05c80f10055018e8b0917c808b59cc38b402ba99611da00cd68f26be1d1c2f04017808a05bcb2840118bee2fa446c400f91920f0c005918c8013006408d800f0012006418f938702460c2c015806d0ec60dc40088233006e20a400b40118012006418f802b00da1d8c1b88115001e57349c382470dd614ec37e801101461a2416b976f014900ae015801900124e1c007812304fe20a418f802307e204546b4402b8032003c004831f270e00ac1b881850746018a03bc55f08f100660078009063e4e1c03b80190a721704a718091071a060c04c81650ace0fc426a4099863e4e1c1b8968325aa15bc1f888708123002400780190b8214e403b831f270e09fc048856707e22162048c31f0de20c2c96240198012024403680188123002403b82830022024437c4077801e002418f938700ee02641c680d90a72060c0b2824725a90366004831f01320382057c55f0c8d02660078009063e02641c180af0a7217042c786f10d0a4c32057c00900ee0d9400886f900ee003c004831f270e0a2c170885881531994053c0132d824fbc2a940998eb2002203bc009063e4e1c03b806d071a0dc496a804d01c2040c1cb8533048d01de0078009063e00ac1b892e307460794a71402b863e4e1c96a804d042620a48d886f1048e17c44a54011801e0cac004400f80120c7c0078f13074600440bc954500561e1c156936c8057002418f800f00220e8c01580638146111c38b402b80120c7c00780110746) (q (ReplayFast.packedGroup 6 0x17c0298071088a0eec055807b01221bacb5f807720ce04a431584372a21024600884452c3e1ce435e94df08f101ee34d82bd1c8a0284075847880ef1bac9cf93810e2d01c610090350cce45f4b56916080a7472404193e92ef20c749ef88ad01de4e040ae8829008e0af402994df12e101ae017801b002e004403586ad0d02002400890410d5a018c37591c928ae080499486b3063a0ce400990350f9601c49c087f925ae1b24a93875e80e315943e8406b8022002418e806b2d1617049f492c527021c62035c02f01660022031c0af2cdd017e2fb86b52c3d00be00491c9002e004418e903d0bf600bc09381191b721a54041402f8012472400883510402005c18e903d0bf614c4035801b02b20184093857b01625284b479347008a23040174059ad322882017c667278e00ba022c087032500be0a9876e80371a640088009063a005cae8853907361a448e486970b7e488a00bc01b002e5de4b9f401b802e0044004831d207a14c410e80910089005e0088009063a005cb74801b066a0d541ac83a7028e227c81e97bb0a620d44349868909361a541008217066a0134123823d160202c4b4786150c1e4d1cb2b916120a6239a00dc0592ef22b7401780092392005c008831d00be1e3c30080150082013c023966f0036018cb74820100e21d9c474848080e302b433180a711d201dc38a40638022002400b80ad0d665ba402c802f00be1e3c00a80cd009e010428b80631002154a031c011002e017c316866280bf1a4400b4059802e1a540088351002e5eec02c8693142e556c26882290d51016600491c900220d44100812702320c7481e801711821f8a017c689002f0044004831d002e00bc0268335046608e41aa83590cbe0ecc44f903d06a21a3c300802907e20fac02c869b00a90166298880d08fa11dc078855c80ab40d4166402f802e1a6c004805f005e018c3c780412ef22b748e480170022015402d894301320a5402c40638d32005a02fc0170d36004429880170d320d44bdd854d07f255843938a012ab500be34780178022002418e9799061e005c026833506aa0d641d98147113e40f4298835103ea4ee4123868b0c1e185405880bf268e147c35f96570d921204862924e802f004400b815f005e0024bcc80550cbe018c925402f802e0044004979900aa00bc34b8f3e80af4ed4b9384c080ab16dc2388178805f0024008831d207a0d4408c81270d2e015200bc0092f320044345801700c64fa200bd799002d006eb2a86af06b9005e46485b72f8d00460048017270e0c743398761075a5624084835d04a2561c1298011051e1a640818031009e01049948117003253cc97b86f12ad618bc23e40198c66476200bc009002e00640268335003604a44bb810701b61a549dc401b866a013418e811926ba59ea00cc009002e1acc18e801b2ef2006412b934d2651006600d8009002e1acc18e8019005e41040bf8d0d23561a54004831d26520ed400e835902fe41048e486b300ae029434985f726b1015e18693b7027900be00b8695002e1a4c004831d00365de402b8019002e00bc3448add1c8600248e486b3063a1e3c2e980412f4a04f4a65830d01ee11e40384019802e1a5400b801b15ba0024b8b831d119200741ac805f0d221a4c72191c90a824b1c37886b31a1a1ab48208019026e027c36b903501fd017e00491c9002e006c18e86930a8200bc34485d2805f1a4400b401b802e1a4c0048017063a006c994934d0012005c00d9329076a0c740938119239205fc40f80b103fa230200dc009063a005c344877702324724359801b04ae009c01793270a961a4402f934d00f5029e36980d080f70c7438c87170ee602949f393b70d96029a02fc6b3063a2324b8b807b2f8e532c3a894c101fd006e0048017063a1a2434a801b0eee1a440a795608037002418e80170d121acc4649717003a532c34a835d05220e4400d86eb00be01ee0b48a312069017e34a8b010d22049c00491c9063a017c2a683eb084a14446b3405f8d2a1a4433186d90dae1b2c518969900be098c0e38465180d006e348812700120c7437885350a960694a608663014d005e004831d002e2b7400d807b009a0cd409489770596227c01285ef2d660d641da83b3000e18bc06280d30ab6045a069c77908fd031656e87df08fa045a03dc07b0d36002400b807b0d2e1a348e480c504020c3cb7f8ba90af227d4b8084fb2c520bdc29b81cb22a903160998009002e02ce8e485bf07b101ee004801b002e2b7418e807b27d20d2405995250c521c5c9639368816717dc7bf83e311b102a62fb80b30de101ee00b95250012005c0a8868f0012006c00b9779063a015c03d81512a4901ee059807a80af0a3497780568037005c004831d0036013419a8129113e041c282401b80361a6c05440638402197c1c280628153005cbbc973f0012472400d80172ef202a41498697027502a6346801a80b7390c32f84810151016615e8699008e1e3a02bc0c506b9006e00b88ed0266549200bc0170d36002418e801b0ec2005c08c8057066a08ccb3d857b000e02c405d814d0fc207f4b9c887b0b46217202bc009063a006c3b080170d32049c08c91c927d2020c405881f119a14cc2a582512f461fcc140827b093a034c02b82ab27ae026418a80b5017202940a680ff08ae0804079805922c2) (ReplayFast.packedGroup 6 0x47240078059000e049434b969d0e0e20dc41e88130e5a0bec4b08917094a035c3b5811c80b31a24007800700120c740918115024a472408d80592b4a056c378968b0a7e1a2c32f80730d1a10a2039c009000e046c18e8123005601e202cc68d00b101ae4c1806b045252d4ae584d880d7260c4a3817b2bca20444c0869f038e023c36d81a080b3001c02ac125001e3cfa00dc0bb00a9003e0038009063a048c09291c90236232400d800f0d120164502968f0316015437891f1030501660038009001e1acc464879f0ea21602007c01b00122324003831d0246045419b91c902360c3c32f8055001e1d2c13a869d029a0b941d983490f1601642d88603104e42642464059800e006c004811b063a048c46491c9061e197c02a800f0d3a045413a814d05ca0ecc3c5833706921d2c99592f9268e033406f85bb0e2a1774b12819f0982416c1fc8c17183a280460a4055811602c405e80bf20ae4d1c022400f863a048c08a833702b600bc101800e805f46a4bec887f255625ca007c31d022a046c091815b0de21a340928265025a090c3439659001d006e348868b04ea002400386910d160c7446481150236053417283b302461d2c19b83492b4e180c34b801b000e1a2c004831d02461a4446481150236053417283b30e960cdc1a495a70c060e4434b81252392266438388410f7a36f43da872a8037001c092801191ea0302003c00900220d84960831d005e006c991814500aa515c0ac805909f20cdcbb4800702e1016699186912c665d3a02ac01100120afc00dc02f0d2a00bc02a86ad00221a44004801b12260164bd2806b0ca21134193863e80d71ab4348801f0c7d0166017805500221a4400d891300120c74bb081210a8655e403993b880ab00bc34a801b00aa01ac02c81332c7e0894b7f8b350de604fa035c689005d016602a802f00120c7400d9761122601642a186f125a21a4c06c40598242004202ac691005d014e043826300b100be004801106c24b0418e8053005e4c8c0a2815900aa01ac27c83372ed2001ca3b406b8022014c017800926460944035801b009a08f2035c009063a014c008802f26464b040a2805506c25744ba78007094e5da4a3b4055906216dc455402f80a600240088055026200bc09090f0805f006c0298009002200bc128806b12264e84039c01510b101c634680a8805f00bc004801100a6015409092c1061e04c41b0831d06b2058cb2b89f480d70024008805300aa048409887ee805f002400880530036015409092c1061e04c41b0831d005e047c9d0835902c659dc4fa40558036014c0048011063a01ac1198239046e0484089805500e2001c039862504720fac34d87de80e722e44e3407180120d8418e835902c61a6c004831d06c20d541d98113024208dc11c82332582391431283f1138e1cd424080fd29be595a02ac01100d6048400d823900a601c402a80d480e30044004806b0242006c11b823300a60d84960831d06aa0d641d9816300e201cc05883150d3601da038c011001201ac0908071063a0d841aa811300a60d640b183b3003608e433381430c5652dc3188643030611e43bc8f3e80e3006c035823300120c74008836106aa0484029835902c60ecc11c8667046e050c960869b1c8a01c403980b1062a01deb3b80fc80e7044c40f885907e2191a038d4b70c62060c1d0406b801200441b092c1061e01ac090867103ce5e6c2dc406b803601ac008811f0c324e82035c01b00a60044004831d0242047c03892c707e201ac1fb4071863a57449dc406b80361864489405580120c7431786670de2060c1a74053801200441b097950012004418e805300aa197c00d88250422001ca498757017a032c0a087f12996189202ac0530036209411a96a880a70044029865f00120d84925405380120c74008836106b2058c08f832900a604cc00d82350896492c11a8009063a183c332861b10fe11e405880bf0d2e147a029c00900224b041b08699061e0c741ac8163024200bcb2b8670805f186400dc0092e9e004200bc7e310fd004600b8009270e5624008831d020600bc2fa85eb00360d342fe81872d161704454401b802e0024ac48011063a0eb400d402fab0e56241d6831d293e006e1ae94e70b82545200bc02f0d2a002400880170036014cb1980170012006c017932906924fa2017c01b0012004400b802f00d608dc19a800700aa25dc09482cb2d7d01560298251063a056481e8351023215ec31d862f25a602c434d851f1ace11ec02a406b805e002400880170036014c128831d02b2472404193e90af60d341a493df00d602ac0388047009e01cc34d87170c6618f4220805480e325dc31c871680d700249f4834904a2094c8148294805f002400880170036014cb19801b002e0044004831d005e5a2c31d9356805f0024008801b005e4fa41a493df01a900be0049799061e006c953801704a2004418e8159207a0d442bd802f0c5e0804044808720b6288448a88a112560bdc44e4053863a17bc1cd89770e7208ecaea863325264fa200dc01b00120c740298335113e0d62029c011002e006c029823300120c740ac83510af61a6c20240538036005c008802f140e006c00b8011047600bc2f78976805f002418e839b0a62049c9dc401b80d61a54004806b27d2472401797790036005c008831d0106))) (q (ReplayFast.packedGroup 6 0x57442f780170a7e20e412887c12f462254193801f0c9a1a2c0b04029822a001a010c01d2c12001a00ec00f0012001c08d831d119222b400e9387075a56242d4958708760a949948717131e05f435a823f043218cc31e838f02461a6c34c8db91c8a189403289990e0e20f4008878504d236f417b872a803b002418e80210d3600ac11b82330eda0084003802b05761a6c00e800f2efe002445688c902360c743bd89fd004a00a4058812502d2390c19a802f0066066c009973d131100ce00e8007004200ac007977f00122324456877b063a046c15d89fd004a00a409281690d36390c19a802f10620adc3198076805f150cb3d86f10c5e18ec312402b800e008434a800f2efe002445688c92392020c099877a80430074007977f001222b44648007004200acbb0802f01124cac3c58cb6805f013497c823d004e0332015c009000e003c00e80210d1a1d2cbcc8dbf0d265dfc45688c9063a0cdc08a8123005e232c01592f927be4edc0668349008a199c28393f2805f281440f802e8057002400388c9063a045419b8125001e0074010868d0e965e646df977f115a232c97c93b7019a021c0c186f10056416c4918593123d00ae31780528043008402a89132ec2049434e904128ae16c42a1946280435e64bbf831d066e04940918e4500421a7499490410d5a515c1a4817f0bf6205c2fc808701625a3c3e293b7013e175c07f4021915a17dc35a80710de220c48d482650519007600780070012046c18e8123024a17bc3488697020a008411a861d0c32007424280b1268e066c306401d8d325744bbf88ad0039008634580090d321d2c18e800f0bde0414ae883372f4600843268d532baa28141f493df06923a82010c00700120c7434c800f0bde1a5c09181052ba21a44092977f115a183400ec1331196060c3a9897f0b01003e004800702360c740078033003a4e1c1d695870ce60a94a4f843b06aa030c051401d803a1a6c01c800f066a001c09181150056002408d831d2f324e849dc83552cf60ed429c932b00424ed402c4021801200ac007800702464ee419a831d022a046c9d0967b0a72007434997990066049432f822503d2008201cc00f066a001c09181150056007434980330012046c18e869b04ea0c12015c697003b007434a8007024a002418e8039001e00743599493066a045408d967b024600cc01593b90a723cfa01cc691003900ae359949302360c7434a869102460cd411e8627004e0d6a00ec009000e046c00780430cbe016c092831d1c8a00e40308233066a00ccad2802b004614fc30485050cd2007201cc33500061e8c0ca893d090100ae003812500b6003c03082330086002418e8e45066a048c32f811b2b4a008c01583f10dd614140c6807320ce01b408a83ff034203d40b4803880e75fd4312406da76a1892030c04300661a7202dc0430066003c004800702360c7434e8233022a0cd413a967b2ce61dca021c033001e0024003811b063a08e4bcc830f00b6045419a8043011a02c405e80bf29261afc28f83592cf61c542b086f10c1e04ba021c335046a08e418e8929048e59ecba1804280b7003c11a800700120c74019811b1192184c378833504ea010e00e816a80670024003811b063a010c9c39587006619ca021c6890d1a001c091812500121a2c32f831d1c8a016c347800f12264ee429c804280b71a3c0048007001e1a2c092831d1c8a0cd409181150cbe015408d9799122608f49d093b90086009c1aa835905ae0ed41d9968127c6158c3b280e50c4a016626f81a08087003c004800702360c7403680788057003c004800702360c7443b814b00f200ac021878880ab046c18e868f0d165d840918335047a4e8401382032cf5003e004800702360c7400795870ce610ec02a80a30d2a002418e8007001e561c08d86730876015413e83ad098901569c3803385160b84011400f801e1a54007869b00c2001c02c80330cbe01540078009063a049419b91c91c8a01cc9ac819d00f64f5c04c862507e2016a03dc2bd04420eea039c009063a1bc4b45853f00e501860998059801e001c092869b1e7e001c00491c9001e015418e8083022a046c4648275029a0b941d989750ef50156347800e80671a64007c059001200cc3a580070d261acc007831d02460cdc092811b00c2391402a86eb03163cfcbd286690cfe4d6406694cb00f2067428a847927ae5a64035c1771a36167c6944055800e00cc3498009063a04940308e4500b21d2c0078123022a0cdc8e4811b0de20154b45853f2b4a01cc01886cb2526088a02ac00700661a4c02a40618d2200ce02c800f000e002409291c902360c3c03d865f00d6024437580610066020491340338cbe0c3c383883d10821cb43de80a7006602a482d80ab9a9a166469840a98dd64ed40ce80df0b1a0874a8d403385ea00ccb4a40a7928e05ec0508d9b2bca329c3508ca88143304c2cc8c0c812301ac02c807b0cbe00248e4830f001e001c18e81250de25a2c292853f00e6489c1fc80910103020489d40918e0e04e441b88130ba2517417982ed128d01ae02c807b0cbe001c00481252392003c03586eb00c256ec18784cf130636544af962923ca251c179817a80d7001c03d8009063a1bc402c81252392003cadd81150e0e20dc41e8841099e36543ff87930e5a1ef4035407b8012) (q (ReplayFast.packedGroup 6 0x207c37885350a96358481a800300f2176c2f093bf00d2143c2de878b049e0e02034c6f10a6a17849df85db09b623743f98d610412152c81a862100061d5428e9597016e033c1db871720520c24bc0869d052e13341318069096a019c167824b0efa1d043ba8093045a0644888407991aa113402d972280e7000c6df807880ab000c1b8800f0c964c1481a95d9066a0cc4bbc8add24ba015403f8201010201cc9df806722c25fc413182dd28ce50d203fc00306e2003c19883352bb20154325925d15ba5de481a80810266587432b977f258e15648b4849f04aa033422680ff296e03ac07a80f70a1e01fc13184cd00ce039c871901524b6484c93481a7220d02060018371001e01ee325801280f30a24a9892b680ab192c92e8add2ef24c1481a800300aa08040098073277e5fbc03391612ee25cec95c971904c501ce100972308be18d4226916104c601b6065938880ab192c92e8add260a40d4001801300aa1a6c187805909d612f402d8133258e1bc4a5b862f0e2e0e4403b8263053e074a02cd72300b24b342604055a4ba2b7481a800302665dfc96380ff296e565c28e976b0e2d003e19a805500064e1c05d80bd076e02c40368315001e198434584c480db01540018371270e02ec05e83b72085019e8b3916d08b63f82030cc13181e300c60388a71809015681a805500060dc4b6b806c80ab019c039806d00aa0cc409380610d265852033c05500da1a4c210903500e60cc403086d700cd01ce02a801280e330a409a8c9080db015433080030e120dc2033c45300c1019602783310d2e4fc2030d1492e45016699885e080ab000c1b8892110a61c2432a806106620cd481a868b00aa1a5c16886990de20c3c03280a30a320162032c003061e048c092903502660f0c13285bb00ca50fc28e80b7051e098cb4c807080cb000c187903512421604b9185e12c3a019cbb1805d8e965a6202ac061066a000c1b887090caa01544e4868b206a1c2432a88531242000cb91869904020c3c02e826322c10176187805c80ab0cd4198800306e21c2433581330d2e01b4275805b22de019438486550d16015409991690d2e40d442980030d320bf414495a70e961a0c1c8807300ef098c5328a6b108a29ea039c263053e01c66058595182101767ec805c80db1a5c0308133206a2484b91835280cb2b74963860b0de10166131972300b229b202ed0c500b9018ebf79771014a4ae2030c00306e21c2432a82d280bf299453580e314f501766378c4901c6302202dc37f078501666338c211892188c61a404994ce29ac5348a47009229d202ac0c90b7a00c2025c4e92735002e026823500161eb2018c79b0e29002e37585f30f02002c018404591ae11e2021c0b92afd00de1288036807b3a2c2cc8e6a805300a469485a116b100e6b3d882529260d5c063814c806f1bac377850c80470e540114033948e165c53940298b325e4a011c02900460d7a017c5c52ef900a61ca81de804716442d54021a63a001a00ec53500b9006ea1b80068033042c0034017877224ca007c0150035000618f8123030200040cc400b828e1412004c6ff000f002418e80070236003c00e800b270e0eb4ac4958702fa005c091827f0716207c0d983f107d61b3c34c8019075a046c19285a9276e0294a8a4019875a1d0c3124017875a40a4051400b803a0024003811b0016005cad2869b2f31005e005869b003a001c00586930012003c310818f063a005c0ac8029024a048c40b80231b66206c128801912520cd48d8961f00be0d541ac86bb0d7a58941da968127c6158c44d809d0cce06843bc81691b2a47e47fe91f720ca02548fd40198012003c128800b0d26426444a80632c3e1a2c44b40178016003c004800702360c7400b8115024615d440d82512cf60cd484c868d112e4cd40a44017800e002c004800f063a04540928123103609949d68009001e001c092831d022a048c40d92c70e4a205c321800b02360cdc00b93b5276e03c42604017800e002c3498115024604940078009063a206c34688170d2e0cdc9638fdb07e21c94321801d054a18943338479002e0d34129834900321de438e81b92b7649c41878707106e133c4c18d9512be1ffc8d08a2923f246447fe90c7229e48048f182c50e5d005e003800b0d26049434b801d061e098c2678d9512be00f44a3400b803a0024003811b0042002c01280bb294256940a687e0801700840038115005e0024010800f063a001c00b8123022a206c29f80370236205c2ba823304a20a04005803302de4ed40d085830e2a1a7c00e81250d2a1a64b4e8707106e20f4409872d12c204ac478400b801604240e180c90932162a019c009001e001c00b8021022a048c2ba8251063a0d741c8801d024a1a5440d853f006e08cc40b97a304f609b4152969d00660acc09281a102e61c1c41b87ab00720ba40254039a95e0dec2b44033a56e012a00fc09b29e1005e00e800f0012001c08d831d2f32008408a95a5005e005c00f80330246205c9d0817e80674ca418e83370692205c0bf402f800e003c004831d024636ca00fc0070012046c00e97990042569408a800f063a005c00f8123066a0c12015c0710d39007e00e80092f320c740038021024a003c08a811b2b4a005c1878123102e15d412897a3112a0c9c00f866708da012a00bc31d0246) (ReplayFast.packedGroup 6 0xa600c800b052e028c70785991c49007e7b085991f5900366b185991ac9002e003870d06d6001c0069695001610ac03980ab0142006403a806b00fa00a41c987b50f6e1eac346857305ee5f4c034802f2f7e05cc9a287bb0e5a1ffc399826d07fa1a5c54494b10d8e089434f801f0246205c031848f29a5002e006807500320ff408d902d063a0d8c0918115006e00e40058539277100de1b1831d094615d46d98036801b01d4039869b001900b66b685991ae500466128599185100364b088f10d1e1a6417d857f0bce047417b800d147a58d4029400d92c223c408e82f700321a3c17d83390a520ff403c87b50f721eec3fd872d2c4e1b1c48b869f005e1c5438b81230236205c2e3807b003e010401683b71792191c3ad93470022544c006407b83020c7cb7789c480f300641c88393087201de203859903b10096012820480eb3cfc34d898280e71a54349806a80d335242cc8d2c805333742cc8ce08033549400c869709f500664fa95250d3600a411480fb17520bbc346857926fe52c4b82963500325c02031c58d213221f2015c00700561c22030d16d1fc211748ba40498092001a02ad3fd0b5a50e2024c9af002601246f8831f00aa192c38785ef06c6012caf8903d09761a5c21195d480ab1c347738c6f06c63634429824500261a640018e4b18de344418782ed2375012602a8d8d0026012434c8d108093000c7258c6f05da5f4c0248ee680ab004c1b180550e15017e02c805d86c6012a02cc70d000d015630c93e880a70be4303404b86da003a024d4950025011e161825f0491011623996c4802f055452e8017039a3a1a021ca7314d201240ba8a46808302dc05a83b6805719540094025836e2522000c00f0cb61964329836b06620cd4008969f004a4f5c9db93b508ea05a405b802b022a160402995c50146000479f402b80822b74bbc839712ee0e3433d8600804b0cc4008969f2bb20cd4007865b0cb2194c1b588532c3a195c02d8025009600ac08a81232b8a3914021847909d60114051943f0002525c1c8807704c60a7c0744045ac3a0cd4029819d05661542015c05b008e0096372858108f25de456e8e450e721a343004011866a0cc4007865b0ca60dac01281150246214c02d801127ae4edc9da87eb08e605a40c480b1016e014cbb883b70e3e029438b815b074a4aac1114011804a576419a8331001e0dac008802b05e21964329865b0096214c1314043ac92010a015c6530cb2196c025805b10a6098c01580450d361a34030874b2d3212f425f8478808b012c02d81231c8a011423c805900a9016e1f8897a80b350fc075868f0a3e032438f4055853e0184029c68f057a0684a2984c48057012c0cf96492996010c34d868d00ba0182008c00f0ca60cc4012802b02660cd432c836b00a601540cf88c300210156099811500b211e4722869b00aa36fc12e4053801e194c1988025005604541b589b510a6048c19a865900a6230c0d0831704c5014e4298115033e016423c8e451b7e098a025c30f00da1a6ca658e45013211e2015c46707e211a401540458196250c16d40439c8a0112015c4790bb21394a654025801e1964329836b15ba5de400a8025276e1fac44480b70c020edc33a8716804b003c3298add12f65de412c95d9066a196c32c836b004a010c23c802b281e011e13189f480575de412c96170e2e1a7c023804b10be13144a1869b0055012e34f86b927061a3c015404784025de412c8add00a6180442f84c512ee098c4a180470d36012a029c6b92706098c029868d22dd014e347804b853e0182021cadd2ef21ce41e686008057098c015402da8d60b6405a83148057458402f4025801e194c56e897b002a5de412c95d9066a0cc432d865906d604cc96386f10c021a34722847909d6144c02d916f004a0e44a07868f00ee098c14f8b2b0b2e3042012c7190e2e16f40164015802a0094094402785da01d200fc7172eee1c52007c00306e21c240018371001e4c140138125206a0cd4198864b24ba010c03d801f2f0218d4b91802b0a325fbcae284ad2ee100ae81a812524ba5c8c16e8115000600ac25e84ff0a1e01641d8871680574c14025802a803f01ec092864b24ba4c140918115206a000c00f8263045e1a6cae2868d2b4a205c08897230c8e12f4954969900c2299200fc12524ba045481a800300a6007c27f850f097a1a6c02a8059076250d202cc9b50342078c1bf977080ab1a34045874b078642b4b0e88ba803f40d4092925d00a6220c2e79305031e000cbbf82eb2752147434e80cf003e0a5c025945304c6039c0d14053933e5c8a025c2bd033e026c0dd4043804e04940018371001e0cc4325925d260a40d4187806d0d365dec04096dd2e45009e81a8335001e000c1b88043004e02f412a80b101164c1418a80528087000c1b8870900060dc40079305206a0cd4198864b00aa0464093881f0de223746b0854b0a6a004c02c820100d2012c070816705ba0a2c34e8043277e098c8b0806680875c8c966844d00861302025c003260a0464093881f11ba018c08c8127103e40d4378854b0a6a5c8c31a8631089a012c38a4069afe240c4b918635213101660018371001e0cc419a95d90c96015408c8127103e1bc446e8d610026152c982903500e601a40708167050a0a2c34e80590cae1e2a034c119024e)))) (q (q (ReplayFast.packedGroup 5 0x4c1c030831f0071009634880070e121a2434a8693000e01641b1836d0006196c36b86cb001e40d409293f320860f4438a80a3008200e4a2880252e49006600c8b1080570164003802b065e0fac98180512c1a118201dc6d7005d00ae003930300b20cbc003836d2ebe00e401596d72e4500e6003805906c60db400796e907e24c14227400d8da61c5c16c800c806f0cc41f5836306da4974ab386930022185c33040338b3616745294019958a2a741228b13161e00cc545869500322c52019c2ed045201a2008c53100bd002601c800914e204cc0084009824a0022008c59314e5000e001836b0cb61c2a004c649001229f43868033000601741b180110e120d4466c803700850046019805d0a620d8c00180110e120d443308cd900860c7c30b4033948e168c019944714dd0046008803b2bf6017a01dc03906a200e4538859f0b2629bc02a8a7280730bc40928508806f223c3498a168053011402b4027802600b4003812518c2009c816802900962bd42cc8c66805300a434c8c088053009c00392d5186a1a44a4a8c6b0092000c62488b70d1631b2013c619004e00a4017c709000d00a6003836300960cbc4718028805b2ccc0fb8b330266165c632402989ba004a013c70b000d008601a8085008d007eb06800680331a8417b810c8023002453e400d8e2a4f3c38b400b8016008403580270d2600f2005c019001600441398021001a1ccc1768039128d00460108011004e1a4c00f40198042006400582970022028c01386930af9008600c800b052e0044051806b004e00842b4802905e600bc34b855702ad00860358011004e002c01080370d2e05ec4988a1280430034008831b004e002c17983930e660efc139827104de1edc3dc87bb0ffe1e4c3d587830f4a1cb434b97bf00a6018c1148a3313de09ac42286072bca00ec06e84c90dc217a47f1834280231a34013400d804e002c14b8019004201f4006802d007237ac179801100e62abc157804c80e71a5c013404d8d1a290a01cc693004d00b6010806b005900de03583f2804f001c005806b023a23c41768f3f004e0894114857f205a28f403c83bf0f6e1eac3458072804f002c035811d11e20bb414b8019004e028c17d80772d4e1e4496c8073263a28f2013c00b00d6047447882ed1e7e0a5c00c811507fa00dc51e8079077e009c3db826d0f261eac153808f146e01dcbdf81730d120684187811b007201040124039a32e0cd4901403786c60c749f4811b009a00dc0cc8539007101ce035811d00160a5c00c80a305f60c4c03b406b9096001a034c2672969018e7d185991ea9014e6548599191900be61e85991871) (q (ReplayFast.packedGroup 4 0x3a44279810e80331a842ce8bf0802f1ff440287ff0f661ef441083c5002e0bfc3638e570d42396200bce891ae60e646294013a2c2395400b82630c0a0ba418787ff0d1e208410d950a8013001c386800d2bf60cc47228709263a049419a80450ca6214c1b580030012098c187868f00660062008c0070e1a0034afd83311c8a04940018f1e801b0044003800d0e12000c33086970a32001c98e870d001e000c384866110a6049481a833100ca004c00f9723004d0036003931d0e12000c006801110a6004c330401f868e1f72009c0070e1a0dac0018335206a594c1314011800e1c24386931d001e0cc430b801100150036003870d06d6080498e800f0e124584016800d0c960cc481a80370c2e019c2af96e0801b001c00187090cc22724003870d06d608040019161005a1c24330931d001e0034b03800a801b0cf48ba4003800e1b04001805906da0d8c0158025003e00bc32d864f001e004c42996e923e208040069161007a00ec8ba914722aa452c1618039007e5b148289167095e025a01cc06127ca117a006c01f000e00bc32d801300b20d8c1b6800f0006010402186dd001a0c7c01c80372e45010e003805906c600bc32788530056098c020c00700b20db4017865b206900f600f8007005e196c009805906c60db400186dd001a) (ReplayFast.packedGroup 3 0x14384800d0ca6000c198800b288a4f1c346805b08f213f401885cd018e07142624005800e4c74384800d0ca6214c386836b08ce0cd41989733009e001420980011a0a498c3fc81290d36571434683fd0e96088c4144005800e4c74386973306620cd4006870908de119c02283f90ca6214cafd845706d6000c72281250a96080468286f10bc600440048013002e0ba47ef8fd9000a01c48e98fe12296166c20f8020800b3f0c85190a1215200d4037800504161cdc85887750cea08b414b869c802f4554003870d06d64c74001830f00da1a3c42f87170722005c302917f00323e843508fa2803300645f98cb11e4a))) (q (ReplayFast.packedGroup 2 0x2c32000c00700021c22005c00700b21c241b5940f0e7a1c5a000c00700b20d8c002801b00022bd400a820280030164003836300360002004c00700b20d8c002801b10a65e049928831001d00160039437000a002c0928009288a008a004c0070e12002401480052a7a002ca22801d0d1a127a004c0070e1a) (q (ReplayFast.packedGroup 1 0x4cc0008351024a01743e68003092a5c9c005800c8007001c0018005026601643848009000204941a8805d0f9a02c405a80b7020203b495b800d84c6) (ReplayFast.packedGroup 0 0xb20cd4003800500360164384800906d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39508 : (runProg 6 (evenMask 217) (s39508,get4 s39508 0) p39508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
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
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h46 h52 h54 h64 h74 h84 h90 h94 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s39508 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R (R Z6835 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z807,Z4622,(R (R Z7684 u44 44) u108 108),Z807⟩,⟨Z1726,Z5054,Z1726,Z1726⟩,⟨Z2556,Z5539,Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4014,(R (R Z7018 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,Z4771,Z7834,Z1056⟩,⟨(R Z1870 u108 108),(R Z5145 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2758,Z5628,Z2758,Z2758⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4172 u84 84),Z7298,(R u74 (R u65 Z415 65) 74)⟩,⟨Z1207,Z4869,Z1207,Z1207⟩,⟨Z2061,Z5247,Z2061,Z2061⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5717,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z635,Z4451,Z7489,Z635⟩,⟨Z1485,Z4972,Z1485,Z1485⟩,⟨Z2332,Z5445,Z2332,Z2332⟩,⟨Z3505,Z5812,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,Z6875,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4666,(R (R Z7723 u44 44) u108 108),(R u65 Z856 65)⟩,⟨Z1759,(R Z5090 u84 84),Z1759,Z1759⟩,⟨Z2613,Z5566,Z2613,Z2613⟩⟩,⟨⟨Z295,Z4056,Z7188,Z295⟩,⟨(R (R Z1098 u30 30) u54 54),Z4809,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1924,(R Z5169 u84 84),Z1924,Z1924⟩,⟨Z2826,Z5653,Z2826,Z2826⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4218,(R (R Z7339 u44 44) u108 108),(R u90 (R u74 Z482 74) 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4894,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2081,Z5264,Z2081,Z2081⟩,⟨Z3318,Z5736,Z3318,Z3318⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4487,(R (R Z7535 u44 44) u108 108),(R (R Z702 u94 94) u110 110)⟩,⟨Z1582,Z4991,Z1582,Z1582⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5465,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3572,Z5838,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3864,Z6921,(R u74 (R u65 Z63 65) 74)⟩,⟨Z919,Z4716,(R (R Z7757 u28 28) u52 52),Z919⟩,⟨Z1796,(R Z5110 u84 84),Z1796,Z1796⟩,⟨(R Z2661 u123 123),Z5588,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z327 71),Z4092,(R (R Z7223 u44 44) u108 108),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z4828,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u110 110),Z5209,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2878,Z5672,Z2878,Z2878⟩⟩,⟨⟨Z522,Z4340,(R (R Z7394 u44 44) u108 108),Z522⟩,⟨(R Z1363 u28 28),(R Z4916 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),Z5288,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z5762,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),Z4530,(R Z7591 u28 28),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5008,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2439 127),Z5485,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3632,Z6748,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3978 u84 84),Z6971,(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,Z4748,(R (R Z7808 u44 44) u108 108),Z973⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5128 u84 84),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2715 u84 84),Z5609,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4142 u84 84),Z7267,(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z4847,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z5228,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z5695,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z573 74),Z4394,(R Z7459 u52 52),(R u74 Z573 74)⟩,⟨(R u90 Z1423 90),Z4935,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2228,Z5420,Z2228,Z2228⟩,⟨Z3430,Z5783,Z3430,Z3430⟩⟩,⟨⟨Z787,Z4570,Z7638,Z787⟩,⟨(R u1 Z1668 1),Z5032,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z5512,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3691,(R (R Z6789 u44 44) u108 108),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R Z6839 u28 28),(R u1 Z14 1)⟩,⟨Z811,Z4636,(R Z7692 u28 28),Z811⟩,⟨Z1739,(R Z5061 u84 84),Z1739,Z1739⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5544,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4024,(R (R Z7027 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1064,Z4776,(R (R (R Z7844 u44 44) u52 52) u108 108),Z1064⟩,⟨Z1893,(R Z5150 u84 84),Z1893,Z1893⟩,⟨(R u126 (R u118 Z2800 118) 126),Z5634,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4180 u84 84),Z7307,(R u65 Z424 65)⟩,⟨Z1223,Z4878,Z1223,Z1223⟩,⟨Z2068,Z5251,Z2068,Z2068⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z5722,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z649,Z4460,(R (R Z7497 u44 44) u108 108),Z649⟩,⟨(R (R Z1496 u94 94) u125 125),Z4977,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5449,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3517,Z5819,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R (R Z6880 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z877,Z4680,(R (R Z7729 u44 44) u108 108),Z877⟩,⟨Z1763,(R Z5095 u84 84),Z1763,Z1763⟩,⟨(R Z2637 u52 52),Z5570,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4070,Z7195,(R u7 Z305 7)⟩,⟨Z1103,Z4814,Z1103,Z1103⟩,⟨(R u46 Z1929 46),(R Z5174 u84 84),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2850 u63 63),Z5657,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u74 Z488 74),Z4235,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u74 Z488 74)⟩,⟨(R u121 Z1277 121),Z4901,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z5270,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3328,Z5741,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z713 7),Z4498,(R (R Z7557 u44 44) u108 108),(R u7 Z713 7)⟩,⟨(R u127 Z1588 127),Z4995,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2402,Z5469,Z2402,Z2402⟩,⟨Z3589,Z5843,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,Z6927,(R u65 Z67 65)⟩,⟨Z938,Z4734,(R (R (R Z7763 u28 28) u44 44) u108 108),Z938⟩,⟨Z1805,(R Z5115 u84 84),Z1805,Z1805⟩,⟨Z2693,Z5592,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z331 71),Z4103,(R Z7236 u52 52),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z4834,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z5214,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5678,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z538,Z4348,Z7412,Z538⟩,⟨Z1372,Z4922,Z1372,Z1372⟩,⟨(R (R (R Z2160 u10 10) u44 44) u58 58),Z5293,(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R (R Z2160 u10 10) u44 44) u58 58)⟩,⟨Z3380,Z5766,Z3380,Z3380⟩⟩,⟨⟨Z764,Z4540,(R Z7603 u52 52),Z764⟩,⟨Z1637,Z5014,Z1637,Z1637⟩,⟨(R u127 Z2444 127),Z5491,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3645,(R (R Z6760 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z161,Z3984,(R Z6982 u28 28),Z161⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4754 u84 84),(R (R Z7814 u44 44) u108 108),(R (R Z995 u28 28) u52 52)⟩,⟨Z1850,(R Z5132 u84 84),Z1850,Z1850⟩,⟨Z2719,Z5613,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),(R Z4150 u84 84),(R Z7276 u52 52),(R u71 Z363 71)⟩,⟨Z1182,Z4852,Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z5233,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5700,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u74 Z583 74),Z4410,(R Z7466 u52 52),(R u74 Z583 74)⟩,⟨(R u90 Z1432 90),Z4956,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2238 u108 108) u123 123),Z5431,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3446,Z5791,Z3446,Z3446⟩⟩,⟨⟨Z794,Z4580,(R (R (R Z7648 u28 28) u44 44) u108 108),Z794⟩,⟨(R u65 Z1694 65),Z5037,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z5521,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3708,Z6798,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R Z6847 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4644,(R (R Z7701 u44 44) u108 108),(R u65 Z840 65)⟩,⟨Z1746,(R Z5065 u84 84),Z1746,Z1746⟩,⟨(R u118 Z2592 118),Z5548,(R u118 Z2592 118),(R u118 Z2592 118)⟩⟩,⟨⟨Z267,Z4034,Z7174,Z267⟩,⟨Z1073,Z4781,(R (R (R Z7851 u44 44) u52 52) u108 108),Z1073⟩,⟨Z1905,(R Z5158 u84 84),Z1905,Z1905⟩,⟨(R u126 (R u118 Z2809 118) 126),Z5639,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4196,(R (R Z7316 u44 44) u108 108),(R u65 Z431 65)⟩,⟨(R Z1231 u84 84),Z4884,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2073,Z5255,Z2073,Z2073⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z5727,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z654,Z4472,(R (R Z7508 u44 44) u108 108),Z654⟩,⟨Z1553,Z4982,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5454,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3527,Z5825,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,Z6909,(R u65 Z34 65)⟩,⟨(R Z888 u26 26),Z4695,(R Z7743 u28 28),(R Z888 u26 26)⟩,⟨Z1773,(R Z5099 u84 84),Z1773,Z1773⟩,⟨Z2645,Z5575,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z318 71),Z4076,Z7201,(R u71 Z318 71)⟩,⟨(R u118 Z1109 118),Z4819,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z1951,(R Z5179 u84 84),Z1951,Z1951⟩,⟨(R u127 Z2859 127),Z5661,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z499,Z4320,Z7377,Z499⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z4908 u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 Z2112 121),Z5274,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3339,Z5748,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),Z4506,(R Z7568 u28 28),(R u7 Z723 7)⟩,⟨(R u127 Z1595 127),Z4999,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2430 127),Z5474,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3596,Z5850,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,(R (R Z6942 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z958,Z4739,(R (R Z7772 u44 44) u108 108),Z958⟩,⟨Z1815,(R Z5119 u84 84),Z1815,Z1815⟩,⟨Z2698,Z5600,Z2698,Z2698⟩⟩,⟨⟨(R u7 Z335 7),Z4114,(R (R Z7244 u44 44) u108 108),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z4839,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z5218,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2910,Z5683,Z2910,Z2910⟩⟩,⟨⟨Z544,Z4358,(R Z7434 u28 28),Z544⟩,⟨Z1379,Z4926,Z1379,Z1379⟩,⟨Z2204,Z5299,Z2204,Z2204⟩,⟨Z3386,Z5771,Z3386,Z3386⟩⟩,⟨⟨Z774,Z4554,(R (R Z7623 u44 44) u108 108),Z774⟩,⟨(R Z1653 u94 94),Z5018,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2463,Z5496,Z2463,Z2463⟩,⟨Z3653,Z6766,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z185,Z3994,(R Z6993 u28 28),Z185⟩,⟨Z1028,(R Z4758 u84 84),Z7822,Z1028⟩,⟨Z1857,(R Z5136 u84 84),Z1857,Z1857⟩,⟨(R (R Z2743 u54 54) u61 61),Z5618,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4158 u84 84),(R (R Z7283 u44 44) u108 108),(R u71 Z367 71)⟩,⟨Z1196,Z4856,Z1196,Z1196⟩,⟨Z2042,Z5238,Z2042,Z2042⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z5708,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R Z597 u108 108),Z4426,(R (R Z7475 u44 44) u108 108),(R Z597 u108 108)⟩,⟨(R Z1445 u84 84),Z4960,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2295,Z5435,Z2295,Z2295⟩,⟨Z3472,Z5796,Z3472,Z3472⟩⟩,⟨⟨Z799,Z4594,(R (R Z7663 u44 44) u108 108),Z799⟩,⟨(R u65 Z1701 65),Z5042,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z5529,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3738,(R Z6808 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,(R (R Z6865 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4655,(R (R Z7714 u44 44) u108 108),(R u65 Z849 65)⟩,⟨Z1754,(R Z5069 u84 84),Z1754,Z1754⟩,⟨(R u118 Z2599 118),Z5556,(R u118 Z2599 118),(R u118 Z2599 118)⟩⟩,⟨⟨Z271,Z4044,Z7179,Z271⟩,⟨Z1077,Z4803,Z1077,Z1077⟩,⟨Z1920,(R Z5163 u84 84),Z1920,Z1920⟩,⟨(R u126 (R u118 Z2816 118) 126),Z5645,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4206,(R Z7333 u28 28),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1235,Z4889,Z1235,Z1235⟩,⟨Z2077,Z5260,Z2077,Z2077⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z5732,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u74 Z679 74),Z4482,(R (R Z7518 u44 44) u108 108),(R u74 Z679 74)⟩,⟨Z1558,Z4986,Z1558,Z1558⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5459,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3545,Z5830,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z6915 u52 52),(R u1 Z41 1)⟩,⟨(R u90 Z908 90),Z4700,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u90 Z908 90)⟩,⟨Z1788,(R Z5105 u84 84),Z1788,Z1788⟩,⟨Z2652,Z5581,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),Z4084,Z7209,(R u71 Z322 71)⟩,⟨(R u118 Z1118 118),Z4823,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u118 Z1962 118),(R Z5185 u84 84),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u127 Z2866 127),Z5666,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z512,Z4330,(R (R Z7388 u44 44) u108 108),Z512⟩,⟨Z1341,(R Z4912 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2121 121),Z5282,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3353,Z5757,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),Z4518,Z7581,(R u71 Z740 71)⟩,⟨Z1606,Z5004,Z1606,Z1606⟩,⟨Z2434,Z5481,Z2434,Z2434⟩,⟨Z3616,Z5860,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R (R Z6955 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),Z4744,Z7798,(R Z967 u84 84)⟩,⟨Z1819,(R Z5123 u84 84),Z1819,Z1819⟩,⟨Z2706,Z5604,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z339 7),(R Z4130 u84 84),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z4843,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z5223,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u118 Z2917 118),Z5688,(R u118 Z2917 118),(R u118 Z2917 118)⟩⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4376,(R Z7444 u28 28),(R (R Z567 u10 10) u28 28)⟩,⟨(R Z1391 u123 123),Z4930,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2212 u44 44),Z5304,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3424,Z5777,Z3424,Z3424⟩⟩,⟨⟨Z780,Z4562,(R Z7632 u52 52),Z780⟩,⟨(R (R Z1658 u94 94) u128 128),Z5026,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z5504,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3666,Z6779,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4006,(R (R Z6999 u28 28) u52 52),(R Z191 u84 84)⟩,⟨Z1046,(R Z4764 u84 84),(R (R Z7827 u44 44) u108 108),Z1046⟩,⟨(R Z1866 u108 108),(R Z5141 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u118 Z2749 118),Z5622,(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨Z386,(R Z4166 u84 84),(R (R Z7289 u44 44) u108 108),Z386⟩,⟨Z1201,Z4862,Z1201,Z1201⟩,⟨Z2053,Z5242,Z2053,Z2053⟩,⟨(R u57 Z3032 57),Z5712,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z628,Z4442,(R Z7481 u52 52),Z628⟩,⟨(R (R Z1470 u30 30) u61 61),Z4967,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2302 46),Z5440,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3495,Z5805,Z3495,Z3495⟩⟩,⟨⟨Z803,Z4606,(R (R Z7674 u44 44) u108 108),Z803⟩,⟨Z1712,Z5047,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z5534,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3762,Z6818,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,Z6836,(R u1 Z6 1)⟩,⟨Z808,Z4624,(R Z7688 u28 28),Z808⟩,⟨Z1729,(R Z5058 u84 84),Z1729,Z1729⟩,⟨Z2560,Z5540,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4018,(R (R Z7023 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,Z4772,(R (R (R Z7838 u44 44) u52 52) u108 108),Z1058⟩,⟨Z1871,(R Z5146 u84 84),Z1871,Z1871⟩,⟨Z2761,Z5630,Z2761,Z2761⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4174 u84 84),Z7300,(R u74 (R u65 Z418 65) 74)⟩,⟨Z1210,Z4874,Z1210,Z1210⟩,⟨Z2062,Z5248,Z2062,Z2062⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5718,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z644,Z4454,(R Z7491 u28 28),Z644⟩,⟨Z1487,Z4973,Z1487,Z1487⟩,⟨Z2334,Z5446,Z2334,Z2334⟩,⟨Z3510,Z5814,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R Z6876 u52 52),(R u65 Z27 65)⟩,⟨Z859,Z4668,(R Z7725 u52 52),Z859⟩,⟨Z1760,(R Z5091 u84 84),Z1760,Z1760⟩,⟨Z2632,Z5567,Z2632,Z2632⟩⟩,⟨⟨Z296,Z4062,Z7189,Z296⟩,⟨(R (R Z1100 u30 30) u54 54),Z4810,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,(R Z5170 u84 84),Z1925,Z1925⟩,⟨Z2828,Z5654,Z2828,Z2828⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4224,Z7348,(R u90 (R u74 Z483 74) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4896,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2082,Z5265,Z2082,Z2082⟩,⟨Z3319,Z5738,Z3319,Z3319⟩⟩,⟨⟨Z705,Z4488,(R (R Z7542 u44 44) u108 108),Z705⟩,⟨(R u127 Z1583 127),Z4992,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5466,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3574,Z5839,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R Z6922 u28 28),(R u65 Z64 65)⟩,⟨Z922,Z4722,(R (R (R Z7759 u28 28) u44 44) u108 108),Z922⟩,⟨Z1797,(R Z5111 u84 84),Z1797,Z1797⟩,⟨(R Z2663 u123 123),Z5589,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z328 71),Z4096,(R Z7225 u52 52),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z4830,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z5210,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z5673,Z2888,Z2888⟩⟩,⟨⟨Z525,Z4342,Z7398,Z525⟩,⟨(R Z1364 u28 28),(R Z4917 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2131,Z5289,Z2131,Z2131⟩,⟨Z3375,Z5763,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),Z4532,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u71 Z749 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5009,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2440,Z5486,Z2440,Z2440⟩,⟨Z3635,Z6749,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3979 u84 84),Z6976,(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z4749,(R Z7810 u52 52),Z976⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5129 u84 84),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2716 u84 84),Z5610,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4144 u84 84),(R (R Z7268 u44 44) u108 108),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z4849,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z5229,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z5696,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z574 74),Z4396,Z7462,(R u74 Z574 74)⟩,⟨(R u90 Z1424 90),Z4953,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2230,Z5421,Z2230,Z2230⟩,⟨Z3434,Z5784,Z3434,Z3434⟩⟩,⟨⟨Z788,Z4571,(R (R Z7639 u44 44) u108 108),Z788⟩,⟨(R u1 Z1672 1),Z5033,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z5514,Z2507,Z2507⟩,⟨Z3696,Z6794,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R Z6842 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4638,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u1 Z814 1)⟩,⟨Z1740,(R Z5062 u84 84),Z1740,Z1740⟩,⟨(R u118 Z2587 118),Z5545,(R u118 Z2587 118),(R u118 Z2587 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4026,(R Z7029 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1067,Z4777,(R (R Z7845 u44 44) u108 108),Z1067⟩,⟨Z1894,(R Z5151 u84 84),Z1894,Z1894⟩,⟨(R u126 (R u118 Z2803 118) 126),Z5635,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4182 u84 84),Z7308,(R u65 Z427 65)⟩,⟨Z1228,Z4879,Z1228,Z1228⟩,⟨Z2069,Z5252,Z2069,Z2069⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z5723,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z650,Z4462,(R Z7499 u52 52),Z650⟩,⟨(R (R Z1497 u94 94) u125 125),Z4979,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5450,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3519,Z5820,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z6883 u52 52),(R u65 Z31 65)⟩,⟨Z880,Z4682,(R (R (R Z7737 u28 28) u44 44) u108 108),Z880⟩,⟨Z1764,(R Z5096 u84 84),Z1764,Z1764⟩,⟨Z2640,Z5572,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z314 7),Z4073,(R (R Z7198 u44 44) u108 108),(R u7 Z314 7)⟩,⟨Z1105,Z4815,Z1105,Z1105⟩,⟨Z1931,(R Z5175 u84 84),Z1931,Z1931⟩,⟨(R u127 Z2853 127),Z5658,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z493,Z4244,(R (R Z7360 u28 28) u52 52),Z493⟩,⟨(R u121 Z1279 121),(R Z4904 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z5271,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,Z5743,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),Z4500,(R Z7559 u52 52),(R u7 Z716 7)⟩,⟨(R u127 Z1589 127),Z4996,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2425 u63 63),Z5470,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3591,Z5845,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3903 u84 84),Z6938,(R u65 Z68 65)⟩,⟨Z940,Z4736,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z940⟩,⟨Z1808,(R Z5116 u84 84),Z1808,Z1808⟩,⟨Z2694,Z5595,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z332 71),Z4108,(R Z7238 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z4835,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z5215,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u118 Z2905 118),Z5680,(R u118 Z2905 118),(R u118 Z2905 118)⟩⟩,⟨⟨Z540,Z4354,(R (R Z7419 u44 44) u108 108),Z540⟩,⟨Z1373,Z4923,Z1373,Z1373⟩,⟨(R u74 Z2171 74),Z5294,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3382,Z5768,Z3382,Z3382⟩⟩,⟨⟨Z770,Z4542,(R (R Z7608 u44 44) u108 108),Z770⟩,⟨Z1638,Z5015,Z1638,Z1638⟩,⟨(R u127 Z2446 127),Z5492,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3647,(R Z6762 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z162,Z3989,Z6983,Z162⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4755 u84 84),Z7818,(R (R Z996 u28 28) u52 52)⟩,⟨Z1851,(R Z5133 u84 84),Z1851,Z1851⟩,⟨Z2735,Z5614,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),(R Z4152 u84 84),Z7278,(R u71 Z364 71)⟩,⟨Z1189,Z4853,Z1189,Z1189⟩,⟨Z2030,Z5235,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z5702,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 Z584 74),Z4412,Z7469,(R u74 Z584 74)⟩,⟨(R u90 Z1433 90),Z4957,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5432,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3469,Z5792,Z3469,Z3469⟩⟩,⟨⟨Z796,Z4582,(R (R Z7650 u28 28) u52 52),Z796⟩,⟨(R u65 Z1695 65),Z5038,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2516 57),Z5522,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3713,(R (R Z6802 u44 44) u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R (R Z6852 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4650,(R (R Z7708 u44 44) u108 108),(R u65 Z843 65)⟩,⟨Z1749,(R Z5066 u84 84),Z1749,Z1749⟩,⟨(R u118 Z2593 118),Z5549,(R u118 Z2593 118),(R u118 Z2593 118)⟩⟩,⟨⟨Z268,Z4036,Z7175,Z268⟩,⟨Z1074,Z4782,Z1074,Z1074⟩,⟨Z1908,(R Z5159 u84 84),Z1908,Z1908⟩,⟨(R u126 (R u118 Z2812 118) 126),Z5640,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4202,Z7320,(R u90 (R u74 Z469 74) 90)⟩,⟨Z1232,Z4885,Z1232,Z1232⟩,⟨Z2074,Z5256,Z2074,Z2074⟩,⟨(R u127 Z3257 127),Z5728,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u46 Z656 46),Z4474,(R Z7510 u52 52),(R u46 Z656 46)⟩,⟨Z1554,Z4983,Z1554,Z1554⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5456,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3528,Z5826,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z6911,(R u1 Z36 1)⟩,⟨(R u90 Z895 90),Z4696,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u90 Z895 90)⟩,⟨Z1779,(R Z5100 u84 84),Z1779,Z1779⟩,⟨Z2646,Z5577,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z319 71),Z4078,Z7202,(R u71 Z319 71)⟩,⟨(R u118 Z1112 118),Z4820,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u118 Z1953 118),(R Z5180 u84 84),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u127 Z2860 127),Z5663,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z500,Z4322,(R (R Z7379 u44 44) u108 108),Z500⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z4909 u84 84),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u121 Z2115 121),Z5275,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,Z5750,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),Z4508,Z7572,(R u71 Z733 71)⟩,⟨(R u127 Z1597 127),Z5000,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2431,Z5476,Z2431,Z2431⟩,⟨Z3613,Z5855,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3947,(R Z6944 u52 52),Z88⟩,⟨Z961,Z4740,(R (R Z7778 u44 44) u108 108),Z961⟩,⟨Z1816,(R Z5120 u84 84),Z1816,Z1816⟩,⟨Z2700,Z5601,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z336 7),Z4116,(R Z7246 u52 52),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z4840,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z5219,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2911,Z5684,Z2911,Z2911⟩⟩,⟨⟨Z545,Z4360,Z7437,Z545⟩,⟨Z1381,Z4927,Z1381,Z1381⟩,⟨Z2207,Z5300,Z2207,Z2207⟩,⟨Z3388,Z5772,Z3388,Z3388⟩⟩,⟨⟨Z775,Z4556,(R Z7625 u52 52),Z775⟩,⟨(R (R Z1654 u94 94) u128 128),Z5019,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u46 Z2469 46),Z5497,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3656,Z6767,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3996,(R Z6995 u28 28),(R Z188 u84 84)⟩,⟨Z1032,(R Z4760 u84 84),(R (R Z7823 u44 44) u108 108),Z1032⟩,⟨Z1860,(R Z5138 u84 84),Z1860,Z1860⟩,⟨(R (R Z2744 u54 54) u61 61),Z5619,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4160 u84 84),(R Z7285 u52 52),(R u71 Z368 71)⟩,⟨Z1197,Z4857,Z1197,Z1197⟩,⟨Z2044,Z5239,Z2044,Z2044⟩,⟨(R u57 Z3020 57),Z5709,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4430,(R Z7477 u52 52),Z599⟩,⟨Z1447,Z4962,Z1447,Z1447⟩,⟨(R u46 Z2296 46),Z5436,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3488,Z5798,Z3488,Z3488⟩⟩,⟨⟨Z800,Z4598,(R Z7665 u52 52),Z800⟩,⟨(R u65 Z1703 65),Z5043,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z5530,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3742,Z6811,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z6867 u52 52),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4658,(R Z7716 u52 52),(R u65 Z851 65)⟩,⟨Z1755,(R Z5070 u84 84),Z1755,Z1755⟩,⟨Z2602,Z5559,Z2602,Z2602⟩⟩,⟨⟨Z287,(R Z4050 u84 84),(R (R Z7184 u44 44) u108 108),Z287⟩,⟨Z1079,Z4805,Z1079,Z1079⟩,⟨Z1921,(R Z5165 u84 84),Z1921,Z1921⟩,⟨(R u126 (R u118 Z2818 118) 126),Z5647,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4208,Z7334,(R u90 (R u74 Z478 74) 90)⟩,⟨(R u57 Z1248 57),Z4890,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,Z5261,Z2078,Z2078⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5733,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z680,Z4484,(R Z7520 u52 52),Z680⟩,⟨Z1559,Z4987,Z1559,Z1559⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5460,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3546,Z5832,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z6918,(R u1 Z42 1)⟩,⟨(R u90 Z910 90),Z4702,(R (R Z7752 u28 28) u52 52),(R u90 Z910 90)⟩,⟨Z1790,(R Z5107 u84 84),Z1790,Z1790⟩,⟨Z2655,Z5582,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z4086,(R (R Z7211 u44 44) u108 108),(R u71 Z324 71)⟩,⟨(R u118 Z1121 118),Z4824,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z1963,(R Z5187 u84 84),Z1963,Z1963⟩,⟨(R u127 Z2868 127),Z5668,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z514,Z4332,(R Z7390 u52 52),Z514⟩,⟨Z1355,(R Z4913 u84 84),Z1355,Z1355⟩,⟨(R u121 Z2123 121),Z5283,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,Z5758,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),Z4524,(R (R Z7584 u44 44) u108 108),(R u71 Z742 71)⟩,⟨Z1614,Z5005,Z1614,Z1614⟩,⟨(R u127 Z2435 127),Z5482,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3617,Z5864,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3974,(R Z6957 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),Z4745,(R (R Z7799 u44 44) u108 108),(R Z968 u84 84)⟩,⟨Z1822,(R Z5124 u84 84),Z1822,Z1822⟩,⟨Z2709,Z5605,Z2709,Z2709⟩⟩,⟨⟨(R u7 Z340 7),(R Z4132 u84 84),(R (R Z7255 u28 28) u52 52),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z4844,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z5224,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u118 Z2920 118),Z5689,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4384,(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R Z1392 u123 123),Z4931,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2213 u44 44),Z5305,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3425,Z5779,Z3425,Z3425⟩⟩,⟨⟨Z782,Z4564,(R Z7633 u28 28),Z782⟩,⟨Z1659,Z5027,Z1659,Z1659⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5506,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3670,Z6780,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4008,(R (R Z7005 u44 44) u108 108),(R Z192 u84 84)⟩,⟨Z1050,(R Z4765 u84 84),(R (R (R Z7828 u44 44) u52 52) u108 108),Z1050⟩,⟨Z1867,(R Z5142 u84 84),Z1867,Z1867⟩,⟨(R u118 Z2752 118),Z5623,(R u118 Z2752 118),(R u118 Z2752 118)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4168 u84 84),(R Z7292 u52 52),(R u1 Z398 1)⟩,⟨Z1202,Z4864,Z1202,Z1202⟩,⟨Z2055,Z5243,Z2055,Z2055⟩,⟨(R u57 Z3033 57),Z5713,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z629,Z4446,(R (R Z7483 u44 44) u108 108),Z629⟩,⟨(R (R Z1471 u30 30) u61 61),Z4968,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),Z5441,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3498,Z5807,Z3498,Z3498⟩⟩,⟨⟨Z804,Z4610,(R (R Z7678 u44 44) u108 108),Z804⟩,⟨Z1715,Z5049,Z1715,Z1715⟩,⟨(R u121 Z2548 121),Z5535,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,(R Z6819 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R Z6837 u52 52),(R u1 Z7 1)⟩,⟨Z809,Z4628,(R Z7690 u28 28),Z809⟩,⟨Z1734,(R Z5059 u84 84),Z1734,Z1734⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5542,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4020,Z7024,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,Z4773,(R (R Z7839 u44 44) u108 108),Z1060⟩,⟨Z1873,(R Z5148 u84 84),Z1873,Z1873⟩,⟨Z2764,Z5632,Z2764,Z2764⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4176 u84 84),(R (R Z7303 u44 44) u108 108),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1217,Z4876,Z1217,Z1217⟩,⟨Z2064,Z5249,Z2064,Z2064⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5719,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z646,Z4456,Z7492,Z646⟩,⟨Z1490,Z4975,Z1490,Z1490⟩,⟨Z2339,Z5447,Z2339,Z2339⟩,⟨Z3512,Z5817,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R (R Z6878 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z864,Z4674,(R (R Z7727 u44 44) u108 108),Z864⟩,⟨Z1761,(R Z5092 u84 84),Z1761,Z1761⟩,⟨(R Z2634 u52 52),Z5568,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z297,Z4064,Z7191,Z297⟩,⟨(R (R Z1101 u30 30) u54 54),Z4811,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z1926 46),(R Z5172 u84 84),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2829,Z5655,Z2829,Z2829⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4226,(R (R Z7349 u44 44) u108 108),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u121 Z1274 121),Z4898,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z5268,Z2083,Z2083⟩,⟨Z3326,Z5739,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),Z4490,(R Z7544 u52 52),(R u7 Z707 7)⟩,⟨Z1585,Z4993,Z1585,Z1585⟩,⟨(R u46 Z2370 46),Z5467,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3575,Z5840,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,Z6925,(R u65 Z65 65)⟩,⟨Z926,Z4724,(R (R Z7761 u28 28) u52 52),Z926⟩,⟨Z1799,(R Z5112 u84 84),Z1799,Z1799⟩,⟨(R Z2664 u123 123),Z5590,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z329 71),Z4100,Z7232,(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z4831,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),Z5211,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5674,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z529,Z4344,Z7400,Z529⟩,⟨(R Z1365 u28 28),(R Z4918 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2136,Z5290,Z2136,Z2136⟩,⟨Z3376,Z5764,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z751 71),Z4534,(R (R Z7595 u28 28) u52 52),(R u71 Z751 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5010,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2441 127),Z5488,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3642,Z6751,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,(R Z3980 u84 84),(R (R Z6978 u44 44) u108 108),Z141⟩,⟨Z982,(R Z4751 u84 84),(R (R Z7812 u44 44) u108 108),Z982⟩,⟨Z1845,(R Z5130 u84 84),Z1845,Z1845⟩,⟨(R Z2717 u84 84),Z5611,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4146 u84 84),(R Z7270 u52 52),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z4850,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z5231,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z5698,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 Z575 74),Z4403,Z7463,(R u74 Z575 74)⟩,⟨Z1427,Z4954,Z1427,Z1427⟩,⟨Z2233,Z5424,Z2233,Z2233⟩,⟨Z3437,Z5786,Z3437,Z3437⟩⟩,⟨⟨Z790,Z4574,(R Z7641 u52 52),Z790⟩,⟨(R u65 Z1689 65),Z5034,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z5515,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3706,(R Z6796 u28 28),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R (R (R Z6844 u28 28) u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4640,(R (R Z7695 u28 28) u52 52),(R u1 Z817 1)⟩,⟨Z1741,(R Z5063 u84 84),Z1741,Z1741⟩,⟨Z2589,Z5546,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4028,(R (R (R Z7032 u44 44) u52 52) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z4778,(R (R (R Z7849 u44 44) u52 52) u108 108),Z1070⟩,⟨Z1899,(R Z5153 u84 84),Z1899,Z1899⟩,⟨(R u126 (R u118 Z2806 118) 126),Z5636,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4184 u84 84),Z7309,(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),Z4881,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2070,Z5253,Z2070,Z2070⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z5725,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z651,Z4464,Z7501,Z651⟩,⟨(R (R Z1498 u94 94) u125 125),Z4980,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5451,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3522,Z5821,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z6906,(R u65 Z32 65)⟩,⟨(R Z885 u26 26),Z4684,(R (R Z7739 u28 28) u52 52),(R Z885 u26 26)⟩,⟨Z1765,(R Z5097 u84 84),Z1765,Z1765⟩,⟨Z2642,Z5573,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z316 7),Z4074,Z7199,(R u7 Z316 7)⟩,⟨(R u118 Z1106 118),Z4816,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u46 Z1935 46),(R Z5176 u84 84),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u127 Z2856 127),Z5659,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z496,Z4248,Z7370,Z496⟩,⟨(R u121 Z1280 121),(R Z4906 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2099 57),Z5272,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3335,Z5745,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),Z4502,(R (R (R Z7562 u44 44) u52 52) u108 108),(R u7 Z719 7)⟩,⟨(R u127 Z1592 127),Z4997,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2428,Z5471,Z2428,Z2428⟩,⟨Z3593,Z5847,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3927,Z6940,(R u74 (R u65 Z69 65) 74)⟩,⟨Z941,Z4737,(R (R (R Z7765 u28 28) u44 44) u108 108),Z941⟩,⟨Z1813,(R Z5117 u84 84),Z1813,Z1813⟩,⟨Z2695,Z5598,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z333 71),Z4110,Z7240,(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z4836,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z5216,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u118 Z2907 118),Z5681,(R u118 Z2907 118),(R u118 Z2907 118)⟩⟩,⟨⟨Z541,Z4355,(R Z7421 u52 52),Z541⟩,⟨Z1375,Z4924,Z1375,Z1375⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5295,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3384,Z5769,Z3384,Z3384⟩⟩,⟨⟨Z771,Z4544,(R (R Z7614 u44 44) u108 108),Z771⟩,⟨Z1640,Z5016,Z1640,Z1640⟩,⟨Z2449,Z5494,Z2449,Z2449⟩,⟨Z3649,Z6764,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,Z3990,(R (R Z6988 u44 44) u108 108),Z163⟩,⟨Z1023,(R Z4756 u84 84),(R (R Z7819 u44 44) u108 108),Z1023⟩,⟨Z1854,(R Z5134 u84 84),Z1854,Z1854⟩,⟨(R (R Z2740 u54 54) u61 61),Z5615,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4154 u84 84),(R (R Z7279 u44 44) u108 108),(R u71 Z365 71)⟩,⟨Z1193,Z4854,Z1193,Z1193⟩,⟨Z2036,Z5236,Z2036,Z2036⟩,⟨(R u121 Z2962 121),Z5703,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 Z586 74),Z4416,(R (R Z7470 u44 44) u108 108),(R u74 Z586 74)⟩,⟨(R u90 Z1436 90),Z4958,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5433,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3470,Z5793,Z3470,Z3470⟩⟩,⟨⟨Z797,Z4584,Z7654,Z797⟩,⟨(R u65 Z1698 65),Z5039,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z5524,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3716,(R Z6804 u52 52),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R (R Z6859 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4652,(R Z7710 u52 52),(R u65 Z845 65)⟩,⟨Z1752,(R Z5067 u84 84),Z1752,Z1752⟩,⟨Z2596,Z5551,Z2596,Z2596⟩⟩,⟨⟨Z269,Z4038,Z7176,Z269⟩,⟨Z1075,Z4800,Z1075,Z1075⟩,⟨Z1914,(R Z5161 u84 84),Z1914,Z1914⟩,⟨(R u126 (R u118 Z2813 118) 126),Z5641,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4204,(R (R Z7328 u44 44) u108 108),(R u90 (R u74 Z472 74) 90)⟩,⟨(R Z1233 u84 84),Z4886,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2075,Z5258,Z2075,Z2075⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z5729,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u46 Z661 46),Z4476,(R Z7512 u28 28),(R u46 Z661 46)⟩,⟨Z1555,Z4984,Z1555,Z1555⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5457,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3531,Z5828,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z6912,(R u1 Z38 1)⟩,⟨(R u90 Z899 90),Z4698,(R (R Z7746 u28 28) u52 52),(R u90 Z899 90)⟩,⟨Z1782,(R Z5103 u84 84),Z1782,Z1782⟩,⟨Z2649,Z5578,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z320 71),Z4080,Z7203,(R u71 Z320 71)⟩,⟨Z1114,Z4821,Z1114,Z1114⟩,⟨Z1954,(R Z5181 u84 84),Z1954,Z1954⟩,⟨(R u127 Z2862 127),Z5664,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z503,Z4326,Z7382,Z503⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z4910 u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u121 Z2117 121),Z5277,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z5754,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),Z4514,(R Z7576 u52 52),(R u71 Z736 71)⟩,⟨(R u127 Z1598 127),Z5002,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2432,Z5477,Z2432,Z2432⟩,⟨Z3614,Z5857,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3955,Z6948,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),Z4741,(R (R Z7787 u44 44) u108 108),(R Z964 u84 84)⟩,⟨Z1817,(R Z5121 u84 84),Z1817,Z1817⟩,⟨Z2703,Z5602,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z337 7),(R Z4122 u84 84),Z7247,(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z4841,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z5220,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2914,Z5685,Z2914,Z2914⟩⟩,⟨⟨Z546,Z4362,(R (R Z7440 u44 44) u108 108),Z546⟩,⟨(R Z1389 u123 123),Z4928,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2209,Z5301,Z2209,Z2209⟩,⟨Z3390,Z5775,Z3390,Z3390⟩⟩,⟨⟨Z777,Z4558,(R (R Z7627 u44 44) u108 108),Z777⟩,⟨(R (R Z1655 u94 94) u128 128),Z5021,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5499,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3663,Z6770,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z189,Z3998,(R Z6996 u28 28),Z189⟩,⟨Z1041,(R Z4761 u84 84),Z7824,Z1041⟩,⟨Z1863,(R Z5139 u84 84),Z1863,Z1863⟩,⟨(R u118 Z2746 118),Z5620,(R u118 Z2746 118),(R u118 Z2746 118)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4162 u84 84),(R (R Z7287 u44 44) u108 108),(R u71 Z369 71)⟩,⟨Z1199,Z4860,Z1199,Z1199⟩,⟨Z2047,Z5240,Z2047,Z2047⟩,⟨(R u57 Z3021 57),Z5710,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,Z4434,(R (R Z7479 u44 44) u108 108),Z609⟩,⟨Z1461,Z4963,Z1461,Z1461⟩,⟨(R u46 Z2297 46),Z5437,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3489,Z5800,Z3489,Z3489⟩⟩,⟨⟨Z801,Z4602,Z7668,Z801⟩,⟨(R u65 Z1704 65),Z5044,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z5532,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3750,(R (R Z6814 u44 44) u108 108),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R (R Z6870 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),Z4660,(R (R Z7719 u44 44) u108 108),(R u65 Z853 65)⟩,⟨Z1756,(R Z5071 u84 84),Z1756,Z1756⟩,⟨(R u118 Z2605 118),Z5560,(R u118 Z2605 118),(R u118 Z2605 118)⟩⟩,⟨⟨Z288,(R Z4052 u84 84),(R Z7186 u52 52),Z288⟩,⟨Z1082,Z4806,Z1082,Z1082⟩,⟨Z1922,(R Z5166 u84 84),Z1922,Z1922⟩,⟨(R u118 Z2821 118),Z5648,(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R u74 Z479 74),Z4214,Z7336,(R u74 Z479 74)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4891,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2079,Z5262,Z2079,Z2079⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z5734,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u74 Z683 74),Z4485,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u74 Z683 74)⟩,⟨Z1564,Z4988,Z1564,Z1564⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5461,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3547,Z5833,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,Z6919,(R u1 Z45 1)⟩,⟨(R Z913 u84 84),Z4710,(R Z7754 u28 28),(R Z913 u84 84)⟩,⟨Z1793,(R Z5108 u84 84),Z1793,Z1793⟩,⟨Z2658,Z5584,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),Z4088,Z7216,(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),Z4826,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u118 Z1966 118),(R Z5188 u84 84),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u127 Z2869 127),Z5669,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z515,Z4334,(R (R Z7392 u44 44) u108 108),Z515⟩,⟨Z1358,(R Z4914 u84 84),Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z5285,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,Z5759,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),Z4526,(R Z7586 u52 52),(R u71 Z745 71)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5006,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u127 Z2437 127),Z5483,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3619,Z6715,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3976,(R (R Z6967 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z4746,(R Z7801 u52 52),Z969⟩,⟨Z1825,(R Z5125 u84 84),Z1825,Z1825⟩,⟨Z2713,Z5606,Z2713,Z2713⟩⟩,⟨⟨(R u7 Z341 7),(R Z4138 u84 84),(R (R Z7261 u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z4845,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),Z5225,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2923,Z5690,Z2923,Z2923⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4386,(R (R Z7451 u28 28) u52 52),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R Z1393 u123 123),Z4933,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2214 u44 44),Z5307,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3427,Z5780,Z3427,Z3427⟩⟩,⟨⟨Z783,Z4566,Z7635,Z783⟩,⟨(R u1 Z1663 1),Z5029,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5510,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3689,Z6782,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z194,Z4010,(R (R Z7012 u44 44) u108 108),Z194⟩,⟨Z1051,(R Z4766 u84 84),(R (R Z7829 u44 44) u108 108),Z1051⟩,⟨(R Z1868 u108 108),(R Z5143 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u118 Z2755 118),Z5625,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4170 u84 84),Z7294,(R u1 Z402 1)⟩,⟨Z1203,Z4865,Z1203,Z1203⟩,⟨Z2057,Z5244,Z2057,Z2057⟩,⟨(R u57 Z3034 57),Z5714,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z631,Z4448,(R (R (R Z7484 u44 44) u52 52) u108 108),Z631⟩,⟨(R (R Z1472 u30 30) u61 61),Z4969,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z5443,Z2310,Z2310⟩,⟨Z3500,Z5808,Z3500,Z3500⟩⟩,⟨⟨Z805,Z4612,(R Z7680 u52 52),Z805⟩,⟨Z1723,Z5051,Z1723,Z1723⟩,⟨(R u121 Z2550 121),Z5536,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3775,(R (R Z6825 u44 44) u108 108),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3784,Z6838,(R u1 Z12 1)⟩,⟨Z810,Z4631,(R Z7691 u28 28),Z810⟩,⟨Z1735,(R Z5060 u84 84),Z1735,Z1735⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5543,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4022,(R Z7025 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1062,Z4774,(R (R Z7843 u44 44) u108 108),Z1062⟩,⟨Z1879,(R Z5149 u84 84),Z1879,Z1879⟩,⟨(R Z2771 u125 125),Z5633,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4178 u84 84),Z7306,(R u74 (R u65 Z422 65) 74)⟩,⟨Z1222,Z4877,Z1222,Z1222⟩,⟨Z2067,Z5250,Z2067,Z2067⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z5720,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z647,Z4458,Z7494,Z647⟩,⟨(R (R Z1495 u94 94) u125 125),Z4976,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5448,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3515,Z5818,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R (R (R Z6879 u44 44) u52 52) u108 108),(R u65 Z29 65)⟩,⟨Z868,Z4675,(R (R (R Z7728 u44 44) u52 52) u108 108),Z868⟩,⟨Z1762,(R Z5094 u84 84),Z1762,Z1762⟩,⟨(R Z2635 u52 52),Z5569,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z298,Z4068,(R Z7192 u28 28),Z298⟩,⟨(R (R Z1102 u30 30) u54 54),Z4813,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1928,(R Z5173 u84 84),Z1928,Z1928⟩,⟨Z2837,Z5656,Z2837,Z2837⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4228,(R Z7351 u52 52),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u121 Z1276 121),Z4899,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z5269,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3327,Z5740,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z710 7),Z4494,(R (R Z7548 u44 44) u108 108),(R u7 Z710 7)⟩,⟨(R u127 Z1586 127),Z4994,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2401,Z5468,Z2401,Z2401⟩,⟨Z3579,Z5841,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3875,Z6926,(R u74 (R u65 Z66 65) 74)⟩,⟨Z932,(R Z4733 u84 84),(R Z7762 u28 28),Z932⟩,⟨Z1802,(R Z5113 u84 84),Z1802,Z1802⟩,⟨(R Z2665 u123 123),Z5591,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z330 71),Z4102,(R (R Z7234 u44 44) u108 108),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z4832,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z5212,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5677,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z535,Z4346,(R (R Z7407 u44 44) u108 108),Z535⟩,⟨(R Z1366 u28 28),(R Z4919 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2141 46),Z5292,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3378,Z5765,Z3378,Z3378⟩⟩,⟨⟨Z758,Z4535,(R Z7596 u28 28),Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5013,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2443 127),Z5490,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3644,Z6753,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z155,Z3982,(R Z6980 u52 52),Z155⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4753 u84 84),(R (R (R Z7813 u44 44) u52 52) u108 108),(R (R Z992 u28 28) u52 52)⟩,⟨Z1847,(R Z5131 u84 84),Z1847,Z1847⟩,⟨(R Z2718 u84 84),Z5612,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4148 u84 84),(R (R Z7274 u44 44) u108 108),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z4851,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z5232,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z5699,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z578,Z4408,(R (R Z7464 u44 44) u108 108),Z578⟩,⟨Z1430,Z4955,Z1430,Z1430⟩,⟨(R (R Z2236 u108 108) u123 123),Z5428,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3441,Z5789,Z3441,Z3441⟩⟩,⟨⟨Z791,Z4578,(R Z7646 u28 28),Z791⟩,⟨(R u65 Z1692 65),Z5036,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z5519,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3707,Z6797,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3792,(R (R Z6846 u28 28) u52 52),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4642,(R Z7696 u28 28),(R u1 Z823 1)⟩,⟨Z1743,(R Z5064 u84 84),Z1743,Z1743⟩,⟨Z2590,Z5547,Z2590,Z2590⟩⟩,⟨⟨Z247,Z4030,(R (R Z7033 u44 44) u108 108),Z247⟩,⟨Z1072,Z4780,(R (R Z7850 u44 44) u108 108),Z1072⟩,⟨Z1902,(R Z5154 u84 84),Z1902,Z1902⟩,⟨(R u126 (R u118 Z2807 118) 126),Z5638,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4194,Z7311,(R u65 Z430 65)⟩,⟨(R Z1230 u84 84),Z4883,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2071,Z5254,Z2071,Z2071⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z5726,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z652,Z4470,Z7503,Z652⟩,⟨(R Z1499 u125 125),Z4981,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z5452,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,Z5824,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R Z6907 u28 28),(R u65 Z33 65)⟩,⟨Z887,Z4688,(R Z7742 u28 28),Z887⟩,⟨Z1771,(R Z5098 u84 84),Z1771,Z1771⟩,⟨Z2643,Z5574,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z317 7),Z4075,(R Z7200 u52 52),(R u7 Z317 7)⟩,⟨Z1108,Z4818,Z1108,Z1108⟩,⟨Z1937,(R Z5178 u84 84),Z1937,Z1937⟩,⟨Z2857,Z5660,Z2857,Z2857⟩⟩,⟨⟨Z497,Z4318,Z7372,Z497⟩,⟨(R u90 Z1316 90),(R Z4907 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2105,Z5273,Z2105,Z2105⟩,⟨Z3337,Z5747,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),Z4504,Z7567,(R u7 Z720 7)⟩,⟨(R u127 Z1594 127),Z4998,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2429,Z5473,Z2429,Z2429⟩,⟨Z3594,Z5848,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3935,Z6941,(R u74 (R u65 Z70 65) 74)⟩,⟨Z956,Z4738,(R (R Z7768 u28 28) u52 52),Z956⟩,⟨Z1814,(R Z5118 u84 84),Z1814,Z1814⟩,⟨Z2697,Z5599,Z2697,Z2697⟩⟩,⟨⟨Z334,Z4112,Z7243,Z334⟩,⟨(R u7 Z1146 7),Z4838,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z5217,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u118 Z2908 118),Z5682,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨Z543,Z4356,(R (R Z7430 u44 44) u108 108),Z543⟩,⟨Z1378,Z4925,Z1378,Z1378⟩,⟨Z2189,Z5296,Z2189,Z2189⟩,⟨Z3385,Z5770,Z3385,Z3385⟩⟩,⟨⟨Z772,Z4548,(R (R Z7619 u44 44) u108 108),Z772⟩,⟨Z1649,Z5017,Z1649,Z1649⟩,⟨Z2454,Z5495,Z2454,Z2454⟩,⟨Z3651,Z6765,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,Z3991,(R Z6990 u52 52),Z164⟩,⟨Z1025,(R Z4757 u84 84),Z7820,Z1025⟩,⟨Z1856,(R Z5135 u84 84),Z1856,Z1856⟩,⟨(R (R Z2741 u54 54) u61 61),Z5617,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4156 u84 84),(R Z7281 u52 52),(R u71 Z366 71)⟩,⟨Z1195,Z4855,Z1195,Z1195⟩,⟨Z2041,Z5237,Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z5705,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z589,Z4422,Z7474,Z589⟩,⟨Z1439,Z4959,Z1439,Z1439⟩,⟨(R Z2241 u123 123),Z5434,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3471,Z5794,Z3471,Z3471⟩⟩,⟨⟨Z798,Z4592,(R (R Z7656 u44 44) u108 108),Z798⟩,⟨(R u65 Z1700 65),Z5040,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z5525,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3719,Z6806,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R Z6861 u52 52),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4654,Z7713,(R u65 Z847 65)⟩,⟨Z1753,(R Z5068 u84 84),Z1753,Z1753⟩,⟨(R u118 Z2598 118),Z5552,(R u118 Z2598 118),(R u118 Z2598 118)⟩⟩,⟨⟨Z270,Z4042,(R Z7178 u28 28),Z270⟩,⟨Z1076,Z4802,Z1076,Z1076⟩,⟨Z1919,(R Z5162 u84 84),Z1919,Z1919⟩,⟨(R u126 (R u118 Z2815 118) 126),Z5643,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u74 Z473 74),Z4205,Z7332,(R u74 Z473 74)⟩,⟨(R Z1234 u84 84),Z4887,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2076,Z5259,Z2076,Z2076⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z5730,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u46 Z667 46),Z4478,Z7513,(R u46 Z667 46)⟩,⟨Z1556,Z4985,Z1556,Z1556⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5458,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3534,Z5829,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R (R Z6913 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u90 Z907 90),Z4699,(R Z7749 u28 28),(R u90 Z907 90)⟩,⟨Z1787,(R Z5104 u84 84),Z1787,Z1787⟩,⟨Z2651,Z5579,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),Z4082,Z7204,(R u71 Z321 71)⟩,⟨(R u118 Z1115 118),Z4822,(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R u118 Z1956 118),(R Z5183 u84 84),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z2865 127),Z5665,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z509,Z4328,Z7383,Z509⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z4911 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z5278,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,Z5755,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),Z4516,(R Z7578 u28 28),(R u71 Z739 71)⟩,⟨Z1600,Z5003,Z1600,Z1600⟩,⟨(R u127 Z2433 127),Z5478,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3615,Z5858,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,Z6950,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),Z4743,(R (R (R Z7792 u44 44) u52 52) u108 108),(R Z966 u84 84)⟩,⟨Z1818,(R Z5122 u84 84),Z1818,Z1818⟩,⟨Z2704,Z5603,Z2704,Z2704⟩⟩,⟨⟨(R u7 Z338 7),(R Z4124 u84 84),(R Z7248 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z4842,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z5222,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u118 Z2916 118),Z5687,(R u118 Z2916 118),(R u118 Z2916 118)⟩⟩,⟨⟨Z551,Z4364,(R Z7442 u52 52),Z551⟩,⟨(R Z1390 u123 123),Z4929,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2210 u44 44),Z5303,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3422,Z5776,Z3422,Z3422⟩⟩,⟨⟨Z779,Z4560,(R (R (R Z7628 u44 44) u52 52) u108 108),Z779⟩,⟨(R (R Z1656 u94 94) u128 128),Z5023,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2489,Z5503,Z2489,Z2489⟩,⟨Z3665,(R (R Z6775 u44 44) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4002,(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z190 u84 84)⟩,⟨Z1044,(R Z4762 u84 84),(R Z7825 u52 52),Z1044⟩,⟨(R Z1865 u108 108),(R Z5140 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u118 Z2748 118),Z5621,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4164 u84 84),(R (R (R Z7288 u44 44) u52 52) u108 108),(R u71 Z370 71)⟩,⟨Z1200,Z4861,Z1200,Z1200⟩,⟨Z2052,Z5241,Z2052,Z2052⟩,⟨(R u57 Z3022 57),Z5711,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,Z4438,Z7480,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),Z4964,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),Z5439,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3491,Z5804,Z3491,Z3491⟩⟩,⟨⟨Z802,Z4603,(R (R Z7669 u44 44) u108 108),Z802⟩,⟨Z1706,Z5045,Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z5533,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3756,(R Z6816 u52 52),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R (R Z6874 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4662,(R Z7721 u52 52),(R u65 Z854 65)⟩,⟨Z1758,(R Z5089 u84 84),Z1758,Z1758⟩,⟨(R Z2610 u122 122),Z5564,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z294,Z4054,Z7187,Z294⟩,⟨Z1088,Z4807,Z1088,Z1088⟩,⟨Z1923,(R Z5168 u84 84),Z1923,Z1923⟩,⟨Z2825,Z5650,Z2825,Z2825⟩⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4216,Z7337,(R u90 (R u74 Z480 74) 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4892,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2080,Z5263,Z2080,Z2080⟩,⟨Z3317,Z5735,Z3317,Z3317⟩⟩,⟨⟨(R u74 Z689 74),Z4486,(R (R Z7529 u28 28) u52 52),(R u74 Z689 74)⟩,⟨Z1581,Z4989,Z1581,Z1581⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5462,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3548,Z5835,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,Z6920,(R u65 Z62 65)⟩,⟨Z917,Z4712,(R (R (R Z7755 u28 28) u44 44) u108 108),Z917⟩,⟨Z1794,(R Z5109 u84 84),Z1794,Z1794⟩,⟨(R Z2660 u123 123),Z5587,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z326 71),Z4090,Z7221,(R u71 Z326 71)⟩,⟨Z1129,Z4827,Z1129,Z1129⟩,⟨(R u118 Z1969 118),(R Z5190 u84 84),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2874,Z5670,Z2874,Z2874⟩⟩,⟨⟨Z518,Z4338,(R (R (R Z7393 u44 44) u52 52) u108 108),Z518⟩,⟨(R Z1362 u28 28),(R Z4915 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2126 121),Z5286,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,Z5761,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),Z4528,Z7587,(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5007,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2438,Z5484,Z2438,Z2438⟩,⟨Z3620,(R (R Z6727 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3977 u84 84),(R Z6969 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,Z4747,(R (R Z7804 u44 44) u108 108),Z971⟩,⟨Z1831,(R Z5127 u84 84),Z1831,Z1831⟩,⟨(R Z2714 u84 84),Z5608,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4140 u84 84),Z7266,(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z4846,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z5227,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2929 u128 128),Z5691,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4392,(R (R Z7457 u44 44) u108 108),(R (R Z571 u28 28) u44 44)⟩,⟨(R u90 Z1421 90),Z4934,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2226,Z5310,Z2226,Z2226⟩,⟨Z3428,Z5781,Z3428,Z3428⟩⟩,⟨⟨Z784,Z4568,Z7637,Z784⟩,⟨(R u1 Z1666 1),Z5030,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5511,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3690,Z6788,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4012,Z7017,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z4769,(R (R Z7833 u44 44) u108 108),Z1054⟩,⟨(R Z1869 u108 108),(R Z5144 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2757,Z5626,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z405 1),(R Z4171 u84 84),Z7296,(R u1 Z405 1)⟩,⟨Z1205,Z4866,Z1205,Z1205⟩,⟨Z2058,Z5245,Z2058,Z2058⟩,⟨Z3071,Z5715,Z3071,Z3071⟩⟩,⟨⟨Z632,Z4450,(R (R Z7485 u44 44) u108 108),Z632⟩,⟨Z1484,Z4971,Z1484,Z1484⟩,⟨(R Z2321 u61 61),Z5444,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3501,Z5811,Z3501,Z3501⟩⟩,⟨⟨Z806,Z4614,(R (R (R Z7683 u44 44) u52 52) u108 108),Z806⟩,⟨Z1724,Z5052,Z1724,Z1724⟩,⟨(R u121 Z2551 121),Z5538,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3776,(R Z6829 u28 28),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39508 ok39508)
