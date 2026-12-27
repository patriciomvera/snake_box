import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s38761 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260715) (lf 7453223280784909303834) (lf 155653)) (node (lf 11476967587) (lf 105563585773592) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 8412580083304722071596) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714698912) (lf 7231754255613330292744) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 109960827576454) (lf 3391845) (lf 828759099465662500) (lf 109960827576454)) (node (lf 26941055131685) (lf 1008926169741606936) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107553867) (lf 9150548930943806783542) (lf 6107553867) (lf 6107553867)) (node (lf 131407411962027) (lf 828759097586614280) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 117656804573208) (lf 7453340386469849055280) (lf 1204243)) (node (lf 106114751766673) (lf 963875883843240000) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360086160) (lf 9150485886046581620800) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507124760752) (lf 7010555458514021908492) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 8043618172539944263818) (lf 963870384875814966) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638710399003) (lf 900822184887795752) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909840411) (lf 9150593986731289870426) (lf 52232909840411) (lf 52232909840411)) (node (lf 16510730462) (lf 6272586621870053474326) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 1204363) (lf 3473723) (lf 111061009776666) (lf 1204363)) (node (lf 15369281699) (lf 123151745089560) (lf 15369281699) (lf 15369281699)) (node (lf 15369543875) (lf 9150548925446248644652) (lf 15369543875) (lf 15369543875)) (node (lf 8634112179769926238370) (lf 5903633718300100444168) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6346382602072256233604) (lf 3309935) (lf 7674755351953225105444) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1117024657037197336) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241787973) (lf 9150639002936354357302) (lf 6241787973) (lf 6241787973)) (node (lf 893029) (lf 8191237149027105013768) (lf 893029) (lf 893029))) (node (node (lf 1243006692703223812) (lf 102265051504698) (lf 891820490707484740) (lf 1243006692703223812)) (node (lf 12550856883) (lf 981902376980660310) (lf 12550856883) (lf 12550856883)) (node (lf 1728709) (lf 9150611986836148224064) (lf 1728709) (lf 1728709)) (node (lf 2023651) (lf 8781559983183671934988) (lf 2023651) (lf 2023651))) (node (node (lf 2214846487) (lf 1116994971498381370) (lf 2214846487) (lf 2214846487)) (node (lf 102816283967642) (lf 1008916274136809512) (lf 102816283967642) (lf 102816283967642)) (node (lf 999919527894007962) (lf 9150666050922397696102) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3391811) (lf 7305703374689027883040) (lf 4630814725)) (node (lf 819750800901554310) (lf 837769590141796376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 9150620983040286703660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 7305604282303086018568) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1302667) (lf 3424633) (lf 12349390886) (lf 1302667)) (node (lf 7449485359) (lf 864785696924631084) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 8265105217603160948794) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143666798638) (lf 7453151215494289850380) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 84023517546408279781031942) (lf 136349911965816) (lf 7453367415764194721854) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 1117015863360159840) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 9150566955237920948296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 7305631310497920057364) (lf 2040055) (lf 2040055))) (node (node (lf 12819095703) (lf 1026930675263766600) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 1035951066443415592) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393756454942) (lf 909811795379175450) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 8191147084731138834454) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3391835) (lf 8191264183819008819232) (lf 581639)) (node (lf 90068884478223274941366282) (lf 1008911876090232856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 8486367065097252634678) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846534) (lf 7674584199774221926408) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288473609) (lf 10470121479) (lf 96768432144426) (lf 3288473609)) (node (lf 16040583343) (lf 1026920781068402742) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434569) (lf 8486529196882861523002) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 6493947545257412608012) (lf 16040911055) (lf 16040911055))) (node (node (lf 32437673615379) (lf 131950724382760) (lf 114362497499206) (lf 32437673615379)) (node (lf 105015642841255) (lf 981879282806915112) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843415) (lf 9150566962934502342742) (lf 1843415) (lf 1843415)) (node (lf 1007723) (lf 7453340371076686266388) (lf 1007723) (lf 1007723))) (node (node (lf 123705863954589) (lf 1117015861950873696) (lf 123705863954589) (lf 123705863954589)) (node (lf 1441187618913386528) (lf 8264961094718503436332) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332689952801) (lf 936845487368699952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 7674737329858134196246) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3440941) (lf 6494019610548032061466) (lf 548883)) (node (lf 12013854883) (lf 123155772080152) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 7896107278036934131756) (lf 13624729795) (lf 13624729795)) (node (lf 6778806339) (lf 76974940848136) (lf 6778806339) (lf 6778806339))) (node (node (lf 352267) (lf 3539301) (lf 7453277329477995986980) (lf 352267)) (node (lf 33538124898341) (lf 1026943867054456856) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416439491) (lf 9150566945342316298294) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071986469458690218) (lf 882806691161735176) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5570256915) (lf 125353386082328) (lf 7674737344151785357360) (lf 5570256915)) (node (lf 864788446912544912) (lf 1035933477881299008) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 8855401031261475225664) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 882806691430170636) (lf 958547) (lf 958547))) (node (node (lf 88521223397517) (lf 1053942377691824182) (lf 88521223397517) (lf 88521223397517)) (node (lf 32439015923739) (lf 1026922976333217832) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 8634103170363527299168) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 135255903944894) (lf 84672461881366) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1597587) (lf 3244351) (lf 828752502127362080) (lf 1597587)) (node (lf 1026915284114751620) (lf 131948911853592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 8855419034664868462636) (lf 15369543813) (lf 15369543813)) (node (lf 13134604253569890156580) (lf 7010438362724686807048) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 774704907278172292) (lf 3441009) (lf 6494019617145101828134) (lf 774704907278172292)) (node (lf 130304007577765) (lf 105563585773608) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285802479684) (lf 8412580091001303466042) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15906726117) (lf 8191246156226359771144) (lf 15906726117) (lf 15906726117))) (node (node (lf 10537312403) (lf 109961632899144) (lf 13154844740) (lf 10537312403)) (node (lf 12550824083) (lf 1080981568782991446) (lf 12550824083) (lf 12550824083)) (node (lf 14161584277) (lf 9150666030031676768320) (lf 14161584277) (lf 14161584277)) (node (lf 1859763) (lf 7231799298206673846292) (lf 1859763) (lf 1859763))) (node (node (lf 4228112411) (lf 1008911878707740736) (lf 4228112411) (lf 4228112411)) (node (lf 4362575917) (lf 1080973869248479272) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 9127763976) (lf 794717) (lf 794717)) (node (lf 3227913) (lf 6494001593950499291158) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 882806692772347936) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1026920777309929496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 7084387493895012302902) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 84671522357256) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 3539321) (lf 7453376409769309945894) (lf 1433735)) (node (lf 4228243495) (lf 1008900885000749100) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 9150548933142830039098) (lf 16040730831) (lf 16040730831)) (node (lf 16175194347) (lf 6051207673089068548108) (lf 16175194347) (lf 16175194347))) (node (node (lf 963870385950048390) (lf 102263909990440) (lf 7674755366246876266558) (lf 963870385950048390)) (node (lf 11437512784544503578646) (lf 1117018062383415396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134471) (lf 9150593976835685220424) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 7453223277486374420500) (lf 2023639) (lf 2023639))) (node (node (lf 1318945) (lf 1117002667811340360) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 1035953265466703912) (lf 12819325103) (lf 12819325103)) (node (lf 15101321431) (lf 936836691678330912) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 891813891356016662) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3539291) (lf 6272640672762163413028) (lf 1630343)) (node (lf 129204361732267) (lf 963880277192015896) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614661) (lf 8265042165009354391606) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720617126) (lf 7231871349203642138632) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5436219409) (lf 123154362793995) (lf 7453367404769078444074) (lf 5436219409)) (node (lf 35737416605737) (lf 1116992773615976502) (lf 35737416605737) (lf 35737416605737)) (node (lf 7584096337) (lf 8855473085556978401338) (lf 7584096337) (lf 7584096337)) (node (lf 62129856716849) (lf 7453205258689818394636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10404369013426501148682) (lf 837764098019508268) (lf 114362765934666) (lf 10404369013426501148682)) (node (lf 9076653869361651925158) (lf 1053936877918584872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950551) (lf 9150593984532266614870) (lf 16711950551) (lf 16711950551)) (node (lf 1007709) (lf 7453376399873705295892) (lf 1007709) (lf 1007709))) (node (node (lf 123708011454621) (lf 1080989263955099748) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 7084387488397454164012) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600452128) (lf 111063023444042) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178789) (lf 111060741341206) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 7453277323980437848090) (lf 1138821)) (node (lf 8338730055520019054755) (lf 131951865233432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 8486403088396713525292) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 828743704423596040) (lf 15772459235) (lf 15772459235))) (node (node (lf 1400971) (lf 3457383) (lf 12349374500) (lf 1400971)) (node (lf 33538393350181) (lf 1035953265466703896) (lf 33538393350181) (lf 33538393350181)) (node (lf 1053955576127045770) (lf 9150593966940080570422) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 999900281473581064) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 131950455947288) (lf 111062486171696) (lf 10403111059)) (node (lf 1080969475564880016) (lf 963880281889751112) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1728707) (lf 8634058116775067467840) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 7453340366678639755276) (lf 974899) (lf 974899))) (node (node (lf 121506572181645) (lf 900822189115768890) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178115550791936065562) (lf 900825483422728232) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066955) (lf 9150621011627589025888) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 7010483406417541988374) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3350935) (lf 828753601639006240) (lf 872488965)) (node (lf 56628003282983) (lf 900814488306286616) (lf 56628003282983) (lf 56628003282983)) (node (lf 56629748359235) (lf 8634085127377715462188) (lf 56629748359235) (lf 56629748359235)) (node (lf 125909316706469) (lf 7674521149379438624776) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647185) (lf 3359091) (lf 7231916401692590342182) (lf 647185)) (node (lf 1062946280693907620) (lf 123155772080168) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 7896107285733515526202) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 111059801817096) (lf 15906676909) (lf 15906676909))) (node (node (lf 1286293) (lf 119857237549146) (lf 999907981276201030) (lf 1286293)) (node (lf 12416491669) (lf 1035947771532460122) (lf 12416491669) (lf 12416491669)) (node (lf 14832672917) (lf 8486466154184659615816) (lf 14832672917) (lf 14832672917)) (node (lf 958565) (lf 8191029990041315360788) (lf 958565) (lf 958565))) (node (node (lf 6375858207) (lf 1080969472745799744) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148527) (lf 1080981565829988392) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843421) (lf 101165137092630) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 7674593214670058078230) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 7305766425083811184672) (lf 11074183301)) (node (lf 26940786647049) (lf 900822184887795736) (lf 26940786647049) (lf 26940786647049)) (node (lf 7896134315035445444742) (lf 8412553067204515938358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208400238163494748198) (lf 7453205256490795139080) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695919) (lf 3391869) (lf 8191264187117543702566) (lf 1695919)) (node (lf 11879702695) (lf 1080958479038808108) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 8634058113476532584506) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058063) (lf 828744804203675660) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13745439023113) (lf 119855827861544) (lf 108864805060676) (lf 13745439023113)) (node (lf 101717107957927) (lf 1080992563899269226) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038103) (lf 9150611991234194735176) (lf 14967038103) (lf 14967038103)) (node (lf 16577650871) (lf 7010528441314304147476) (lf 16577650871) (lf 16577650871))) (node (node (lf 53330676293657) (lf 1117010364392734806) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084410014100092207262) (lf 1053968763756265512) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070935) (lf 909817292534661156) (lf 14967070935) (lf 14967070935)) (node (lf 3293463) (lf 12349259798) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760533807327459983364) (lf 3342687) (lf 7305658340891777351716) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 1035937872303685656) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614601) (lf 8855337975369133785142) (lf 114912455614601) (lf 114912455614601)) (node (lf 109412288176133265261609034) (lf 8191102041038283653128) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14026940557) (lf 9060024344) (lf 8191264189316566958122) (lf 14026940557)) (node (lf 62126769446953) (lf 981886983817871418) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595529) (lf 9150666026733141884986) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792527724592) (lf 7010501415318493364236) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 120407194837147) (lf 1008900883591462956) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 864791188308672552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040009) (lf 9150611998930776129622) (lf 2040009) (lf 2040009)) (node (lf 761917) (lf 7674755343157132083220) (lf 761917) (lf 761917))) (node (node (lf 1008911880453079196) (lf 1117019160754192486) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115221553312) (lf 8264979109117012951084) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025212065) (lf 909831586588475454) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227943) (lf 7010483408616565243930) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 7453376403172240179226) (lf 1138823)) (node (lf 55528088969221) (lf 102258474024984) (lf 55528088969221) (lf 55528088969221)) (node (lf 6778560579) (lf 8265105209906579554348) (lf 6778560579) (lf 6778560579)) (node (lf 15504007363) (lf 7674512142180183867400) (lf 15504007363) (lf 15504007363))) (node (node (lf 3020005381) (lf 3441003) (lf 107763145932836) (lf 3020005381)) (node (lf 90673421238059478307651596) (lf 1053968763756265496) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436432453) (lf 9150611981338590085174) (lf 5436432453) (lf 5436432453)) (node (lf 7315742765) (lf 104462731952136) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161240211) (lf 10470121512) (lf 882809992917844030) (lf 14161240211)) (node (lf 1499315) (lf 1035937875927810120) (lf 1499315) (lf 1499315)) (node (lf 14430134419) (lf 8634085138372831739968) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 108861046964236) (lf 811091) (lf 811091))) (node (node (lf 990878240020267148) (lf 1008908580441292858) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 102816351084699) (lf 1080969471201902632) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 8855491123045232099428) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 8191075027137100775446) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 6494019613846566944800) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 1026915279751708696) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 47834057990211) (lf 8634103141776224976940) (lf 47834057990211) (lf 47834057990211)) (node (lf 125909249589412) (lf 6125012661583527231496) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1187975) (lf 3539315) (lf 96768163708966) (lf 1187975)) (node (lf 1433647) (lf 131951865233448) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8486403096093294919738) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929871) (lf 8781587002582412951560) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 30238650343447) (lf 126454307315814) (lf 999910180299456586) (lf 30238650343447)) (node (lf 12349374612) (lf 1026943870812586080) (lf 12349374612) (lf 12349374612)) (node (lf 52232641372183) (lf 8412697192288196706376) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 8191048004439824875540) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966595743) (lf 981894675969933319) (lf 14966595743) (lf 14966595743)) (node (lf 11732412989545260630046) (lf 1053962166686400552) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034775) (lf 936831194120192022) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 7453250300183650320406) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3408215) (lf 7453376406470775062560) (lf 1105927)) (node (lf 32438747504683) (lf 1053944574500093976) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486466157489704943750) (lf 9150422830154240180278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941383) (lf 6272631650169745866760) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731789) (lf 3506557) (lf 122056931524646) (lf 2214731789)) (node (lf 12819226795) (lf 900819991501799478) (lf 12819226795) (lf 12819226795)) (node (lf 5436465225) (lf 8486511182484352008250) (lf 5436465225) (lf 5436465225)) (node (lf 131407411994831) (lf 82472767504396) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1261021641035644936) (lf 126452897726504) (lf 7674755370644922777670) (lf 1261021641035644936)) (node (lf 135802505339063) (lf 837764092583575592) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631495) (lf 9150639012831959007304) (lf 122609976631495) (lf 122609976631495)) (node (lf 206716307161204) (lf 96766955749396) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10625756967207516225552) (lf 1026943869403299936) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738221944865) (lf 6863008545114027376684) (lf 35738221944865) (lf 35738221944865)) (node (lf 14967038159) (lf 101166479269930) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 7453367393773962166294) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79174032212100) (lf 3490145) (lf 6494019616045590200356) (lf 79174032212100)) (node (lf 8633913991695816810634) (lf 1008923970718318616) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490495625) (lf 8412679167994082541622) (lf 13490495625) (lf 13490495625)) (node (lf 131407546245323) (lf 7453250292487068925960) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 11879587985) (lf 100059182202891) (lf 855785096081817648) (lf 11879587985)) (node (lf 91882494649641645491159056) (lf 1053944577855930426) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178546321) (lf 8412616123096857378880) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057660081) (lf 91268860657676) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073901723) (lf 1116987274916986924) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 1035927976698888232) (lf 16711688377) (lf 16711688377)) (node (lf 52233044189211) (lf 9150666042126304673878) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577847519) (lf 114359142055956) (lf 16577847519) (lf 16577847519))) (node (node (lf 2617548835) (lf 10469310488) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 8855274919476792344620) (lf 5033746499) (lf 5033746499)) (node (lf 15101305041) (lf 13556949066) (lf 15101305041) (lf 15101305041)) (node (lf 3522857) (lf 6125057707475405668378) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 90170288537626) (lf 286725)) (node (lf 12013838499) (lf 109961632350232) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 8486367059599694495788) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 7305541231908302716936) (lf 1859683) (lf 1859683))) (node (node (lf 1138699) (lf 3424613) (lf 7010555471708161441828) (lf 1138699)) (node (lf 33538393350187) (lf 1026940568519524376) (lf 33538393350187) (lf 33538393350187)) (node (lf 7181295691) (lf 8265123229802647207990) (lf 7181295691) (lf 7181295691)) (node (lf 131407411765419) (lf 7453277314084833198088) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 119855827861528) (lf 104465416306736) (lf 1543675923)) (node (lf 132504104607917) (lf 981890282352754752) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670224) (lf 8265105220901695832128) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132506990543024) (lf 7453277316283856453644) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 8043618171440365453450) (lf 1008906381149601846) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064422427) (lf 963872580610506792) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357961290) (lf 9150612001129799385178) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16510730430) (lf 7010456384819777716246) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1335435) (lf 3506491) (lf 8781559990880253329434) (lf 1335435)) (node (lf 11611185285) (lf 125351036780568) (lf 11611185285) (lf 11611185285)) (node (lf 15369576645) (lf 8265123224305089069100) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 6272568599774962565128) (lf 1876069) (lf 1876069))) (node (node (lf 702640716170477700) (lf 3342703) (lf 111061680865316) (lf 702640716170477700)) (node (lf 130303739125925) (lf 94568469332008) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315529797) (lf 9150666024534118629430) (lf 7315529797) (lf 7315529797)) (node (lf 7315693613) (lf 107761266884616) (lf 7315693613) (lf 7315693613))) (node (node (lf 1243006692703223812) (lf 105563586355264) (lf 909834889216999492) (lf 1243006692703223812)) (node (lf 12282388643) (lf 1008923974744932438) (lf 12282388643) (lf 12282388643)) (node (lf 1728661) (lf 9150620994035402981440) (lf 1728661) (lf 1728661)) (node (lf 2023635) (lf 6272568606372032331796) (lf 2023635) (lf 2023635))) (node (node (lf 4228128799) (lf 900825487650652224) (lf 4228128799) (lf 4228128799)) (node (lf 855786745484361882) (lf 1026930672914726952) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810525) (lf 9150666053121420951658) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 7453223278585886048278) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 7453277327278972731424) (lf 9463472261)) (node (lf 1035923583015338118) (lf 864791188308672536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 8855491092258906521644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808365607) (lf 7453178234893030866952) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433739) (lf 3449251) (lf 7453340380972290916390) (lf 1433739)) (node (lf 3154468903) (lf 900814493943660588) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 8412679170193105797178) (lf 14027448523) (lf 14027448523)) (node (lf 13503521126143398363182) (lf 7674512144379207122956) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 118209782145171) (lf 94567328481320) (lf 7453376422963449479230) (lf 118209782145171)) (node (lf 65424633159703) (lf 1035953269090599012) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 8412724213885960978504) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130791) (lf 7453205263087864905748) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966579351) (lf 1035937874518523976) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 1053965465221333032) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393488019486) (lf 747685507328426016) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178773) (lf 96767089967126) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122439) (lf 3440987) (lf 111061412429856) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 1026926274868150296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120437257) (lf 9150449851752004452406) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846502) (lf 90169080578056) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5435957257) (lf 9060024331) (lf 909828291207708714) (lf 5435957257)) (node (lf 1450033) (lf 1035927980323160118) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 8634103149472806371386) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 7010456379322219577356) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738740763) (lf 136348502523944) (lf 122059079008326) (lf 50031738740763)) (node (lf 105015642841239) (lf 1008900880973791272) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761481) (lf 8412724221582542372950) (lf 1761481) (lf 1761481)) (node (lf 1007707) (lf 7453367392674450538516) (lf 1007707) (lf 1007707))) (node (node (lf 123708011454623) (lf 1035953267949748324) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389105) (lf 8412535047308448284716) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332555735073) (lf 11812167728) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244321) (lf 108861718052886) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548899) (lf 3522861) (lf 7010528444612839030810) (lf 548899)) (node (lf 15235080355) (lf 125354795368472) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 8043681230626878980140) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 5534689829625983565832) (lf 7181492323) (lf 7181492323))) (node (node (lf 614411) (lf 3359079) (lf 96768029491236) (lf 614411)) (node (lf 24741897609229) (lf 1053965465221333016) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 8412724203990356328502) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458493610) (lf 891813890416492552) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10134659219) (lf 126452897726488) (lf 108863462883376) (lf 10134659219)) (node (lf 1080969475564880044) (lf 1053947876390813760) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107619411) (lf 9150548936441364922432) (lf 6107619411) (lf 6107619411)) (node (lf 1007735) (lf 909828289194442764) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 1080963975456096310) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178124558541550665770) (lf 1053944574500093992) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350219) (lf 8855464099248444571744) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 6051252714582900473878) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3277119) (lf 7305649331493499338784) (lf 1597603)) (node (lf 1368103) (lf 136347495235608) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 9150566939844758159404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076771388835266596) (lf 7231799291609604079624) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 139275) (lf 3457393) (lf 7453250308979743342630) (lf 139275)) (node (lf 130304007577741) (lf 109961632350248) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285802479628) (lf 8486367067296275890234) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 15906726061) (lf 108860778528776) (lf 15906726061) (lf 15906726061))) (node (node (lf 1220755) (lf 117658214260822) (lf 1071964475802632260) (lf 1220755)) (node (lf 12416606373) (lf 1117010365802020950) (lf 12416606373) (lf 12416606373)) (node (lf 1810629) (lf 8043744296414825070664) (lf 1810629) (lf 1810629)) (node (lf 1728691) (lf 7305586274501646270484) (lf 1728691) (lf 1728691))) (node (node (lf 6375596059) (lf 1026926277217255488) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 1117002666804314152) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 9127813128) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 828753600967917590) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 891813892027105312) (lf 10000375941)) (node (lf 26940786663461) (lf 1035927976698888216) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007486189767) (lf 7379535399074901999670) (lf 127007486189767) (lf 127007486189767)) (node (lf 65427854647335) (lf 828750301493461000) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695879) (lf 3187075) (lf 7674737338654227218470) (lf 1695879)) (node (lf 7449468967) (lf 1026915283510263852) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 8265123232001670463546) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090831) (lf 6124994649384040972300) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 963870386419851398) (lf 105562176487464) (lf 8191264200311683235902) (lf 963870386419851398)) (node (lf 11437512780695877238806) (lf 1053968767111741542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134423) (lf 8486529204579442917448) (lf 14430134423) (lf 14430134423)) (node (lf 2023607) (lf 90169885884436) (lf 2023607) (lf 2023607))) (node (node (lf 53328528793625) (lf 1008923973335646294) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325087) (lf 1053967664244621352) (lf 12819325087) (lf 12819325087)) (node (lf 15101321423) (lf 10738376736) (lf 15101321423) (lf 15101321423)) (node (lf 3211543) (lf 909828289865531414) (lf 3211543) (lf 3211543)))) (node (node (node (lf 22541666230281) (lf 3162463) (lf 6494001601647080685604) (lf 22541666230281)) (node (lf 102815948431523) (lf 981894675969933336) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490512069) (lf 8412616117599299239990) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 7305658325498614562824) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 10470088728) (lf 7453376411968333201450) (lf 9731940489)) (node (lf 62125695672361) (lf 864793393506025530) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 9150620990736868098106) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171728) (lf 87970325725196) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 85232590957989897410068490) (lf 864785695515344940) (lf 122059347443786) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 1080958476085461032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711868617) (lf 8486529212276024311894) (lf 16711868617) (lf 16711868617)) (node (lf 1007677) (lf 7674737328758622568468) (lf 1007677) (lf 1007677))) (node (node (lf 123708011454609) (lf 1080989264223535204) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624272048) (lf 7379535393577343860780) (lf 106115624272048) (lf 106115624272048)) (node (lf 1585320401457250336) (lf 114361558327376) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227941) (lf 8781559988681230073878) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 909828290133966874) (lf 1204357)) (node (lf 1351717) (lf 136349911810072) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 8633977040986658373676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 7231790284410349322248) (lf 15369789635) (lf 15369789635))) (node (node (lf 1663115) (lf 3539303) (lf 7453340379872779288612) (lf 1663115)) (node (lf 26941055082509) (lf 1053967664244621336) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398212746) (lf 8486529194683838267446) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584194667) (lf 12349145096) (lf 7584194667) (lf 7584194667))) (node (node (lf 12013723795) (lf 136348502523928) (lf 114361021104176) (lf 12013723795)) (node (lf 1080969475564863632) (lf 981894680399265864) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728659) (lf 9150566950839874437184) (lf 1728659) (lf 1728659)) (node (lf 1007715) (lf 104463000387596) (lf 1007715) (lf 1007715))) (node (node (lf 720662262378037388) (lf 900822189384204346) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911276715) (lf 963875879145439272) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 9150666047623862812768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 7231844335302459260950) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 7305658338692754096160) (lf 1409359877)) (node (lf 56628540153895) (lf 963864884028997656) (lf 56628540153895) (lf 56628540153895)) (node (lf 47834058006599) (lf 8855446056262632734764) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 8191029983444245594120) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647199) (lf 3391859) (lf 7305703377987562766374) (lf 647199)) (node (lf 1062946280693907596) (lf 125354795368488) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 8043681238323460374586) (lf 6376005711) (lf 6376005711)) (node (lf 1080994218402152620) (lf 8781559980984648679432) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220741) (lf 123155772399712) (lf 13289062470) (lf 1220741)) (node (lf 12349489316) (lf 1053962170041974874) (lf 12349489316) (lf 12349489316)) (node (lf 120960373522580) (lf 8634040106774604464200) (lf 120960373522580) (lf 120960373522580)) (node (lf 2023543) (lf 82473304375316) (lf 2023543) (lf 2023543))) (node (node (lf 10805829787) (lf 1116998269764829248) (lf 10805829787) (lf 10805829787)) (node (lf 96111964126363120197550110) (lf 1117010363385823272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 882787998591647766) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 8191102048734865047574) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 7453340377673756033056) (lf 13221666949)) (node (lf 1333091880732508196) (lf 1008908577555300376) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8486430125394151096454) (lf 8486340043499488362550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 7674566185375712411656) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 111061815083046) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 1116987276057837612) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 8855419042361449857082) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 7231799293808627335180) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143619768329) (lf 123154362794024) (lf 111063828348996) (lf 18143619768329)) (node (lf 101717107957911) (lf 1117021360918298730) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650887) (lf 8855473093253559795784) (lf 16577650887) (lf 16577650887)) (node (lf 2039929) (lf 7453250299084138692628) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293649) (lf 1008926172358901850) (lf 53330676293649) (lf 53330676293649)) (node (lf 1581121) (lf 1117019159478976552) (lf 1581121) (lf 1581121)) (node (lf 122610245099679) (lf 909817292937314340) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490073) (lf 7453340372176197894166) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 7453232293481722200100) (lf 79791760605864921497911300)) (node (lf 129205167022243) (lf 1053952271081603096) (lf 129205167022243) (lf 129205167022243)) (node (lf 13490512009) (lf 9150485880549023481910) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176133265261609002) (lf 91268592222216) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10805715081) (lf 94567060045848) (lf 111062083518506) (lf 10805715081)) (node (lf 62125695639569) (lf 1008908581582143546) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353743) (lf 7896107289032050409536) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 7453223273088327909388) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 102814874558611) (lf 1026915282369413164) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526455) (lf 900819985864507432) (lf 12953526455) (lf 12953526455)) (node (lf 16711950537) (lf 8855473100950141190230) (lf 16711950537) (lf 16711950537)) (node (lf 14020074998952721350716) (lf 8191264177221939052564) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 8265006124671624773776) (lf 1080992562489983082) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1597507) (lf 8412553061706957799468) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 936857582399258694) (lf 15101321425) (lf 15101321425)) (node (lf 3260711) (lf 7453205266386399789082) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 108861986488346) (lf 1204359)) (node (lf 10773096719422698307588) (lf 105557411561496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6778593349) (lf 8412679162496524402732) (lf 6778593349) (lf 6778593349)) (node (lf 15504007331) (lf 8191020976244990836744) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887652990688889487364) (lf 3457387) (lf 7453376408669798318116) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 1117019159478976536) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436432397) (lf 8855473083357955145782) (lf 5436432397) (lf 5436432397)) (node (lf 7584194661) (lf 7305793433487435923464) (lf 7584194661) (lf 7584194661))) (node (node (lf 7748434236364146507923) (lf 94568470110252) (lf 891817192172601406) (lf 7748434236364146507923)) (node (lf 1532083) (lf 1053952274437324872) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 9150593972437638709312) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 7674755338759085572108) (lf 811059) (lf 811059))) (node (node (lf 990879889489035404) (lf 1026922978950807610) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 104466155454634) (lf 1116998268757737512) (lf 104466155454634) (lf 104466155454634)) (node (lf 999920078253867162) (lf 9150639028225121796196) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 87970996813846) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 7453250305681208459296) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1053936877918584856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151012419) (lf 8855464070661142249516) (lf 56630151012419) (lf 56630151012419)) (node (lf 1062975421309026468) (lf 6272586614173472079880) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1302673) (lf 3252619) (lf 882806693175001126) (lf 1302673)) (node (lf 3288719403) (lf 136349911810088) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8633977048683239768122) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929839) (lf 122054918258696) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47832447000599) (lf 128653330571370) (lf 13557497930) (lf 47832447000599)) (node (lf 1499191) (lf 1035951070067343456) (lf 1499191) (lf 1499191)) (node (lf 65427317907479) (lf 8486484168583169130568) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986798679) (lf 84672327663636) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579287) (lf 981894675969933323) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405487) (lf 1080983764853276712) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034767) (lf 10067337238) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 828759098526138390) (lf 3244303) (lf 3244303)))) (node (node (node (lf 73735) (lf 3424599) (lf 7674737335355692335136) (lf 73735)) (node (lf 32438613270563) (lf 1116994970222805016) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 828752500516749320) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473613) (lf 3539325) (lf 130853024677926) (lf 3288473613)) (node (lf 16040452267) (lf 963870386285101110) (lf 16040452267) (lf 16040452267)) (node (lf 6510223439) (lf 8634085135074296856634) (lf 6510223439) (lf 6510223439)) (node (lf 131407411994799) (lf 6051225687487578062860) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1261025489527685128) (lf 126453166161960) (lf 8191264204709729747014) (lf 1261025489527685128)) (node (lf 101717107859607) (lf 864785690750451752) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 9150666034429723279432) (lf 122609976631447) (lf 122609976631447)) (node (lf 25233924212) (lf 909828289731313684) (lf 25233924212) (lf 25233924212))) (node (node (lf 87046201075363972919787536) (lf 1035951068658057312) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1441187619047702576) (lf 7379517379178834346028) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967038111) (lf 909820591069544490) (lf 14967038111) (lf 14967038111)) (node (lf 3277083) (lf 7674728322658879438870) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900799099506311300) (lf 3514795) (lf 7010528450110397169700) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 1026938369496236056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027399305) (lf 8486466144289054965814) (lf 14027399305) (lf 14027399305)) (node (lf 131407546245291) (lf 7674611221371986198536) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14027071633) (lf 102263641554968) (lf 891813893100847152) (lf 14027071633)) (node (lf 106114751783085) (lf 1080966175620202554) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353681) (lf 8486403099391829803072) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124990160) (lf 7453250294686092181516) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 120409073868947) (lf 837769595577647158) (lf 120409073868947) (lf 120409073868947)) (node (lf 136352328261814) (lf 1080963973643681832) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398278219) (lf 8412724223781565628506) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577847487) (lf 122055723565076) (lf 16577847487) (lf 16577847487))) (node (node (lf 2885984291) (lf 94568469331992) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 9150422824656682041388) (lf 5570617411) (lf 5570617411)) (node (lf 15101304993) (lf 999913474740699216) (lf 15101304993) (lf 15101304993)) (node (lf 3162411) (lf 6272631660065350516762) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3326251) (lf 6272640667264605274138) (lf 548869)) (node (lf 15235063971) (lf 117658213859352) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 8855301941074556616748) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 7453115184498247565320) (lf 6913040483) (lf 6913040483))) (node (node (lf 106507) (lf 3457381) (lf 7231916400593078714404) (lf 106507)) (node (lf 26941055131661) (lf 1080983764853276696) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181262915) (lf 8634058111277509328950) (lf 7181262915) (lf 7181262915)) (node (lf 129207851638955) (lf 96766150443016) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812111379) (lf 123154362794008) (lf 107763951239216) (lf 1812111379)) (node (lf 132503030833297) (lf 1008911880117026880) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906933904) (lf 8412679173491640680512) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1007733) (lf 7674638245168773726220) (lf 1007733) (lf 1007733))) (node (node (lf 8043618172539877081226) (lf 1026920779927552054) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576115755) (lf 981886979388424232) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357961242) (lf 9150621008329054142554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16510599358) (lf 7453178242589612261398) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1597579) (lf 3522875) (lf 114359544709146) (lf 1597579)) (node (lf 15369347237) (lf 126450682626072) (lf 15369347237) (lf 15369347237)) (node (lf 13490495621) (lf 8412697176895033917484) (lf 13490495621) (lf 13490495621)) (node (lf 13134604257418382426180) (lf 6493929528659879837704) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 774698310208405636) (lf 3375473) (lf 114360215797796) (lf 774698310208405636)) (node (lf 130303739125901) (lf 100066027552808) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436383245) (lf 7379562422871689527354) (lf 5436383245) (lf 5436383245)) (node (lf 892973) (lf 7453376393276635529224) (lf 892973) (lf 892973))) (node (node (lf 151734014066692) (lf 105563586388032) (lf 936856486981271620) (lf 151734014066692)) (node (lf 12282388627) (lf 1026938373254447190) (lf 12282388627) (lf 12282388627)) (node (lf 14832787653) (lf 8855491103254022799424) (lf 14832787653) (lf 14832787653)) (node (lf 2023603) (lf 6493929535256949604372) (lf 2023603) (lf 2023603))) (node (node (lf 6375612447) (lf 963875882433953856) (lf 6375612447) (lf 6375612447)) (node (lf 4362575931) (lf 1035937872303685672) (lf 4362575931) (lf 4362575931)) (node (lf 6510321755) (lf 909801899371872264) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 90170020102166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 96767761055776) (lf 10000343173)) (node (lf 1035927981061849222) (lf 900819985864507416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 9150638997438796218412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 56631493189671) (lf 7674539163777948139528) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695883) (lf 3473785) (lf 104464745218086) (lf 1695883)) (node (lf 4228243499) (lf 963864888726962220) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 8634040099078023069754) (lf 14027448519) (lf 14027448519)) (node (lf 13503516619794991923246) (lf 81373255860236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 819742003734659206) (lf 100064618266664) (lf 7674737351848366751806) (lf 819742003734659206)) (node (lf 11437260579116744491030) (lf 1053967667600113764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12618104422856248573974) (lf 8634085142770878251080) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 8191075026037589147668) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966841503) (lf 1053952273028038728) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 1080987063388209192) (lf 12953575583) (lf 12953575583)) (node (lf 15101321435) (lf 792721503602212896) (lf 15101321435) (lf 15101321435)) (node (lf 3195157) (lf 855785094336987158) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3473755) (lf 8781559994178788212768) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 1053947873035026456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1477224663142154308) (lf 7896107283534492270646) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1071983720075411622) (lf 6272640657369000624136) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288604689) (lf 100064618266635) (lf 12349423658) (lf 3288604689)) (node (lf 26941189365801) (lf 1053942378832674870) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510223433) (lf 8855464078357723643962) (lf 6510223433) (lf 6510223433)) (node (lf 8855513644349823500462) (lf 7453178237092054122508) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10404224882845061103626) (lf 136348770959400) (lf 130855172161606) (lf 10404224882845061103626)) (node (lf 135802505322647) (lf 1026915279751708712) (lf 135802505322647) (lf 135802505322647)) (node (lf 2040023) (lf 8634085150467459645526) (lf 2040023) (lf 2040023)) (node (lf 1007675) (lf 7674728321559367811092) (lf 1007675) (lf 1007675))) (node (node (lf 106113677893777) (lf 1053967666190827620) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389089) (lf 8855256905078282829868) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348688) (lf 107764488560708) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277089) (lf 7674755344256643710998) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 7453250302382673575962) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 126454307012632) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 8265042159511796252716) (lf 15235342531) (lf 15235342531)) (node (lf 6913024067) (lf 5682263782215928414216) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155211) (lf 3408231) (lf 8781442902787499622436) (lf 1155211)) (node (lf 33538124898317) (lf 1080987063388209176) (lf 33538124898317) (lf 33538124898317)) (node (lf 129207314768067) (lf 8634085132875273601078) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 909828288926007304) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10403094675) (lf 128649974185991) (lf 7674755358550294872112) (lf 10403094675)) (node (lf 1080961229026328720) (lf 1080969474155085888) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761491) (lf 8265123235300205346880) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 936849886958714892) (lf 974947) (lf 974947))) (node (node (lf 121506840682645) (lf 1116992772206690358) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 1080966172666970152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350171) (lf 9150612004428334268512) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 6272613643467817746454) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3309887) (lf 7453223284083444187168) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 819749693805658136) (lf 30239321546787) (lf 30239321546787)) (node (lf 1630279) (lf 8412724198492798189612) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382180388) (lf 7305586267904576503816) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 253969) (lf 3482023) (lf 93469628776486) (lf 253969)) (node (lf 130303739076749) (lf 117658213859368) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285802430476) (lf 8855301948771138011194) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175177957) (lf 7674755336560062316552) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537312389) (lf 117658214293590) (lf 909835988728627270) (lf 10537312389)) (node (lf 12416606357) (lf 1008926173768187994) (lf 12416606357) (lf 12416606357)) (node (lf 1810581) (lf 8265105225299742343240) (lf 1810581) (lf 1810581)) (node (lf 135255098540210) (lf 7453160227091591118868) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 4228112407) (lf 1035933476472012864) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 1008923970718318632) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810651) (lf 9396199436) (lf 1810651) (lf 1810651)) (node (lf 3293449) (lf 7305658333195195957270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3490121) (lf 909828290536620064) (lf 11074117765)) (node (lf 22542605918217) (lf 1080963973643681816) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 7896044233139708969014) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208400242012121219142) (lf 7231844327605877866504) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433759) (lf 3219847) (lf 108862791794726) (lf 1433759)) (node (lf 7449600047) (lf 1035922482765021228) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 8412697184591615311930) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090799) (lf 6272568601973985820684) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026205551422750854) (lf 109960223064104) (lf 111063425695806) (lf 7896026205551422750854)) (node (lf 11437512784544503480342) (lf 1080990364876013670) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967038151) (lf 8634103157169387765832) (lf 14967038151) (lf 14967038151)) (node (lf 16577781975) (lf 7453232284685629177876) (lf 16577781975) (lf 16577781975))) (node (node (lf 35736342700049) (lf 1080981567373705302) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819292335) (lf 1080989262411497512) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 10738425888) (lf 15101321375) (lf 15101321375)) (node (lf 3227927) (lf 936849887629803542) (lf 3227927) (lf 3227927)))) (node (node (node (lf 40134926082057) (lf 3277151) (lf 828753601907441700) (lf 40134926082057)) (node (lf 129205167038635) (lf 1008916274136809496) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 8486403093894271664182) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 7453232278088559411208) (lf 1925227) (lf 1925227))) (node (node (lf 10805715085) (lf 10469179403) (lf 108863060230186) (lf 10805715085)) (node (lf 62126769446957) (lf 900822190525055034) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298454544) (lf 8855491099955487916090) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792662171696) (lf 6272631652368769122316) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 87421711769747) (lf 864785695783780396) (lf 122059750096976) (lf 87421711769747)) (node (lf 9076626847213796245654) (lf 1116987273641295912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843401) (lf 8634103164865969160278) (lf 1843401) (lf 1843401)) (node (lf 893021) (lf 8191246162823429537812) (lf 893021) (lf 893021))) (node (node (lf 864779649745649808) (lf 1053968765970890854) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115624272032) (lf 7896044227642150830124) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401323032608) (lf 1507451) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162407) (lf 114359276273686) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 7453340374375221149722) (lf 1335429)) (node (lf 55528088969251) (lf 94560953106456) (lf 55528088969251) (lf 55528088969251)) (node (lf 1613893) (lf 8855337969871575646252) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 7305577260705321746440) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155085) (lf 3359083) (lf 104464611000356) (lf 1155085)) (node (lf 59926672416781) (lf 1080989262411497496) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053962173196812426) (lf 8634103147273783115830) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742821) (lf 1071957875511640072) (lf 7315742821) (lf 7315742821))) (node (node (lf 14161207443) (lf 136348770959384) (lf 122057602613296) (lf 14161207443)) (node (lf 1466419) (lf 1008916278163537992) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 8412724209487914467392) (lf 14698602707) (lf 14698602707)) (node (lf 1007699) (lf 7453367388276404027404) (lf 1007699) (lf 1007699))) (node (node (lf 990879889489084564) (lf 981886982677020730) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911276699) (lf 981890277923356712) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 8855473108646722584676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 7305631311597431685142) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 7453232291282698944544) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 981879282806915096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151028807) (lf 9150593961442522431532) (lf 56630151028807) (lf 56630151028807)) (node (lf 129757741859012) (lf 82472499068936) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 81605370723245044590002182) (lf 3424627) (lf 7453277330577507614758) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 126454307012648) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 8265042167208377647162) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 8191291192222633558024) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 123155772432480) (lf 1071965575314260038) (lf 1237015)) (node (lf 12349489300) (lf 1080983767806247002) (lf 12349489300) (lf 12349489300)) (node (lf 1761367) (lf 9150548940839411433544) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 6272586620770541846548) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829783) (lf 1116998270033264704) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893935505438) (lf 1008926169741606952) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1810589) (lf 909809595953266710) (lf 1810589) (lf 1810589)) (node (lf 3293453) (lf 91269531746326) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 7453367399271520305184) (lf 13221798021)) (node (lf 1333091880732491784) (lf 1026922976333217816) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8486466154191170060422) (lf 8633913996089433210934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143526567) (lf 8191075019440519381000) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187857) (lf 3441021) (lf 8781559997477323096102) (lf 1187857)) (node (lf 16040468655) (lf 837769596718497846) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 9150566947541339553850) (lf 16040845519) (lf 16040845519)) (node (lf 16175194287) (lf 7453160222693544607756) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143619751945) (lf 125353386082344) (lf 114362363281476) (lf 18143619751945)) (node (lf 105015777091751) (lf 1117024659453182064) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 9150620998433449492552) (lf 14430036119) (lf 14430036119)) (node (lf 206716307161204) (lf 7453277320681902964756) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10625612834976808763408) (lf 1008926172627337306) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356260897) (lf 1117021358502264872) (lf 35738356260897) (lf 35738356260897)) (node (lf 14967070927) (lf 792724802137096230) (lf 14967070927) (lf 14967070927)) (node (lf 3162395) (lf 8191210135125922136086) (lf 3162395) (lf 3162395)))) (node (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 7674593222366639472676) (lf 79791760605869319544422404)) (node (lf 6862972516324592599178) (lf 1080973869248479256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 8043744286519220420662) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133265261412394) (lf 6494019600652427411464) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11879456905) (lf 100059182202887) (lf 8781559999676346351658) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 1026922980091658298) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353737) (lf 8043681241621995257920) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 90169349013516) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120407060603027) (lf 1053936880133685292) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 1008906378532012072) (lf 16711622839) (lf 16711622839)) (node (lf 136354475983048) (lf 9150621006130030886998) (lf 136354475983048) (lf 136354475983048)) (node (lf 1941725) (lf 111060607123476) (lf 1941725) (lf 1941725))) (node (node (lf 1008911880453079184) (lf 1080992562758418538) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4765294659) (lf 8486340038001930223660) (lf 4765294659) (lf 4765294659)) (node (lf 15101321377) (lf 13288562758) (lf 15101321377) (lf 15101321377)) (node (lf 3309863) (lf 8191075029336124031002) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 7674755346455666966554) (lf 1335431)) (node (lf 11611185315) (lf 109955994943512) (lf 11611185315) (lf 11611185315)) (node (lf 13490495683) (lf 8634040091381441675308) (lf 13490495683) (lf 13490495683)) (node (lf 15772442819) (lf 81372987424776) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293082253) (lf 3244399) (lf 7674737337554715590692) (lf 95118293082253)) (node (lf 97318390292621) (lf 1080992560946429976) (lf 97318390292621) (lf 97318390292621)) (node (lf 5033730061) (lf 9150620988537844842550) (lf 5033730061) (lf 5033730061)) (node (lf 925805) (lf 7453367386077380771848) (lf 925805) (lf 925805))) (node (node (lf 1220629) (lf 100066028216374) (lf 909831590682116158) (lf 1220629)) (node (lf 1466531) (lf 1080973872201597000) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 8486529200181396406336) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 8191264172823892541452) (lf 679987) (lf 679987))) (node (node (lf 1302559) (lf 1053944576715079738) (lf 1302559) (lf 1302559)) (node (lf 104466155454618) (lf 963880277192015912) (lf 104466155454618) (lf 104466155454618)) (node (lf 999920078253801626) (lf 9150666049822886068324) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 6125057705276382412822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 93469226123296) (lf 4630618117)) (node (lf 127005875298467) (lf 1080958476085461016) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687883331) (lf 9150611975841031946284) (lf 56630687883331) (lf 56630687883331)) (node (lf 129757741613220) (lf 828747002958528520) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1433745) (lf 3375481) (lf 891813892429758502) (lf 1433745)) (node (lf 3288719399) (lf 819749700650844204) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 8855337977568157040698) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897103) (lf 130851011411976) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84022336846697872777953286) (lf 131951865454704) (lf 13960151120) (lf 84022336846697872777953286)) (node (lf 34638307680279) (lf 1053965468576858208) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426780905495) (lf 8634058121173113978952) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798647) (lf 828750302298767380) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 981894679258415176) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 1117012562409111592) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909938767) (lf 101165405528090) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 7305703369191469744150) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3490135) (lf 108862389141536) (lf 188423)) (node (lf 58827831877675) (lf 900825483422728216) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453701) (lf 8043645207327418089526) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 7231862342004387381256) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 3383707) (lf 828759099868315690) (lf 5435957261)) (node (lf 12819226791) (lf 981884784794615862) (lf 12819226791) (lf 12819226791)) (node (lf 7583965263) (lf 8855446063959214129210) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 6125012663782550487052) (lf 16040943823) (lf 16040943823))) (node (node (lf 1261025489527668744) (lf 128652189450280) (lf 111063962566726) (lf 1261025489527668744)) (node (lf 135802102669479) (lf 900814488306286632) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 8265123247394833252438) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130745) (lf 936849887495585812) (lf 16712130745) (lf 16712130745))) (node (node (lf 10625756967207516176400) (lf 1053965467167572064) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1441187619047702560) (lf 7896026213243641315372) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8265145767599913156766) (lf 909820591472197674) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293467) (lf 107762206408726) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900799099506311300) (lf 3539297) (lf 7453250307880231714852) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 1080981565829988376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 936859236700815496) (lf 8634040096878999814198) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307900137643) (lf 8191120055436793167880) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14027202705) (lf 105562176487448) (lf 909828291610361904) (lf 14027202705)) (node (lf 132503030849709) (lf 1116994972639232058) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670280) (lf 8633977051981774651456) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507124990128) (lf 93467883945996) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6862900449933387776138) (lf 864791193073483830) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 1116992771199516712) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 8486511200076538052698) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577716415) (lf 5903651740395191353366) (lf 16577716415) (lf 16577716415))) (node (node (lf 2886000675) (lf 100066027552792) (lf 2886000675) (lf 2886000675)) (node (lf 6644359235) (lf 7379562415175108132908) (lf 6644359235) (lf 6644359235)) (node (lf 123709890896033) (lf 14899175518) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195179) (lf 6493992588950267789338) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286739) (lf 3391789) (lf 7453232287984164061210) (lf 286739)) (node (lf 11476983971) (lf 119857237147672) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 9150449846254446313516) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 7674476113383164837896) (lf 7181475939) (lf 7181475939))) (node (node (lf 221195) (lf 3506533) (lf 7305703376888051138596) (lf 221195)) (node (lf 59926672416811) (lf 1117012562409111576) (lf 59926672416811) (lf 59926672416811)) (node (lf 7181393995) (lf 8855419040162426601526) (lf 7181393995) (lf 7181393995)) (node (lf 1071986469458690250) (lf 855785093397463048) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1812127763) (lf 123154631229464) (lf 7453376415266868084784) (lf 1812127763)) (node (lf 132504104607889) (lf 1026926278626541632) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898621072) (lf 8634040102376557953088) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 958563) (lf 96766418878476) (lf 958563) (lf 958563))) (node (node (lf 88521223397525) (lf 1035927979182309430) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 1008908577555300392) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 8486529217773582450784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 15973728446) (lf 8191048005539336503318) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1335443) (lf 3211583) (lf 6272631663363885400096) (lf 1335443)) (node (lf 15369281669) (lf 128649974317080) (lf 15369281669) (lf 15369281669)) (node (lf 125907571875973) (lf 8634058105779951190060) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604257418382426148) (lf 828744803935240200) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 774704907479523466) (lf 3408241) (lf 122056797306916) (lf 774704907479523466)) (node (lf 97318390243469) (lf 102265050841128) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241787917) (lf 8043645209526441345082) (lf 6241787917) (lf 6241787917)) (node (lf 16175177963) (lf 7674737322161552801800) (lf 16175177963) (lf 16175177963))) (node (node (lf 151734215417860) (lf 109961632866376) (lf 999906881764573252) (lf 151734215417860)) (node (lf 12550824099) (lf 1035945572509204566) (lf 12550824099) (lf 12550824099)) (node (lf 14832787605) (lf 9150639008433912496192) (lf 14832787605) (lf 14832787605)) (node (lf 1859795) (lf 828744804740546580) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 981890280943468608) (lf 2080595991) (lf 2080595991)) (node (lf 4094124077) (lf 1053952271081603112) (lf 4094124077) (lf 4094124077)) (node (lf 761947) (lf 909801899774525448) (lf 761947) (lf 761947)) (node (lf 3211529) (lf 6272640665065582018582) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 855785095008075808) (lf 11074084997)) (node (lf 1035927981531652230) (lf 1008906378532012056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113812943986883) (lf 9150666019036560490540) (lf 113812943986883) (lf 113812943986883)) (node (lf 65428391780391) (lf 8191047997842755108872) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1302663) (lf 3506553) (lf 107763280150566) (lf 1302663)) (node (lf 7449468971) (lf 981879287236476972) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 8855401027962940342330) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090855) (lf 5682272791614206427148) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 963857191810515078) (lf 100064886702120) (lf 108864402407486) (lf 963857191810515078)) (node (lf 11437512784544503578662) (lf 1080989265364385892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967038163) (lf 8855446071655795523656) (lf 14967038163) (lf 14967038163)) (node (lf 2023655) (lf 87970862596116) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843104918) (lf 1080973870792310856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325111) (lf 1117015860944044072) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195679) (lf 101165808181280) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 882806692101259286) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3490139) (lf 114359947362336) (lf 1368199)) (node (lf 102816082665643) (lf 1116998268757737496) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477224663142137864) (lf 8043681236124437119030) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1108012517094375590) (lf 828753600028393480) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5436088337) (lf 109960223064075) (lf 7453340383171314171946) (lf 5436088337)) (node (lf 62125695688745) (lf 1080963976596946998) (lf 62125695688745) (lf 62125695688745)) (node (lf 7583965257) (lf 9150611983537613340730) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 7305631306099873546252) (lf 1974385) (lf 1974385))) (node (node (lf 10404368998033136959498) (lf 819749693805658119) (lf 8191291228506517274698) (lf 10404368998033136959498)) (node (lf 7010591510958326464662) (lf 1035922479140667432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255881) (lf 8855446079352376918102) (lf 15101255881) (lf 15101255881)) (node (lf 1007725) (lf 107762072190996) (lf 1007725) (lf 1007725))) (node (node (lf 123705863938193) (lf 1053967666459263076) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691323553) (lf 9150404810258172526636) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348640) (lf 111063023394890) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293473) (lf 8191264178321450680342) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 7674611231267590848538) (lf 1106053)) (node (lf 15235113123) (lf 128653330300952) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 8412616112101741101100) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 6493920521460625080328) (lf 15504023779) (lf 15504023779))) (node (node (lf 1269899) (lf 3424615) (lf 909828290805055524) (lf 1269899)) (node (lf 59926403964941) (lf 1117015860944044056) (lf 59926403964941) (lf 59926403964941)) (node (lf 981897982089117834) (lf 8855446061760190873654) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1071985919098699946) (lf 936849886690279432) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161191059) (lf 128651921014808) (lf 8191264192615101841456) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 1116998271174115392) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794259) (lf 8412697187890150195264) (lf 1794259) (lf 1794259)) (node (lf 974931) (lf 12349177868) (lf 974931) (lf 974931))) (node (node (lf 121506840682637) (lf 1116992772475125814) (lf 121506840682637) (lf 121506840682637)) (node (lf 94905178124558541550600218) (lf 1116994970222805032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 8855473106447699329120) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 828750302432985110) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3326271) (lf 90170691190816) (lf 1089541)) (node (lf 30239724216359) (lf 837764092583575576) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435608825923) (lf 8486511174787770613804) (lf 43435608825923) (lf 43435608825923)) (node (lf 130307497681061) (lf 7453160220494521352200) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 385041) (lf 3506545) (lf 828759099599880230) (lf 385041)) (node (lf 792728653582860428) (lf 119857237147688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 9150449853951027707962) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 8191264170624869285896) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537312389) (lf 119857237516378) (lf 936857586492899398) (lf 10537312389)) (node (lf 12013838485) (lf 1026940572277702746) (lf 12013838485) (lf 12013838485)) (node (lf 1613973) (lf 8412679177889687191624) (lf 1613973) (lf 1613973)) (node (lf 991349) (lf 7674521155976508391444) (lf 991349) (lf 991349))) (node (node (lf 6375596055) (lf 1053947874981527616) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211743) (lf 1026938369496236072) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853149) (lf 720658412006014998) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 7453232285785140805654) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 12349341728) (lf 13221601413)) (node (lf 26940786663433) (lf 1116992771199516696) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023044291) (lf 8043618185729653817398) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219110) (lf 7305631303900850290696) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695903) (lf 3375485) (lf 7674755353052736733222) (lf 1695903)) (node (lf 11879702699) (lf 1053936881274535980) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 8486484160886587736122) (lf 16040714443) (lf 16040714443)) (node (lf 16175194343) (lf 6493929530858903093260) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143619768341) (lf 117656804573224) (lf 114361960628286) (lf 18143619768341)) (node (lf 93696104730988573316399126) (lf 1117019161895043174) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577716439) (lf 8855464086054305038408) (lf 16577716439) (lf 16577716439)) (node (lf 16577781943) (lf 91269397528596) (lf 16577781943) (lf 16577781943))) (node (node (lf 53328528744465) (lf 1080981567642140758) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819292319) (lf 1117018059967332392) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099727) (lf 101166076616740) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277079) (lf 999900282413105174) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 7231871364596804927524) (lf 79790579942186610048679940)) (node (lf 129204361715875) (lf 1026930672914726936) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027399367) (lf 8633977046484216512566) (lf 14027399367) (lf 14027399367)) (node (lf 61030076604459) (lf 7674593206973476683784) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 10470121496) (lf 7674755355251759988778) (lf 11879456909)) (node (lf 35737416572945) (lf 963872585308356666) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573321) (lf 9150639005135377612858) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 6493992581253686394892) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 102815008792731) (lf 900814492534374444) (lf 130855843250256) (lf 102815008792731)) (node (lf 9076653869361651826838) (lf 837769590141796392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040033) (lf 8855464093750886432854) (lf 2040033) (lf 2040033)) (node (lf 892989) (lf 108861583835156) (lf 892989) (lf 892989))) (node (node (lf 1008894837821505680) (lf 1080990363735162982) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115624206496) (lf 8043618180232095678508) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321437) (lf 909831586185822270) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 6272613645666841002010) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 8191210137324945391642) (lf 1597573)) (node (lf 55528357437477) (lf 100059182333976) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899512387) (lf 9150485875051465343020) (lf 4899512387) (lf 4899512387)) (node (lf 15772475619) (lf 7453151213295266594824) (lf 15772475619) (lf 15772475619))) (node (node (lf 3020038157) (lf 3391851) (lf 7453367401470543560740) (lf 3020038157)) (node (lf 90673421238059478307651620) (lf 1117018059967332376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8634058124478159274122) (lf 8855464076158700388406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 893035) (lf 7453340364479616499720) (lf 893035) (lf 893035))) (node (node (lf 12013756563) (lf 10470088744) (lf 130853695766576) (lf 12013756563)) (node (lf 3959873587) (lf 1026930676673052744) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 8486511185782886891584) (lf 14430134467) (lf 14430134467)) (node (lf 1007667) (lf 7453376395475658784780) (lf 1007667) (lf 1007667))) (node (node (lf 990879889489084556) (lf 1008908580172857402) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015911211163) (lf 1026926274868150312) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 9150621013826612281444) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 7453205264187376533526) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 91270202834976) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 1008900880973791256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 8486529189186280128556) (lf 56630687899719) (lf 56630687899719)) (node (lf 129757741858980) (lf 8781325793804024987656) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1187979) (lf 3506547) (lf 7674638259462424887334) (lf 1187979)) (node (lf 1062946280693858444) (lf 128653330300968) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 8412616119798322495546) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 114358336749576) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 30238247673875) (lf 125354795688036) (lf 936859785516154954) (lf 30238247673875)) (node (lf 11946721428) (lf 1117012564825276506) (lf 11946721428) (lf 11946721428)) (node (lf 47834326425623) (lf 8265123239698251857992) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 7453178241490100633620) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819112095) (lf 963880280480464968) (lf 12819112095) (lf 12819112095)) (node (lf 11732417495893667069982) (lf 1026940568519524392) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1826911) (lf 909809596355919894) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 6494019608349008805910) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 107762877497376) (lf 7231862348606289805445)) (node (lf 1400875) (lf 1035930175722176536) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 8855274924974350483510) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 127008828350631) (lf 87970057289736) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1140957193) (lf 3473789) (lf 114360350015526) (lf 1140957193)) (node (lf 11745452199) (lf 864791194482769974) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 8412724206189379584058) (lf 1712209) (lf 1712209)) (node (lf 16040943847) (lf 7674521151578461880332) (lf 16040943847) (lf 16040943847))) (node (node (lf 1261025489527685140) (lf 125353654517800) (lf 122058944790596) (lf 1261025489527685140)) (node (lf 105015777091735) (lf 819749693805658152) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650839) (lf 8855491107652069310536) (lf 16577650839) (lf 16577650839)) (node (lf 206716307161204) (lf 8191147083631627206676) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10625756950164884619280) (lf 1117012563415990362) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 35738356162593) (lf 1117024657037197352) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 11141079078) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 7305793441184017317910) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760605869320014209030) (lf 3440993) (lf 91270471270436) (lf 79791760605869320014209030)) (node (lf 8633859947400709554314) (lf 1117002666804314136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 8265105215404137693238) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288167125515646877738) (lf 7010528434717234380808) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14026940553) (lf 100064618266648) (lf 114360618450986) (lf 14026940553)) (node (lf 91882494582086001678942224) (lf 1035930179346415674) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085524113) (lf 8265042170506912530496) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507191877809) (lf 7453232280287582666764) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120409073885339) (lf 1080958477897957420) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184567) (lf 1026920777309929512) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 8855491115348650704982) (lf 1794139) (lf 1794139)) (node (lf 1933532) (lf 8781559987581718446100) (lf 1933532) (lf 1933532))) (node (node (lf 1008911880453062800) (lf 1117024658043895920) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5570601027) (lf 8633913990591875072044) (lf 5570601027) (lf 5570601027)) (node (lf 123710025113761) (lf 936859781019861066) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457321) (lf 87971265249306) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 8191264180520473935898) (lf 1597575)) (node (lf 125905692565667) (lf 117653515862040) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 8855401020266358947884) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442787) (lf 5682272789415183171592) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293049477) (lf 3285391) (lf 108862657576996) (lf 95118293049477)) (node (lf 130304007577771) (lf 1117021358502264856) (lf 130304007577771) (lf 130304007577771)) (node (lf 6241738765) (lf 8855491097756464660534) (lf 6241738765) (lf 6241738765)) (node (lf 7584194605) (lf 7674728314962298044424) (lf 7584194605) (lf 7584194605))) (node (node (lf 1243006692703223812) (lf 100066028249142) (lf 12752191550) (lf 1243006692703223812)) (node (lf 1466515) (lf 1117002669220626504) (lf 1466515) (lf 1466515)) (node (lf 1810643) (lf 8855464081656258527296) (lf 1810643) (lf 1810643)) (node (lf 111830139851395718072385586) (lf 111060070252556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214846491) (lf 1080966174479351866) (lf 2214846491) (lf 2214846491)) (node (lf 104466155389082) (lf 981894675969933352) (lf 104466155389082) (lf 104466155389082)) (node (lf 990912328639266970) (lf 9150639029324633423974) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 6272631657866327261206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 828759099197227040) (lf 2483200005)) (node (lf 127005875364007) (lf 1116987273641295896) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 8855473077860397006892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 7010456377123196321800) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 3408249) (lf 909828290939273254) (lf 1695889)) (node (lf 4228259887) (lf 837764099160358956) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 9150485882748046737466) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 7231790286609372577804) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517438318590189256710) (lf 136349911933048) (lf 15973417070) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 1080987066341130336) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672326) (lf 8855419050058031251528) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 7231844334202947633172) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579355) (lf 1008916276754251848) (lf 14966579355) (lf 14966579355)) (node (lf 12953575611) (lf 1026943867054456872) (lf 12953575611) (lf 12953575611)) (node (lf 105784551419033653416149022) (lf 909811794976522266) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 7453277321781414592534) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3359067) (lf 7674755349754201849888) (lf 319495)) (node (lf 58827831894059) (lf 981890277923356696) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 8412580088802280210486) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 7453223270889304653832) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731785) (lf 9059893259) (lf 7453277332776530870314) (lf 2214731785)) (node (lf 16040452263) (lf 1008906382558887990) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 9150593969139103825978) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943791) (lf 6272586616372495335436) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269787) (lf 131950455947304) (lf 8191291226307494019142) (lf 1269787)) (node (lf 135802102669463) (lf 963864884028997672) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 8855419057754612645974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712122552) (lf 12349243412) (lf 16712122552) (lf 16712122552))) (node (node (lf 106113677910173) (lf 1080987064931844192) (lf 106113677910173) (lf 106113677910173)) (node (lf 1441187619047604256) (lf 8043600165833586163756) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 101166881873968) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7453376400973216923670) (lf 3178785) (lf 3178785)))) (node (node (node (lf 109960357789828) (lf 3375461) (lf 93469494558756) (lf 109960357789828)) (node (lf 1417261) (lf 1117010363385823256) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 93467615510536) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7674638256168252833928) (lf 109960223064088) (lf 12349472816) (lf 7674638256168252833928)) (node (lf 132504104607919) (lf 900825489059938368) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008921229322158224) (lf 8855337980866691924032) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1085498367919390896) (lf 828759097855049740) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8043492070650799079562) (lf 900819990092513334) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638710399019) (lf 864793387331960872) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232909905947) (lf 8634085152666482901082) (lf 52232909905947) (lf 52232909905947)) (node (lf 16040845503) (lf 6051225692985136201750) (lf 16040845503) (lf 16040845503))) (node (node (lf 11208532131) (lf 102265050841112) (lf 11208532131) (lf 11208532131)) (node (lf 97322144410151951708749891) (lf 8043645201829859950636) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101206689) (lf 15972917358) (lf 15101206689) (lf 15101206689)) (node (lf 3244331) (lf 7010501423015074758682) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p38761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4978c4c701a54bbe0a2801324094bb61eb81d4a5d7121c5cf484390861e9211cc23901694ba61619212a5cf024416780d28927024c24952e581f207ba927c0b5249e04fa24bc093092d4b860d4808725c14b8e1a09224a5c3041c1a09274a5bf09940038164a5bb49dc3ff47c18f8202d296dc05b02a604fa958c15325614b663db80b4a42f485c11b52cda59a02d296bc1310a6522ce46988b30e3d4b5602d824d006a01ba969c38707654b469078076a59f1004228525982a6037c12782bd244949362f084eca44b016c926886f0fea08d400380032449493602d87ad0fa2496211cd24d04714b363de882b913e20aa965c107034e02241c3834102ca4adc92887d8a463003405a92310f1d4b264378802a58f01940e18551028d4b16085928a909320c442452c3905a4b0643787dca57f1ee405a5233870e02d49198164a57b0b5437d52bb8f8a047a95cd27903a949060ff9240a56f041c09e52b58b4a142c2dc8584a413019c90452b387520ba41f0481d91a62072958c05b01be06840ea813d24a21f8a957c89f10014ab613092ab81364aa6401886f0f694a9e07782a706114a9604680ef054e49a2951c8c1106d4a861098336a53f0b4412047578eae4a763b988bf11a623423fbc8ad0fed48a691481d8a53702ec0639252a4130b4490452998a0e179a430c8d310c14a5e92887fe9183230c46052958f7e02d2932c37307d947263fd91c905e9206e0fe926524251e8e1ed87a310354a4e0f483eea5230fc4947c0ed24191f163e288cd0f4d4a3626480d2a51701940e0835702894a261f280f303d94a1e1309285816a48c43fe528391961fea940c0eb00f149fe1e982f8a4fb07f4324823aa4f722ec3f852798fc649de45d87a8a4d7017c127926aa4eb017405a924f028149ce46e881aa4e303ec937c5ff03e949b63fe925505ed49ae019806e8f6323343d851958e3e1dcc8ca88b082c71edc3fd80b502c60992934c04d0141499e044805f03fa496c932c26124c71fbc930c8cd0ff9493692687f0a49307a41f8479980be496a3c6c7ed0fea1e343cc87a5108e49223ddc7bb016949269248072908b22ec422525f8fda496a92ec7f510de211a92dc1fd046d496603780010279495e04d82f50f624956466880ea4a7011403c524ba49602d2928c8bb0f99493e3e6924d91761eea925c7bd238604f2408c799102149260028440a41b02340c5920ca48f232c3e4479180ba1e42922c05d006a037c0a9924380de483e05a920f0f49490616e806706aa090291fc89f0fb548f61aa8332a4770f4c0ea51cba3960bd2911d2230fd948e60d3813ca46f232c3f65235919a1f5a421c8cb108548ce3eb9231919a1ee2917c7df03ad48ae072922aa45b0f4c257922b83aa48a605a920f0fbd060604781808f2b02ec1844791820e02d43db87b90f761e343c887950fbe1f5c3e681d702ce16e409f5227821605123e7c7cf113e1fca912c13d00de1f24911c8cb0f4948860ea921f823e1f8490ec8cd0f8948560489214a4371e643fa5219808601e244bc8d3112d485e3fa80b50f321efa90ac2d904f106160478184a42707f411a418582220612908c2f5016a2034907c8cb0f6d483602580a0a417019c16e920983fe0902455c06300fd1e763ce88aaa40f012403d520581e601e2901c08f0309206636787828f431e8440c52018412082c39651ff8e6a1d528f4d1e910351e6e460879b106e0f6a8fec79f0bd547ee18c8334a3e71dcc2f491f311a11e7e43c879f10760f72419d1b700591e8e3d18832a3f308040268228a3ef0f741a491f59066204e46e8812a3e7234c43a471d8e3a0d228f8c13b069122d645a871ea3df1d043c151ed822e1cb28f5c0fb07e11f4e3cf87d29047219c43d882290bf237442f51e991ba22f28f3c0f90611215e46e8856a3cb0e741cf832704ed478e18382ff01a5478601380290c41477e10782db04ed477639f813b0a81476e16c8274a3b30b5c13b51d78eaa1794283c8c1118621da27ec4fd017e141a101c20304020e828eac39d0742474e048820105b209da8e6c4d1239947461df839ca39f018c07a8078a34f10248d351cd8a9a46ba8e5c7ed2393232c40651c789a2070c2ae85dca38b02fc06781eea387227c3e751c186360cca8dfc0c5019600b28dec69b23771cc431691b98ee6220c46188d4a36f080c102872ca36b01a42658450a36703cc0da81eca363131c8d7c1b90bb946b6079886b80c601e20fbc8cb10d507c60fb80bb03e146ae03180f500f946a607c83e90621469e04984cb091d46962fe87768be306e40f785f10eed468e0498403234511de262806908d21004229407b80c603dc23b807aa347130c24751a1898a11c4228519f8ee60f6c46888d31069467611382210059466e2d38763090e1a5c8ccc583232f1dcc42f919591ba233a8c9c2db04f1464610382748ceb1d8c34b84870ce9463e39787570c4e463645f888191a622028c5c7630b4e121c2c4518989de13dc06947598e5e1cdc3ac5187823205fa8c2c7270e46199c33082df04811d6e397875aa3071cbc8c0c7390eb145fe58683a515f545f62888513005945ee34f82ed0de145e63b28317075a0e941c54249840e0b5c12451778b4a1d8c2dc850b0b0545d62729170a2e71a742d484a884a708cc12947558e5e1d528b8c43708c9) (ReplayFast.packedGroup 6 0x6a41c380db050a09943eac80310de1ed43ee809b000205923e6c1fd01120afc0d683410faa1f347728ff3050a0f5c13092c10ff9116622c82648fab0d040fe808900be0afc3e68ee5050a09843ff88bb0fe2484c12591ad008e40023e6c341035a07f404482bf070e20a23e4c2bf2156401c7d78ef7011206a41c38107050a17de1318459900621bc3ee8164886706a402f8341256d105e2fb91b08473010c075886a82c708e441690c3220240548738e971fa6017c15e824f010e44740fe80e1034e058c0a9815120a63d84076841682c710cc0d380e103fa021c12782bd00be058c3e6443b820e069c07080870f4a1ea446588bb0f921f543fd87e325b6059413081d707060a1c8bb85a5232d058e08381a701c207f4043824f057a017c019926b0f4a232c3c587c90fda058c006813f046e12bc1f9843b0a6a450c0348458886703840fe824f057a2f7c21990528f9b3d843e6926704c218fc3ff87fd117623343d487b9101e01bc03b80b505ee00dc21a8c5c8f9b0a04990445980be1f3422c87a50c7e232c92f47cd80de01dc01b845b259e4502219c153020e069c043805f02ce1f643eb88bb119a1ea43e687f10f721f84037807725b608dc05a81d7006e10cc31f84df18912f7e0d380e103fa021c12782bd00be03b497681511ec2105e0c5920d082e09fc8a582610ffa23343dc880f25f60bd45ef9148a5db041c0d380e103fa021c15e92ed04c21ffc45d87a924d64b547b093218662424a976c0e1010e09fc9478f6124d61e9446587d502cd05ae043816a905b08e441690b5215639b48038faf01120e1c0d4810725da059298dc7fd119a4c6641383b4a62f0cc4839526981120234132826303f609fc9349072885f1ffc3fe88bb119a1f343dc842f027d4bb608381a901c20e1c04482bf0fb21f5c3ed88bb119a227c3e387e110020994131800304fe4c5c81a815325d94c5e9478f4d02a2047a985c10703520e1c04482bf2616059298ad31502821f44989d31307714c562de92cda59a0ee2985c05b01121f643ed88bb113e1f3440092b704c6054c0a8827f206a4a3c7a6482d847220b41a08fe8a5c30f5c1da52d3810e062c0b281051e5920b6164805f105a390c808900d1f0a0384127808903fa06b492c9213244a3fcc3f8815111763cdc3ff928f04fe0982416c2c9010e06a441681a90592023486f8fb91cf2496412780e12076489407681511ea6062c02580a2a58707c440dc5fb0eed105e0dc85f503dd08e620b8239103642d48558e6d200e3bdc15f808925570e1c0708031050a4aac13151cd857e0ed25efc3d30bfe07c240dc341262a3e1211cc4171036105c5ef8087035208e485a90ab1dee0afc1c382850fd2098a11cc1a9010e017c16482391d06437c7df8f03070e07f408380d7006209943ff87fd117623343c987cd0fe21ee40068141047602d41f9843b0a6a18fc2579107190b01a422c4239859206a40438239105b0e1c0fe882984ca1fa63fe88cd104e0ee211cc2c90352021c2bb8fb91cf23bec92c824f01c240ec41487e9037217d411c81f5239a177407d90eb0a6a43bc25892e08fd306a416480e1049e48940a88f5321c6496481d803100be021c878882d0bfe43bc97d87b70662232c83e87e903f20a4c10d482da1e220b4164805f0352021c64292e1095e16ec25e84b3191a43ac877931d01f611bc2824c858b7a16e405a8c8d0f6e4c744658c8f0f5e0bb404d4829820e0b2402f81a9010e15dc1e9882d21e206e42fa82390bba14d41db814124a220a2416c1070592017c0d48087076e20a441688bb10de1f343df8141085f16f405a4417a186440480a90e71d2e3f4c788805f057a021c0fe824f01c2069c0838031050a098493387ff0ffa18fc45d88cd0f261ea43dc880f001a01cc05a82f7082e10bc62ec4e1189345048a1847722912f7e98d8bdf1037401c72190111dca403402f82c9049e0214142881a97bf4c6c04381a9263206a404382c917be437c7df838703fa041c0b5c16b255e09925efc2c917be0f4c624824f261e43ca11cc05f095e134426a823921d6192487a4c498352021c73c8e2f070e4b4c08392c302d52f7e16481a9010e2f7c62e8c49049e321408381670fae4b064668827076d312673c8387073e312262ec2c900be06a404383d718ba321408392c11cf23bec81d80e1006206e42fa81f501f6059c87787d90fae22ec46687a90f7201cc26c80b4a5830b2402f81a9010e0e1c9604c858592017c0438fb91daa0e1c909828524c6098a62ec2c90352021c12782e91cf238bc1c38107262d2f7e9858c8518ba4c7464382ed17be4c7e35582b2a63b1b243c3531ba636401c1a08f84a637021c0d49315263342d48558faf1dee0afc1c38107050a4c5e0b58263255f4abc3ed5315810e0b241a08fbf1c5e3ee476a80e1070e07f4018828525560992989c86f10594c3e164805f03524b4c9879212a583484c0b592c10fe94c4616481a9070e484c1dc930f8fe222ec414530da1fa093c746530b8b424c263918784a60f42fc1a08fcaa60b06b491251cf808e473a981c8cb0fa9472e909825d23954c0601d809a827b040c0a7813ca5ff07fc1145285a50a09928c9c09123254bf6268866aa5f703a425980b4a5f3010c8d647bd8f7a02d297bc04723594b2e02f92caa5eb03f426280d2a5e7)) (q (ReplayFast.packedGroup 6 0x234052424180ce0902248c093092112560498494848b019c122424380ce090a123c067048d09f6048827c84eb024413a4277812209da13cc09104f1115e048919084f7024413d445380d2114a0a2c0650289052e032814a829b01940a6408180c60202050c08d0141029e04680a6829301940a4414780ca051a03ec06300f91156047918682ff023c0bf417d811e05f20c1c08f03051146034845485ef01a422b424980d2114205ac409236901fe02391aa80f7019c124407980fe01e48619101202a439c02f82bd010e07f417b9053033e03943e48f11050a09843fe8803119a21bc3dc87b5016a026c0178031007a01ec74b47c9a2020bdc8299015033e439c04387ed1d2e17dc3e48f60901f472413047c98216039403281450292070c8a587c90faf0a04849833122391f260fe82bd00be09843fe88cd0f7202d43d4c4bd0aaa450a2fbc0e5020a055401987d685ef439c0fe9015010e440415e91071ec20bdc78880db050a00e495642f7a20e3d8480a82f51d2e44040da90e700ca052c17b81ab0aa2452a17bc033049e038408281fd010e0af402f85550aa2450c3db914a85eb01943e4407980fe01e43d482f520223a0c85a90df1e06021c0d482c9070e07f406b8265100621bc3ee90fd234220347aa828b0662422217ac2bf0bee203c8038e431dca40347f9824f010a0a140fe826105ee0bd2407c2bf010e06a4906880f1cf23bec81d80e1049e00c41eb8fbf24ae3d4c149907d0662438a414d2b900dd203e02f81a9010e0afc032838703fa20a4132814502921ff40e188cd0f7220b407080b5101e3c7425e92278aaa3c5a90bc03124270cc4779482d857e20b4702520d810e0afc8558e6d25563bda2fbc5f721e5443e0708033020a1f5a3dbc4bd016a485c3db87b9119623343d2878f00e610c400645f7a20e0afc04485f71e6e401c7218ee5006607f40708285255917de88381b5057e01940d483870bee051415f81fd105117de0448ef71e9a0a1408285f6a20f06d4821c065244d1ea603c807f0f52404474190b521be021c0d4838700b60b240fe82650ffa200c466886f0f721f745ef904301be02d48d08f55021601940a281490386443c25e8555220d4686043810502c92f7e03281b5105205123d4c07900fe1ea480690ab1cf2021c0d4805f049e468481d83d71f7e2f7c7a952058c3a00b25efc10b00960f5c15f8065028a052405d8bdea39b0cc483e51a1836a03b48558065029646841e990e303ea15a41bd51a1836a01940a28013029603b4127805f0352021c15f8bdf81c202342aa855121d643c425e8bdf242143a60198c4981c21f5e95d926a8f5301e403f87a900ca1f5c02f81fd1892390c7f990e91e6e042c0a281492026070c80f81a301c2022415f91a1119a1ff4130828123630cc480051a18f7202d425e85552031465e02580a2a1d30f5c0d18fbf81c2055495c926a989307f402f8089057e01940d4838704ca1ff446687b9104e3efc624810b028a05240e190e901c202d48cb83d720c212f42aa9058a32f06a48e650e983520afc9708e509f7f0afc0fe810508b1312615f808903fa0e1c13287fd119a209c0d492e11e851f5e04482bf200e40d40d4838707ae4c6446687d70ffa4b7a3edc1550fea07523d4c07900fe1ea43ed47f181c249aa3d4c1fd036a0afc03281450296004c01481010216116479b87a903621fc23d4ce430066093c07081fd01da022415f808d00ca1ea45ef82608fe3154480f47a983fa017c04487ff0ffa22ec46687930f521fc43dc800d00e6496c05a843108b618fc257845320311f6e03f9007036a01940a2810100260e1c0d480ed01120afc04681650fb6227c400826317bf09fc052416381da028e04680a280f301fc0328079202242d486f808703520e1c16481fd04ca200c43787dd02c611640828bdf1ea91f5603281b50289058e043810102c901e603f82bf0faa01e4806808702c640ec07283d70fda3bec6248c5d805e011c83e824b0526495a624c0650f2d2f7e94d81448f2f1e5c77d407982c61fb403c9020905b036c407c285101901e615f81fd10520194407824b028a02ec94d8079008e11640828f489053040422c480f857e02240fe838704ca1ff446688270352203c14292e11dd1203e15f8089070e09943fe88cd101e0bd477480db101b02241c38265100621bc3da84590002026a17ac2bf01ca0f5c17a47fb850a0a047794459811206a41c384588fab0afc8559007011206a41c38163206a03943f68ef7050a1f5413147f581121f943f0889f119a20043eb92de8fdb010c032928085ef49543fe416380ca06d4977407f82c60bdc8619101202a439c7e9805f057a021c0d381fd0f9a414c07282391e220a1413087fd1006233443787b90f6a02d404d802f007a01ee8a0806300fe01ec23691490962450a3e6d2f91e221f343ecd2f721251f3615e808703fa0a14130880310de1ed406d93008f93010c90242f785ee404485a90df1f7e021c0d48387059207f41a0882885ef0afc11c87c90f9a40347dc8efb010e06a4083834105ee1f4683e80470f7f018c3cbc07900fe03dc23c90ef094a43a217bc0db00be018c0fc824b052600ec11a87f50fda21bc46587bf0f2e1f4440680b5001a050417b83f30872137429a90eb234243ba3e6c2bf011207f43e68f851daa) (q (ReplayFast.packedGroup 6 0x3a411c8ead1d1a03b40db83e524dd4b7e1e8874925bb0b843c04c5d81da01e4869823902c6385c10d8e5f009a1f5c62e52db85c2034c25784d5252a06ac75748d986ae236262ec04d01da06dc0fe82bb01120984407926b0ffe0f4c93d81f5046a0cec7468c5d1d5a40448d24c5d8dd23acc1708c5d07a14b663608eb2a59f1d243c052c184c24b243da920f205a4adc198904ca573070482152b79dd24a047a152b59c0a4a0470b52ab907a1dca954c4f50e054a7e0db91daa51306dc0f652818072026a93ed28f031609fc40783d303d949b611c8e50a4d70aec9368260a4d312bc35e80d305c2419210dc1fd05760a0410d8260a4cf12cc25a925f9d5e1dfc75947eba1be1dda10dc1fd0ffe1fac10d525d897a4a5292dc11306691f3e7aa87cf1e05217617080d2843700fc10d484190ba210292cc7c30241495e04d87b324ab1f1c08f44e390be16ec2c142f983b6138c17c5253833e00cc414443b81e2029212dc10702a6067c15d87a52606059c0b2825b087549360fd8035248b098496e806ea473041401983b689bf137c0eb5219944e4c7c50a520f807607ec906c09b255209828efc1ed23b707d42d98198a3b31a748ca51c981f607ba8d0c773107a0f728c3c7cb243a047a202c407080a1cb286fc04d20230ab40524c5d86560e8246cd28b0296044c1d083d105c21f363a485c90f010ede95d806e84c71ffc3f5821a80f301e419d8263076e404222cc0f307af011443543b788b2098c3e683b721ce0f5c871479791a221e42f243d79df640ec1eb900d11b241f43cb8e79230e46823cbcefb20760f5c80680db010e0af40318c5d0f2d236615e824b01b600ec14988d8876f1f3413182bd08b201e419d81fd21be200441591c9076e40528e4c26300f20cec0fe82bd08b2437c400882b0f9a47248a680db050a20328e5c331205947267748f1107ae464286fc26121be0a1477247cd8f9a43ca8dac0fb09fd46ae90787f08fd31fa40a351a186623d4a3e6c263057a116403c833b03fa1f34772828504c21ffc93d82350496093c80092f71c85440693d8f548f9b07f415e90df0ffe200493d882b046a093c88087cd1d2d440615e838703520ee286fc26504c20e1c1428f1088b3098c03c84590676404688090110352437c8b9c387058a07f43ed445988b243ca3ebc27f0149058e025818b02c5116613182bd047201e419d81fd08b245cc74b901520a6093c2fb8f551ec21fbc93087d704c145ce0fe82bd067645cc1278e511c860f5c1c39191104f09949308826a2e707f415e833b1eaa1fbc3f99261105609941c383b79fe60f5c0d183b68fd31d441b4445983fa0af419d80ed08b23a5c1278f550fde4984130827f05021f74849445983fa0af419d87e90496093c72f8e43009a058c0c58459020a385a3f4c0ed03fa0af47aa87ef24c20994130838704fe0a0480087dd809a02923edc7e904c90dbe08288d486cf0d9c392836e87674974220426380f20cec80390c3215642d41c382c503520ecc77b82850fd2098a1d9d007218606a485582c5070e42d403c833b047239b407087dd206a0f5c1d987db104e3d34930826503f641cc19890be8fbb401c9858faf036a06a41c391730fba062c7a6517381da0b140f6926907a6200441583b28fbb401c08281a9058a0e1c0b293130fb923760d893148fb7067c3ed442f835e10ba46dc05f23951e460d58790901f0aec407480d858a203246cc08524ad1e36030878c91af068492248d5858a1162469c05f2621233e259924c919b018493e413d834204f2465c0f52431230e03492f49177068496d48b583424962456c2c324cd01ce02d807280df016c037407580b601d2038c05b00e101de02d80768cef1d8433b46738ec219ca338c7610ce1161e3b185868b071d8c2c146298e6218a2315c7310c5505960438164846b017c11a4261811209820b3c08702cd110603084408137021404d443f80c210fa222c0610889110e030844282d3021c0b4423b80be08ea11bc05f046d050602e8140827f017409f48a389d245ca132c08904c90e2e3b2838a8b131d8c2c445858ec616121c8c76507210e3e3b2838e871b1d941c642638112098a316c7310c59189639886248c4f1cc431348a180ca494a44fc8c31169223e461888e90b7230c42d48179186205a441c8c3110521ee46988ce87ff234c1ff484f91a6213a403c8d3100d003645d800c8fd722ec3f547c791761f1a41fc8cb25b11e2e465878a907b20fc41e4825907e2092405c83f10151fe641f87f890f321ec43c486790f6219a42ec87b10b9214e43d8852909b21ec426489b915a226a448c8ad112121464568850909722b44254885915a22123c9c8dd0f25225646e88949117237444548319062228a438c83110e121be43788a090db227c43647e5913e1f923c7c8cd0f1d1dce46d877291a323643b948cf91a21dca45cc8cf0ee522de46b8772916323543b9471f91721c7a420c8b70e3d1e4e458871e87ff21041ff400d8f2600323c7c78f00191e2e3c5800c9053037c02d8828a3230e1c0d482c50765461e02d819f01c20554127803310513efe16c86c9077e09f27aac05f25d13c0e083805d24713a0e0cf91a0905b019c94f48038ec64ad23fec1b725111fb604891de8f9302448ec47b98122476a247c093091d02a604680a8814b) (ReplayFast.packedGroup 6 0x2124230800580e6001421f5217833e03940fe82bb011202344789217244f1f5c130521780be1ffc9309277257e1fc43744f778bee3dd2779d0d3047201e40a08e431fe606dc1f281f502c63cdc46c80331f0a05440818c4888ef20fc917421b8966086c0e290f0843712bc25a80d305c243d2020c71d21a601e410d804101d603c475680e5033e07f402f82bb0112499c7bb404180f2434c38e821b1de603940cf81fd00be0aec0448f77242e3ab49628e2f020e4bb425781fd00be0aec0448281115a0984935863f0ffe1af4759877f1d5e12f4752847708de3a74229804107e6003290bc08d03fa017c15d808910ba3dde94a92c904c20a04976485d895e12cc25884b51d5e3a9475981c500d22172779c04b10d51fae90f81d68fcf067c3ff880124c2494491f87e5257e059c0eb84af0aee16ec2ef8eaf038a1dfc2ee8eb30a6a12fc09f8ea50aba38ba374c4af1ee212cc25a8f731eee071442e421b81ca067c0fe805f0576022410d80bd017603ac0788e171d5a041493e837d0dd2053c717835702960f442aa855107a63a9475784bd0bc248a2374c0bb017a03940cf805f057602243f383d107a607543ef87dd107e1ba4259925e8fcf0cec1ab87cf1c5d1f7605d80bd05761f9c3ef881124fe4aba10dc1fd0576086c3f587dc8ff74b741e847eb811a03940cf81fd00be0aec04487ff24c24b2493d92bf046a0cec11c8e17029e38bc03281c10296154496d8eaf09823aca10dc1fd0576086c3eec261050209fc11c87dd1cbd086e072819f00be0aec044880124c248fc3f292bf0472385c08281d702ce086c2dd8e5f1d5e437c3bf868b144d1c7686981fd057601e40a0824b0e3a1fac774902d209a0a1406d826125921ed419892b68fd7093c12581fd0fd6116472f833126191fae15d87eb04c24b243da87fb01b63c7a3fdd2b5235a4bdc017809b1de51fae14287fb25ee381238ec24f24da093c12581b701da1c741f2823903da397c0c787ea8e3b4be498643ff831607b2131c31b0741050686981fd0576098c070814107fe1c7477443ff8282098c869807907fe02f407d80e103fa0aec90b9227226e3c2c142803104c249ac3ff927709ce01ca913d227036e038415d83e5258a4abc3d79245036e07f402f80891e363b540d3810724fa0df41e8833b1eaa486c94a925d896612d492e8f1ca44f07f415d92271e160a1495d928304c1489e0db80e105760f9495787a525763b0478d803302a201cc76a846106ae489c0a552bb8f5e0384922c2850062026a90bc0e103fa0aec90b9244a4d301bc0188f0aa42f4b840db80e105760f9495787a500de485c93452af83fa48dc94192ad846a099419d837d07a149a607087f100de00c476043ff8282098c869807924d20ffa922cf0b050a00c4922526981c207f415d87b724d23c2c0db81fd00be02241f292c503ea3b542ef81a70bfe17d478d8f1d09664a543de921b10da08d409d85c2a4d307f43db92e11de60cc4785525d8efe3c82887c55d19090ffe86981fd04c601e43db814107fe3c2a3dbc0e105761c76044828500624ab21ffc1b707ca477a0a0c26301c2434c0fe82bb011201e41ff910f0f6e3d0c826814101e21c7482f51cb8aee059a38ed2c51f2e069c8e581fd00be0aec044826124d64984374871d257d1fce90d925c82830ffc03c80890576434c0fe826301c2443c3db8f43258a3e5c0d38141019e0714830804b01c202940fe805f0576022413f826124d6498437392bf097a12cc82c905f0fdf11bc2804141a58a3e5c08381a701c2017c15d808924d20cec7aa87ef0fe6486c91a91c3252a0504257853502ce15dc2de90610efe177483285f3096a417a934d2c51f2e0234070926923970a048e55269820e069c0fe805f057602244568261101e49ac400926107a648fc95f816524d20df406483d08f6f017c082803302a23e5c82683570382052c2aa855120b241840d587b6a21f0ffc131910f209a4b848e5527d82ca4abc132510f87fe098c869910f1e85426e01992baa023417c25a871d896641943bf906087ff098c07090d303fa022403c81b701da4b041ff927d1eb605447e581b724b60d8c19a43ff81da06dc1f281f503da16cc1ff80ed0fd51836808877687ff06dc07683e503da062c0fa81fd05760ffc3d29237250608d4130826506760a041be8f4907a205441708fa3029617d42ab878087ff06dc07683e503da062c0fa85ff01c20eac97d810500660544039930108c60ffc23082811f46426c1ab855502950ffe0fe805f05760224456826124d61ffc93d800d046a1834218873d0dd21934446889307fe1e8438e53018436428297dc0e103fa3d247b88281006a22b493580730c7e1ba422d846308c23ddc7b18f6909a64bd62008452a5834b0497a525ba4b6051297ac163221e3d6a970c0e105760a0492652c181da06dc1f281f503da16cc0c587eb18bb3174140910f1e91317607081fd057649341308f490ffe49dc3f84263a1a607f415d8c5d04c63ba414280db2581098e97080e901b6381478d92071e2a07f415d92f70ff63bcc130804104c54b860fe82bb25c23814142826125921ed495a920f25df3a34976c3311cbd4ba6023886aa5c303cc0fe82bb25ee1fec13092c90f6a21ac017804501363b0410d8ef298bb31749365101a2021ffa62ec07918ba)))) (q (q (ReplayFast.packedGroup 6 0x3d6a81dc1a9034e3f4a7bbc1a9033e414a7b4c04301453d4e37c87769de70aa43bb4ddd87ce4a226edc1ed1ba70f4c1f491910676441c9834c5d98ba0c226e8c5fd18bb0aac3bb4c49838a0f4245dc8bb0f4a01bc000800311a922ee1c382c526064a0c408800704c922d607788ad809a1c72408c387035205923f9c30906221f5e35782b48fa301e400243bd877a034a3dfc2a90d1a1ca419a47b785a60714979471d854e0292306c6170d1901e603188ca800b001487e800500f2438a2fbc031105111b6268910e850f1844346425b8f8e1eca03cc0052026434c0fe82bd00f20a1413092c901b6022402f80050e3a067c3db9295076e00bc01e8e8d2246481c89b84b1225a11b44554079800a404c0028f0b0e3a067c072808921a60af402f800500f208e4746824f04b605540a98f5b1f9607040858145028e4b1c19d855522723d543f9912c84b7067c2fb8287049e03947e581c10216183405e80f1226e096c03b8461028e1554896460d849e4b84847804b03fa017c3df9137008218323dfc04b01ca497a3d6d27903ad0a1e2fb824f033e039414380bd017603c489b825b00de00dc297912284b7039404482bd00be096a143c24f0bee012c0cf8287049e04d43eb88ac8f1f153426882488bef17dc7ad4471a26e11c48964005800a44421ecc28b241d0ede01880d72419021e082803101ae0eda002c00500f2434c3c7808720410a5607280390f59021e04387bf1df60a540aa81531ea64b147dc42958062376c6ee824f033e0394414806f07b21e943d387ab26061ec490e87e50136075c14a85a90ee6209417c8f53258a3ee408388b522f205923dfc2bd03fa1efc01887b68f7f093c2fb8ec1258a3b540a992e12425021e0438efb1cf21f444088fb92516004c3df4811829e3d4c02287be8fa3021c77d8e791022092c3e84811810e072477d89f90326486414991cc810f021c40888bb1e3e00e47ba92c51fd1235e9628ec09177204407282bd029e22ec7028e17050a483c97648bb805e3c7c01e88ab08f2454a42ec4791155204615e81fd10b9021e0fe819f010e039415e805f10ba22ec4088f1f050a00e401e8261100249843f292bf03ae136c7ba92c51fb2481c7f248bb80be0af40fe885d0002067c04380e51e3e0a1413087ff10024984928923f0fca4afc09f816703ae10bc28585a70b06136c439c85f10e6179242ec7b71e3d20467028e2f00724b1470b47b781ca1eb6142920c8f1f434c15e80050f1e40347728ff303fa0a1406d87ad0f6e390a3d6d2f7241e40023c7c71d21e500160029110887b131412442f9820a04820a0c32b0e59001611c8079000a42ac8068e79057a021c12780e102823d4c9628fb9034e041c0b1903b239a054c02f81f925aa00d446b87a50f4e1e3c2579247246e0fcc09f82370a6a10f431f8c8521d5050680681050066050481d8155189105060a090ef01e2403408280e1010e0af402f808d036e086c7dc81a702a21fc43d29247260620fc09f853505f243d426090f12396105a17cc4af05c2034c034877f21d612f4878414181c2403404382bd00be050481d819f02aa1fc43d2883f096a12cc87a877f21e10506070900d010e0af402f808d01da050410d8fb9034e05448d5421b87ca03b40db819191b207d20a0c21b096201a487540058472434c0a08004823f0ab43bb404181e206440514005800a03c4869823900f20eac779811f000a03c477990d300f201047bb92c505f213860a98fe885f3012c0cf80f1050f1f5c07280f103fa017c15d808904c249ac3ff92610dce49dc95f8077095e116c2804005a1a608e40028141849e3ac2002c85d01da434c11c8079028200146df8dc11c86407490b80d5017602f40fe82bb075605543f887a50f5648dc94192af0fca08d43cc826104ca0f4c39e8283050e0c5c1c6881f24e6205c45c83490bc606840ec400590ba03b40a090d300f20014020425b8f4a1eac3d6883f255e1f9440883d305f100160cf80d503fa017c00292c509c2001496280d5115a0cc49708fa31ba2374c12d806f006e14bc84b4849809602a23eec8310d811376015842a800b067c06a80bb00be0aec0448c5d09ba05540a98f2d06ae052c2aa85351ed212c4230883f0f821e94424800489bb067c06a805f0576022426e81d709b6139496844dd81aa017c15d80890fbe1f7426e883e828305047f948ad833e03940fe805f0576022413088ad248a1ffc930863f1fca49dc92892bf020e01dc45d84af086a116c29a82f722b131762fb8f7090bb434c0fe805f0576022411c808d00f23174125824f1cbe390c756804d0e3a067c074885d252a4b24913526da36e08a262ed0d3047201e41d58ef318ba047e721811f242f3cdc9628f8502a64b848d8411f83fa0aec0aa80330fe21e943d392372506487411a879904c2099439e8283062e0e3440f811f102e040c1a44c5d9de6434c03c8041242e004c025804d251631740aa81531e59485e0cf80e503fa017c90b92c524da13860a98fe509c249fe1988fa289c30aec0448281006a098493587ff24c249dc95f84e100e549b60fe805f06624b840cf80e52142497e3eb924585760224130926b0ffe498493b92bf09c201da90bc19f01ca017c15d8089011a485c0aa81531ee23cb403283570382052c37485350aaa20fc3e08f690f4a) (q (ReplayFast.packedGroup 6 0xb4c16183e7036e20443d292af1177093426f481187ce0b4c96a84de8f4f22d484744dfa54e428a043c087204110e63a485c90f09021e01e90d3000a021c07780f901fa45347bb82c303fa022402f838704ca1ffc400926100ee49dc91f87e5257e09344088001020a01c421c87a70662413426f91368f4f40b426f90a088733d0c26f8f70810f0014043819d035206ac7bb911d22960fa42fa81f4810f4534869803d010e093416181fd0112017c1c382650ffe20049309277247e1f9495f84af08721e9c408800100e2116c8518331209a075c27285df09fe44da3d3c811000204140388f4308b6075c27285df09fe3dc221cd0d3058607f41c382650ffe494421988011056001401e8087049a10e43d388bb1d673acc88348bb849a3e8c1988fca8f4f1c740da909707d2476c21ac1b508691e461b78f488e3b0dbc796443988720b0c0fe838704ca200491f8811020a3dd4025871d214510d61f481ec810f00f486982c303fa001404388bb03523ddc21a8f11006201bc3d287a7246e4a0c90e8f5504ca0cec0b0910702423d8221ac1a91eee0b0c3c8928f24723d8203bc2c30112017c3ff926124ee49ec95f806f00ee1e6425780370062116c21a863f1e2a4bd478b48bb800a434c01e80871176447445d903b026a0b8c91c8f6114364c8416181fd249a4b5414487a5246e4a0c7aa879904ca1cf41c4834923ea0f6a81dc3d3207643bc45d8f110bee414a877c3d3058622ec829925321de3d8281dc3d307d244740fe930f0676441c84b4087810e22ec7e94439915a424a043c2c3207648941a0911d020e10e484988ad1e22021c1988f6088730b0c912834103fa022402f803525aa1e949239237107e1e2c09f8799095e0fcc29a84390c7e32148a150ef89c61e4613f82a7249a424a271c04b014900f6869800509c600f472180f50f223e1403f90128ffb1b743c0479181ea0b4c3fe80f500c60b4c16181fd0112017c3c88309062209fc35782610ffe498492892bf095e43bc909901f038a0f5c7f98f3723960cec09e5213898212cc81186f72039472e06983d1011a0e840c9872923871a3449d50ef81ea018c16981b721dd1ff60d08ff307ce404c3fe91ad085e027c18450ef81a600448d643d781ea0f5a3c8c3e3202500f616181fd007a02ec07a80f901fa3944756819f0f2222867178e8d258a471c70b837d0feb041493e4791833e0b4c16181fd0112017c083927d06fa1e441e8833b1e06470c93387bc8f230f8c746403d858607f401e87910fcf38bc74687bf83820f8c96291c71c2e0df41328801247e3a0c0c88e508f233a341f1810705a60b0c0fe808900be43c472887e705e90106020877688e343bc95f42f58fea0c2201ec2d305ea02548e5803d038201fc450819308e2067c826447185860f6403181fd0112017c8478047209a11c43ef81d507a60c2413f87bf04c224ec93080d3095e4afa238c089250620fc13084af04fe034c1868023127608a4353828680ff4a2c009886a807b472c16181fd00be443c01e83d90f2207147e5908f00fe4134161808908e1483e923922e8f23472c02f81fd0586443c01e80630f224836008886a8f23443c16982c303fa022402f80d3095e20fc95f87df24c20994130837d04fe1e44184923b1f2d47363088634807b0254169808907c60f5c184827f04c2200493092c90fca4afc3da92b70136075c01c803d09b63d8c9038f70a3970254217c3e705a64bdc3f942f5858607f417a842f00f23ba40cf88a11d82041493e837d1e16471e0e082d307c60d5c1e851ab8d4e3c76364868a885f0b0c0fe805f221e08e476a8f0b020e0b4c04483e3061209fc13087ff24a23c0c19d927d085e0df46248f1c8f230b0c044805f01a612bc3dd92511e060cec8d5904c88e344e43c884b3097a11c28d5c0d3245a0f42217c801247e041c2178166a21f067c0d38f9685eb443c17a8f0b235a004c9455191858607f4044805f0f764a5493d92c92559454e0d59138a21f43c487ad2f91da943c60db83e705a60b0c0fe81a7020e49f41be83d106763c0c3e590ef861249843fac27f04c1138e86982c303fa022402f800509c603d407c80fd1c863a5c7288f771d5a0e1c3fa826503ae498426d92be89c7434c161800509c6390c3ecc0790fb1369e02f813d007e040c8c34da5a5f21f6677283d9239e40022ddc3e92025138e86982c303fa022402f80050b761f647bb90ef1b4a369c74b8e51070e235440687f504ca0424146828f03ae200493085a9247e4afc45c84e302d143be16183d921de473c84950ef85860f640fe836f259643bc45091cf1e9143be8e78fa28fb30b0c0fe87d91d2e0e1c0d4836f2596099470b8e2f1002441c4158eb386760ee26edc2d506111f6616183d90fb207f41b791cf08b23d223e8c7d108b23d823e8c2c303fa0e1c13287ff1002494441584330fa246cc1f48dd31eb51f4622c8f2c8b77434c16181fd0112017c0028ddb1eee1f4474b8e051ca20e1c965808d0fea099471781d71002498403285df247e4afc0b484af0aee16ec75781c3238e034c75282d5097e3aca3e8d0d303fa1f448774ddba1a60b0c0fe800521e23a5c702838711aa4b2c13281051c5e200470b81b51056062c6ed50f1a1a607f497c90ef9e22235496581051daa228476050eba23a07f484bc8d5020a) (ReplayFast.packedGroup 6 0x435437a91a889bf11b477b90c3262e0b141ec446d87d203e4947818b07fe0aac15385f103da07c486191a520e643440ce90cf03f610ce25980b0886303e402d9007020a054485f8faf07d206d40fa85ff0bea433c86881ab09660be446c90c285f302241629232815f00141eb80ae816302241628387250902be002803d239e41cc0fd80f5200e3d3408280af206a053c85f8faf11aa01fc86140af800a473c8398f4d200e07ec07a92f906de10bc86140778d7e063a01ec03d21e501d60829187086500f601e9020807f012c35f8040807b00f401f80d71e3e00f401f80df01aa434c0028075015e01dc0589062815f093417c928f054e428a03bc075007a00fc07180df21a602bc002807720a60e1c3d3407783fa4a3c0c5827f055609843ff925124f63d5419d910700ee02ac1f9d307223902ae1f491a503e101de8a484331fc901d601e803f01be434c002807500ee093405582f9916a40b2055c2d307ce137a03bc0df20c602bc06a80771eb60b4c0db80af07ce4abc019810524b101de1f382d3036e4abc3e1821b00ee00cc17c4077a1e23cb203ac03d007e037c86981fd015a02bc03a905301563d0a03ac03f21a6001403a824d00ed02ae1c387f480ef01dc08280ab116a424a055c1fd11a901de45a8f4880eb00f401f80e3015602bc869800500ee11b47ad8105006644740fe805f070e09943ff927724f6003403a879907e6116c218863f09b644b2236c0d501c601dc1f4846d036a07d48d282ab0df20c4a3e8c1fd070e2f7c132833b220111b605780e300ee02ac236810500661f448a6418f831e1dda3e8c1fd00be0e1c13287ff24ee494493d800d00ea10cc3cc83f308b610c431f8fdf09b71314229446d9ec2136c796407783fa45241b78f70807f408401e80d521a6001403b803f0fa20f5c70280d91ca23a34962846c87ff06dc1ff46bf85560292058c18b1bb900fe0fe80af01aa00fc0588e0501b2394487887e6816302c435f8804913b227406c80e71e35227677480dd20bd201678580d920991afe05880d507ce06dc35f91db23651afe06a90f11f9502c616981fd016202bc06a83e300fe10bc18883090f9e064c373827f0d5e041413087ff100a1f1c9288831113a235c06c80e71daa3c6c78186f704661afc79048d79dd200e4090489d9e3a2ada01fc0791c2e3a3406a80af015a02ac46b8e5101ce3ab408281fd24fa0df4169805f07c61efc9538e2f1cbe369c01f833b07a2033c0e28eaf113a4944006813f07e614d429c8ea508de092244ec0b1015e03543ff889d04c209fc18786e70dee4b6246bce8d043611b68788e2e80ef00f4002846d00ee235c1eb8e0501b2394246bc0050fa301e475847a7873e286203bc46d000a434c01e80af01aa1e9c03b87ab88b23a3203bc0af01aa0f5c1f48e971c0a1eac1c380dd036a3ab40fa839f234a01dc52c47a7823a02540c587d10f4e3a32236d0d303fa00f400287dd08da01e4408c7cf020a235478880d920a51f3e7a180d91d8111b686990eb21a607f4002803d01aa1f741f487cf25f211b40da91da8fbb3a5c1b78e168f9f45340fe92cb0e3911b606a808107d207f4057846d0f4e07b40f8836f01ba03348a484f506211e9e0fe84350f564be478887a71da91eae0fe8e971c5e1e9e1c38433252e09923c5d10104c9136e1a087ce88db1f4470b42358da61e020b0c3e9036a477a059c1f925aa488c11a408786320cca01ec03d21e501de35586a7062500f68698005007a021c81082d3058607f403b819f034e0584126846d0166413478580f907ce1366184819184fe0eda059c077033e069c0b0824d08da06ac05982d3058607f41f18191221e3ba483091c7076e0df413f877f04ca0c2c83288050dce1f720c8c3e300ee067c0d38161049a11b40ce82d301f20c2413f819103fa0b0c1db8ed488db13643d3416180ee06ac0cf82c303fa022402f87ab09b6443c7749061006201bc3d2923725061e64132863f02c21e2c3bf83f320ca1924236905889b71eac26d8077033a0b4c16183e71e291eae26d80770f4e067c0ce82d305864b543d292af07ce413226dc077034e067c0ce82d305860f8c95787a525aa01bc018803309b2235c76a44d987c60b4c9538fa3043640b203bc2c303fa017c4088077049a44ec1d582e3212e02ec07e90a121de472c01884d9076e01c4146828f0f4a1eac94187e504ca07540eb876509b616a46fb919ea1430f8c1698089252a1eec964925104ca0df48e383d106763c0c7f444d9a12e03f405d83e305a6472c26c90a1242e04147f2927d06fa471a90bc10724fa0df41e892590676491c09e50a1a1420cc47b851cb81fa03e480850efa4ba3c6a84bc3e305a640ee184827f076e3c7a03bc811207601da456c7a5096620fa03bc1fd058601dc13088ad04ca0eac3b2838324d21eac3f282e31e1641342fb828f03ae16a46f3919ea077204445682d305860f9c0db8f15a55e1e9493448ad83fa0b0c03b826104fe09941be82d307c6471c18480bb255e0f443d2833b00de1f3c0188ed490230b4c40888ad0f561f9478a824d09be0f4c1f181d520993c5616188ad0f4a07f4941826104fe3c5481d92391eb540ee07784e29e2f01940e080d29e2b22b43d282c303fa4a0c130827f01de0b4c1f18308915b03bc16992d509be0f8c456908e9023))) (q (ReplayFast.packedGroup 6 0xede34e86ec851f0e1c3ed41099eee0b0c0fe805f011215741c380b10212369c0838153068205ac46e9060821307f4161855d070e0994400923f1eee017c05884af0b6e0edc1e983b902a60f547f28db71b6a209c46a816909620b540848fdf0a9a1de426c80ef1daa203414784a72331136603480d3004a02346428ed5103213621dcc1fd05860e1c132880110560ee47cb455da0a6054c7e943b7858607f41db45439eea05548314471a516471c08983a088db417c2599060876f0e1c98d8264832306447cb81551e5906460a881531e8501de2188007058600f4002807703223cdc238901d0b760edc07c80cd019e06dc0da81b9202a3e1480f846d242612f42ff850508de4062238c1911e6e0b0c2dd8471202a06dc1db44718b760b0c23883b7876e404a238c0f9019a06e480f84b308da06d47c2446d858607f402f8089035a11c21dbc0f903da062c19887e6832303e40a890131f0a0fa40da81f50bbe17fc2fa901d203e064446c9014832312cc6e08dbf058607f402f808903624a543de92c910de21b41328261070a09fc0b28ddb204505960d886c50c92190c32385c10b86142c420854280ef001407c8431000e00f403b8191076e11b4002803d000e10c403b83b702ca064226cc80d04fe0c3a0b2c0f9058607f40b280cd033a06d40dc855d0bfe07c40c584d91e2115760fe805f016215747f384c11fd61afe37b83108abb07f4161838700be0224083834102d623748b543b7858607f41f3871c8323001401e8007086201dc07c82c303fa157416983e7036e07b40fa818b031a06441db8fcb0216441c0a3836306ca172435f87808dd3188439646bf86661ddc15486f5061d0ede07c83e7036e07d416981a7020e49f4785877706fa0edc2fa83d104fe1d2c18786f50f01064603b80f907ce06dc0f6818b05a60b0c0fe805f01124b145ef81a708e206dc1f382d301f207b403b818b058607f4184819121dd15763fa86bf0aba06740da81b911ae44722aed11d03fa017c0d480b111aa040408391370dd23f2c25981470aba44e235fc0f9058607f402f80890d7e03340ce81b50372235c8a487c322950bd696482f491af0b0c0fe805f070e02c413288011056369c1dcc34107711afe07c82c303da062c46b83310d7d235e07c82c303fa017c1c381a9016223541328107100220ac46b82d520752f7e76a83d924fd235e1618eb3104f3f9425a8fea8feb0b0c0fe871d87d2209c88e407781f201dc3fa8161036a235c1f381ed03ea17f438e48d7a1d61fd603b80f907d211b41f487f502c922ee04681988feb07f40ce81b503721fd4082815111aa3f4a3fac2c303fa017c0448f611e5a1fd47b9416581f249ba03bc0f900ee05941f381b703da07d42d9871d83320584169808d1e2e12bc2e5915305a622ec8c8416182c23f2a0b2c07721d505860a88f5a80ef03e41f48077036e07b40fa85b3033203e41f48077036e07d416981ed0b66317203bc0f903fa01dc0b28f6102a205847e9416581f210cc0b0871c80ef0fa407c8077002600bc026804f02ca45247b090932282054412684631fa601cc0da81450f4a0cec91b8f5482cb0b0c0fe83870352369413280cd0ffe20040f6927b247e2f7c0b292d3020a1f441268f4880ef0fa407c88d7254e36947b081511fa601dc21a4da5858607f402f8387035202c413284af0ffe200493d923f17be36940da81b91b4f3f942598fe69b4b02340f680d300ca4b4a5efc15106823d241268f5491af03e4066807703d910ce083815111aa3d82218c43308623ac245ac6f7061922862da87768fb3321423e47b59ca2067c70b814f11421f72218c005086203d43c8c47b010110c6002803d000e0f5c21846e9a23a44dc89684b1016110c616187d9239e0b0c0fe805f086208e445a4431a39e03d40318089119621ac008802f08621afc16983e300fe0c24887827f04c2498496492bf0f6a1ba495b809b029e3b52219c007058607f400280f908661e4422c8e4311ae2f7c16181fd00be02240ce81b7036a06e474b8e2f1d5e1fd61c387a7820e0d0446e816a8f2303e40fe87911c861f741f3846c8f230b0c8e787f5239e0b0c0fe80f90f2110ce00280f9000e0b0c0fe805f0f4e11647218ead0866235c5efc1ed031638141ec92ee91af0f9c74b8827870e209c6e948b59e160f6484747a7800a001c3d38e8d000a001c3d39013000a001c3d380f9116a08e487583e7253d22d607c8ddd21d51e9e16187a71b4a390a3fad2f90fcf40041ec8ee48f4f0fa405780f9058607f402f80890f4e10cc0fa87dd05a61efc71781a70bea3abc3e1c4b308e110ce0ce81b703723a5c2198eae8f4f03e48e78791a5f210bc21886bf9e220f64849443191aa1e4408283d91d8102be0fe8ead203a3dc407c92f9085e0dbc8a44007807a401c0578e6d00b610c481a80df02aa054c85f8f4d1f5e042c96292c72186434400384af096612f486790c90aaa11bc0a482490c7f0d4c1af82f9881a102c3964007a06a067c058800705f110c60578e6d007a001421880e301ae433c77b863f1e9a0106947804b0556010231fc0f902a242fc7d783e909bf06d49374431886242fa236c1b724dd10c60578e6d000a00f4803805b08623d342368ef707d203e426f82d3036e07d40f685b30eee18fc83982a9061118fe16983d9058e) (q (ReplayFast.packedGroup 6 0x135437243638eaa0d66460889886a713a425542f58efa0e72143c803050e218a147c5ad0eed0a1e460875484cb181c33b421b8e921e220e6c08d01da034a0e3c40108d609220d8c04f014506460d881a7032106c60d88f83035e405a0d8c1ad035206c47c34191835606a47ea418b81c6035c0708f0482d31104421807282cb06e407d92f0827b00e402e80d9013604f492387ae82c3185c34341098b66066a06ec2d50dee132437240b18b9e14542cc40af837604440be40ad8b261152055c7490f0501fe0dd814480f304340d9818702f901de114831d066901063548286807f05f40c081190b31001600290f2807b0c340688500800f013c0524005807a0014003807701aa01e403580df01c6035c020905f1dd241340fe803f1fe606447a1836f08e2414a020c07f0156404c05580ad00823c2a056c0ab02c23c2c875808d036a0b4c1f38f1703ea13cc6e8830e81570fa40568ee501563cdc0a884df1f0902b61f482c303fa02b405580af1daa4b148838f1106760e1c3c540af820e17fc0fa81b711aa3c42055d28f03160aac05540ad83fa137c2ff81f5036e10cc796836f1fa501fe78d913707d201fc7f281511ee24a3c0c582ab258501fe80e82c304361f448a4407980ee001403f80791c863fcc03180d911963b9203cc07f00ee001c01e800500f202b41eb8eb0815b0b0c0fe805f0f6a02b423d80d500fa010c40240ada40e473c03180d50112232c3e7819310d62044082802f05a60f8c184831104fe1bdc37c82610d1618f43ff8b451616003420c81cd20a901e603f8077000a2274084807901ce3ab203fc0ad00fe1eaa056c07f202601fc03b80d5000e001405685ff21d60f9c0db81f4815b01dc03f81c700fe08e4746407f80ee02b400382c303fa001481080af00fe441c96283d706760a3c74b407f800a0fa403b80d5000e0b0c0fe80af036a10d40fa85b300fe1f7497c819880ff01fc3df40af815e01dc06a800703fa001405884591d6102c61f485ff03ea06dc3c887dc815f01dc00280af0392039c44e80791d5902be03b8005021202bc03b8007000a1eac05680d507ae0fa47178ead01ba38141ff8164815f01dc002810900ee001c00280af1d1a08e40e340af815e037405680d507d205a405880cd036e05948e792f90fe5059616181fd1d2e0e1c1a087da816302bc06e8165020a0fa405680d5058607f405881ed03ea0b4c2d985f524fa0df41e883590f0209942178e0484cb0fa43bb86f505560c3a0e3d13701ba3c2a0b4d0f51c5d059670b92f91d8104267288079113902c60fe80af01ba1f7497c8ec106de3c4203bc007058607f402f8089007a0014218807701623fcc0aa815320263cdc7c2810b258a4b1c80a901f0346059480e8109019a05a480c84bd252a486c964826104fe0bd407e82c3119a22d481141698aaa11bc0a4863f0879042608592c7203e0b0c02f8089028e155480c84bd252a486c0844165a026055479b81531f0a4b1480a81a302164b1c80f8dc11b7e0b0c0fe805f011212cc2f09295107e1ef490d92c910de2154436826504c20e1413f816520460b5408480bb09b23d5419d81490a6a170a084c10b028a0cec7aa824d236102c603b8431007a150c0588109258a44ea084c4e120c502c6002803d000e10c403b8169229a04242a180b1038e042c7bb917305eb0cec0a485570f0902c67bb82c303fa017c04482f5021605140a3833b06a602c494a911d24363d54126932086a745cc3d4914a85eb3ddc07e81fd00be157405884af05ea054c7f384c1097a3fac7ef86f70fdd0bd61c382c303fa017c0448f970f4e41820b4c0771eee001401e8007086204242a18169038615741dc815303863fa20cec61f240905a625384c71eee03f416181fd00be15741c380b104ca200491f882b0772054c2f983b507a605a42bb85dd0a9a3f7c25f8feb05aa1afa084c2c303fa017c044810905a60d4c05d819d038207141b181531f96369c17a436385a60224236904d05eb4a541f182f486a704242a182c303fa017c044835309da042c9628145028e44e482691371bd2379c1b183650a6a152c0d284b30bc2155439692950f7620fc3de912d0c064b24422885510da1184221864b087e09942df88cf07f60e241c1857923b113b616982c303fa017c044910f20c6054c7f28fcb1b4e3f9c1f19295107e4644964885500da0984467827f0dce0c2a1a9c54306a6129e08592c686a7042416982c303fa017c044910f06a64a54964886f04c209fc27681531f960f8c3bf830b094e3faa276c1fd0586022402f92952592098413f886f05a641341f1877f06164194253c6e70d810d4e80881530efe209a084c543058607f402f80891eee042406680bb06a604d408581c3094e45248298def1be2452c25985e1252a20fc3de921b25922154436826504c20e2413f84d91eaa1e6419d873d0692052440a85350aaa16fc8a1857f0c8a22ca26cc06d061a1b9c27644a783fa017c0589173067605242aa83d587aa12cc25e915887ab459c258915a86a73ddc2ae84e1077108ee32986590e5904267bb82c303fa017c04482e30212042c0a28147067614d43a892c722e645248298def1be2452c25985e1223a4a5441f87bd06a6152c2aa921b25922154436872d228608ec13285bf0c061184466864b071215fc44f84ed1152) (ReplayFast.packedGroup 6 0x4411489190122085c83f4097810637a41bc8f49004609fc049808d0022024412e809707c60264020822911c20e1c789828b2129238613f8023002208a40618241011a023c4708947130a085c80148e1890a0a2c78b8ffe890b3b1c76e83411dc5025e04183791e923cdc04b83ef04ba1dd40498091011e0264345868d0efe1b5c39385a11e6a120e39c8735130d02662d183a70eca1cbc4c487390d4a1d5a04bc0c1016e16c40f740839bd23cdc13f809300220244011808307d20f948d680970132097476d40998186008c1208091011e3e048029009201638ec1a08482812f00448d683e507d23cdc06180230482024404b8099090a24643218e6504a242a2321c24d049639d2242c0c300460904048906920f23d8472c8483849e251a04cc0970eee00441f4802304fe08a43568091123224f417590e0812f0f941f4827f012602340088091004609741c380971fa63bc204bc28b05023c02041cde906f23d2479b83a704fe1cbc04980110122008c7e58f7f0106084c1148041123e24ec8c083170d3222fc403881d052e0e2c17183ab07dd020e7bf827f1dc23fac04189f5074e1d94048891f123224d449e873905d61d547ea9039118a178c32140839fd63b7c7708f7f0186008c1208093011a020c04887770d5a24ec49b8fe720f241f47769069204e3e7c15e891f11c224642418485012e02640d08107045a48c27f5cf7f0186008c120827f016e02441f1830d0eee1ab449b8fe71ec2247a7f3c21712313b8613f80c3016e3b827bfc27f018602dc7bf8ee18d8a0c347708f351f471ce448f4f358d4a3e8a770c0930122023c2cf859d0e4e1a3c3bf83ee9dbf09fc04980110122008c76f825d1e6a3b6e7708edb1fa708a4020893a9e6b09fc06180b7061a1ddc353893a9dbf030c13f80b701260234048808f1dbe3e048068f351ff60a4c804830d1ea6126c8074f358122023c7f783311e6a053c4774ee1811a023c14582811dc13bc6778828521053f2e1bc8f491e6e1ddc7e98fca9fbf1ce47eac72f0ead3f4e348891f1f2f1ce47cb4fcb9e6e24c47dcc093011e17142ce4fa392623e5e1d387651f0f1cbc2d387569f0b010449b4f7f84ba24ea7bbc5b303d2065a7b0d07b1f3e0d048344f5b890e160a790c093011e16b47904f4d8e7e47c27a4cf3712813d0e12e84871e86439a79bc5b51e6d3d0e7dc834121553cde046808f02620662796c60704ba121c33b4edb811a02440478edb1ff60a147fe4f218a1e167a78ec08d011e0cc40cc4f1b811a024404782af056a0fa43ba81969e2f3fe41a08f7e9e2b22dc3ce86ea9e231aac3bb4f058d5e0aca781c69904ba0e4433988219136208277bc8b7110a1892774c2170f553b9644d86729d7f1d242a8878492730acc06180b70621249611282b4894f0eac2d18775011a024448f8739075a24943a487830d6a129c48d82b3056a3afc171893d0eaa23143ce86ed0d36089449b44a78d6a1ce41d5872f0eca0e9c253893d0d3e1d5a253c3a70eca206475989391276182c34c825d094e19ca75fc775011a024418182b29b831d941d38dc08ddf22dc3ce86ee9ba7024c0478dd29d67024c0488f1c9d2f1ca419b49f59d2e27d434f89749d2f1a4c34c897693d7181c31349e793ce1a6c34a89f493cf279c34989ea9cbf20dc460875a9bef1ce46fb4e51903a2052721c2a9061937de1a487551be31e844644def874a1ce418b83ad23ed37a601080c10289379e06180b7061937763978755117e376e440887b0e26189a6e9c5150ba216826e8c2d7040e090a292c0f91ba207fc416874f05a208a418686ad0c1e18d418c87770a4a1cb26e8c2d11b69370634c825d117249cc1c5420d841a083c3964dbf8e5a083c1d04db790c221d42f34db583fe090a6d3c0fd0a05369624c84a51e2131760de839702f92f7e0db80d291bb468c295859a91b303e40dc80d291af134c17b48d5859e0a6c467c20104e923368be87ce91971a6c3d548b58c0e463a44ec62d10db46343aa485587520f72428c6070c551fce3f980d3011e0e82421c49b09323afa415c72f23060ea494e482787520bb48cf48118dda20363ce88c48ca7123c347434d89a61e021a2c3450e220d32206c54d081a1e043298452900b0b4c18447f590f223423f9c09105b2034a3f7c2dd04811f9e2e892028fbb045c90147db80ba493a3e8c05500591f3e30c87c38e9e1cb23dfc1bb022205323dec54d0f6b134417b46bf89961afa3d7c1bd072e0b641e84313855603bc052430b862602f418547ab8c0a189a3d4c5b10eed1e9e28a859a8f3304340be478b86ea0daa38ec37907e11b1635387768d7f1024229465991062262325c6ad0e05191e45b86438f3a1bc231fc7290c75173e2d285e686df1a541b745bf8a1e14ca2ddc225066d15fe18d83368af3213c43a455d8ea2157a2abc8b7113619da2a1c26d074113b6308868689c316bc0bb859a89bf141c3aa44d9917e1d52257c6150c2600b2253c895117111c6287859888db16ac3bb44418daa1b4c06981e109f6180221fc6d501a5079e95183dc83c3079c0f080d2886b04c419b44338d521dda218c30307dd10be136868888331dcc385875487ff214443243b986360e6a1c4c3030dfd0e1616d8383840209da1a9c08b010a0d4a1b7c08b011209921b2c31b077e1e143c1839b05b6))))) (q (q (q (ReplayFast.packedGroup 6 0xeac8f74f49818e02e40fa88f112a6252c0e890671e8702e406584fe9e6b019c0318dd99bb2395a796c3bf07dd3c8e2d787769e3b019c03283c706420dc278dc06700c63adc86b824d2149242e48588ff086e240278bc24f049a4202789c6b1044a18fc1994f0580ce019418c836c9e031ac431e4eff849a3ada778c06900ce3bb630786669d1701a40318e8b049e43ea3c6c06700ca0f041b342378f1a08da771c1a7035247da770d1f507b93b7e13e8edd86420e7276dc1f91daf0b2c11b48258086209242ec04910b93b4e8df84529d67134c2294e958c2e1a3a6ecd045049e40da6d2c403091d0b1e082816683f71d2c3c1400d80760b1c0fd828b001a1ffc1304d778b26480a6b9c3bf0fcd34269008240814303b40c480a0998f145c4e7c4110e592096075807c90470744388c1e70eb51c3e0cb8109021a480a1c5c561071519d6267867f082212421c5c7350e6e1ce43998c7f1ae60e2c6af85ab0b8a1e143c0897b07560f1c35a86d71a12331c6bb83a50cea1db428787110e1a166c2cc815f08fe0e3441086708ceb16ac39786970e221c2c38687731172209444a838d0ce2057c23f859c87171cd439b8d730e7231fc38887330e1e1c2c39789cf1a1219d41d583c7198e0e946ec85b70efe369430b85a710461a443b988b9104a217c1c5858304ae11fc34748238c2e1c4438781610d1211fc12b858310460e2a6ecc7330f021ad436b85a71bb139de0f089849bb335dc385870d090e1a5c6dec8b7113619c26d2d19b1aed19d639b870f0e661ce439a89cf1a1235cc63f872f0f0a1e0c2db86b50dae369466383211aee0e6c1ce825702be462c33a8865913621926d8c14706e136966bb83a52335273e63f8d73078225ec2e687830dc6172c4e789cd01a607ac93249f180ce090c01180d293df22fc440862493db1b3c4f1c7470f01267e28689998ea21cb24b4c6a112d1262e02288aa9313181c31249858b6618024bdc74b07821e1235fc5150b321afc2af4969883618924b2c77509c7065c271819492c3183c31a495d8c0a1a8431284a912b7214c4434957863e04ac19b49498d6e182c338441f883e109c0164919809e02a2306c09301221832241d12b1d2a117c89a428d810627d40618023048205ac4378083051a262c4b0838713dd0a360b5886f0106024c046809112320a3424180410d561a344ab82b3056a1a2c301869b05c6084c35a86ed1242189a241c95b018a030c4ae86e50d6e44fa146c48302d621bc04180c50186024c048828d21ca44ec3aa88bf1102252437289ed0cde44fa4a4c093011a024402086ab0d1a278c15a86030d36084c313428d8186008c120816b10de020c062809301220e1c14686e50082252434d8984851b030c0118241070e0a3489f4949851a024c046809100821aac4c282b3056a0b8c10986ed1196248644188a8851b024c04886b50d6e0a344c449198186008c120808313e2263c4b2838784664302146c6ab0d1505ae48c8da513423acc041897b0e7237a44cc83ab0eaa248439c872f12d20e1c048808f117e22f4409828d10f61d8c38b87611bb236c46de8347058607f40d3810702d50a364cf8969018602dc046809112920c341758eff051a43724ccc9191d66267c041897b12d237a406180b700463b4c4a449219cee24844cc4ed385d609041868ec79f7642bc1a090f89d67020c48c8da513421cbc4bd8969070e3acc4cc91831cee22fc763887b011a0244872828d1e1d3b1e3b0893b13393ace48c8921894e248273bc5a51e42265273ac8570a8139962fa8784923324646d28f4890331d1c40c4e598c6e1ca41994e3b842e18b26e0c6971e59369604189f58e821d7a4cdc4e70dd5261e3028731232925d64ba8ed709323b4a4bac49b093a3f6a2fbc19f0bed25ce3a1875e87f30fe4918479789d21e5a4a3c30d07e124d63958334923f1fd42f349199e6e247c48c8f371e4224c449a8f96927b1ad43c3493b8d4e3aca49bc6ad0eed24d604980910d321a8c7c2893a925b21ec45f875a8d87185c36b868e890b1ad41d58782810737a41bc8f4901061b0c24289199e6e246a321c09301221a8434b8973008225d2242c4850c86247a470c6b50f05121647089190186008c12083e305c62494321892d0d221aac39c876501260234047893712761d5430388bf118a22043ce86250de212842528da51faa0e04242492d8e72024c0468091056a084c3aa88bf110224dc34d862713d6180c8e14925811a02443588924923321bc1f4892d011a02441988919056924b6046808f032624f248cc86f07d202340478775032e24f2470c08d01220acc15786910eea1aac35882131e3a3e8c3aa88bf110224ec4f5893690df023404883031e091b0e04189691242190e78d8331011a0244047819303320fa425dc7750565020e0418f371241129e046808f1eed0e1e04980910d321a8c4ce8041133502662d58fb8812f12ec361886f2529020e1bc8f491bd23cdc0418097070e246404980910082030c0118241018202dc321833111c2129c1f281ef0b5602640498091123e3d0c49844a78122247c49d88ef126a129c496813b1e46388c0aa8f8c926b0c5c2d1872f1b81190e321809120fd190e06180230482024447090ad012209343218e2307c639dc1a0891e91c302dc9064387812e3cdc49b827f0046) (ReplayFast.packedGroup 6 0x405c000815501be00cc72187eb820606843f54e4380d201947f14da99b5205a480b800100d2019c032912f21963f840818e4307a60f8c81092b09c87032405c83090622380e35788a09b53405c000815511d527360818155213505a622d80cb017213fc4e6845b0bf205a24e6d0170002055408e810911d5002646287548003002480c80008cd3143429940018cd200044e649d19c9a394c22e8e4e939b01a40318eab001b3a8c22e8eb680130004334806900c600240068e9b1c9e38542ff8ea702c61294701400d80c63a8c031800d0bfe395a006c45d1e690026000806900c63aac22d80010b6200342db81c90c0205a40d2806500c638d470480d9001105a606580b902d21402037c45d1c61002604286690002003429c856f097a01bc2ef806300b236a470e8dab1d4614b422e8eb70eee1a442b089d100123af437989cd0eb62034375406f8002019c0318e72800301a40338001219a390c0378e7b1d4317e43bb4e7b819601bc05c845b09fd01be7218e7b08c60004034912f1ed60cc484e824d00ca01a47f088f102a6416c3bb85fb00dd390e73d84630002116c03480651fc6458474e905d02a6032405c806911e2093c126910b213e1be47214e9d8bfe3d0a73dc669000201a48a84e61918a1d6a000c46108be003425e866908b6032c05c806700ca01648aa8fdd218e13fc28081af0a7217fc2fc905702a6237c0008f53220919a6006845b019602e403286690a5e39842308f331ef214e427f85610bfe24040a98f469cc3018c2978e1c8f83019403181a5035e38820c6c18d0f8127364ef8561139919a629786689c0f09748bc487180d2019439387210abd119680884648fb71d242af418d90e2170a037c0c7017206340f7400181c2093c15e883f0fb61e94000806e8a7f032c05c8f8d0a0102ce12680b287f706b49714169801e408c21d400d87f6018c29f800d0be63aea006c53f02d2018c7bf800d1d6a11742978ea0801b05a429f8f7f001a1174031852f1d4517be24d8e9c801b0fec2f787771efe14fc03181691d1e14bc74f83f500ca38c406580b900b2007c007901f02620cc40518e611c0e021424e8ead0b2a1244722866d0cf219f40838eb9001a39ea805d00b1d593b760bb8edca03f14fc03181690a5e3a7c065801f091e3ab409880b900c6003c051900b893a381a78ec74b1e393dfe80b853f87f601a40328f7f08c6117c2b0856f2016457c7f085f520b6054c48989010e6e1d5445e88570a7e142c2e28902a01701a42f991629eff05a41fd8f7f0be614bc8aa806908c245427bfc52f22ad0fee80583fb203e05a422d80631efd408e35787769eff14bc751845d1efd407e80f81692046402c03480631d36409c20d89d8a04f01a4031845b019602e4813850513be139c75350278a5a24da811c52f02d140861a09144a03f402c1fd41698cd2116c06580b902d211847bc8f7b0be613fa1fec24f12a50fee482806d12a50d0e2ca8da48013192416587bb108a111400483fd07f649d41a1833f0eaa40763c988bca033116c7a1500b8bbe402a80bc06300d23aaa80ac6070d2a189a807c75b1225402e805900ea027183c31b500f88b63d0c8074fa39f4639ca808c84d118d403e03184e51d6d40363028624a0171394805845b00d23d0c8b0500b89ca116c06580b908be402c27f9154a01714bc272845b019602e427f8f788cd301a47b746658cd21c843325009818e02e40fa50078062490a802cfc702a64122800d1291ffb117c8994ff98eb6181c34a89ee9f7301a40328f9502a23d02471c8e3107d3e5e09888ea9f1b007c00786ad08553d263a38f489f0316d496b4f778196007c79ec6a7092121f6295877680171594005416980c63872005cffd10fa002c0b4813b0ae23cf20b4c87d0ae226da005c87d018e3fbc05c81f5001615c47c0400b80ca3e6a001c00b000605a243ec0c71fde02e47fe81f510fa01a403380651ff21d048008f8d1eee400c09d8f971f72199c33487290efe0dc2801c06500c638d2800c06900ca11847ffcfe302a641727dcc0c7017207d403490011ffe253c4ac8fb9086e41727ffc0c7017207d40368f8d03a23ddc4ed806900c63ffa800c06900c6252c4d289ad00da3ffe21b8eaa9ffb21f42b8890509ca23fa71dc6a31c753cf67f3897e9c27385422e8e12827301940318f3c826f04e409b92309ff7118423191209ff301a403191631fe7118475d4fef86f227d27f5c6b10eed3f9e3a283751e0939ae034806700c639ac838825121653f4e4c189db0466254a79ecf271e7a384403280631c4f053c7134f3d80ca3c9c0318e4a9e4f3cf40a981551e4d3cf679e81511f1d3f2e35484909f7714b43bb4e5580ca018c7198e55029e386a7dcc95303a2252a7d1c24b1d093e5e4c181d112f93e360318e569f0b054c0aa8f329f0326fc47f81d113453cbe0a981551e5d3dde4e581d113493d2603480670d9e19a243ec9f50ae20de406580b91e9221f47bb8f8111d613fc06480b900ce3c6c79a90d7049e444c18482a911413e0603181d1137e01b47bfcf431d6d3dde06580b9134623f403684ff1e6b018c75b487d818e02e40fa80cb00c6419c2828f3510fa268c7bb88fc9e6b3dfc482487da0ce17ac43e883d1e693dfe03189bf1eef01b472b4f3580ce018c72b90371e6a093c1ef86f71ec3)) (q (ReplayFast.packedGroup 6 0x99634a82649f97104424b4709878e1d2c3c445898e8e183c33545578aae1c1c384867710ca16222abc8b90aae217c7e550538e8e19aa76bc6b51dad0d8e39a8363129141460dd811102fd403e1df900ea09b181434d8ef6a09703f418850498e861982820c02d065240ee28c872ca07320f41ed50358a32050c2ae503390d611f2816d2a30ea9337666e88cb19b1141e28385eca05710dc3265027913e226433b41e783ce460a810c1b301a5155e3b08556a03f196431350198d26367280bc001124d404610382d704f9403e3c387850e8e08da801c7410f093c0e6d1869b1b3527964f286930d2a27a24f2c9e50d3627ca387c5b30e1d10362a9840c901f02244074d73837e35ca4aec41b12b90aee1d38f02852b0aec14a481b89ae206a3edc6ab0fb50d4e34e83529ed316b47b4435184120d42428c69510a12526349894880ff044403f44ed8d5213b26bbc1bf1aed190e3528642815b06fc05647ed8d021fb222bc2d708ad3fee24984910a1e100c29940038c92000a7e5c7190b113f2605e80bf04ee00ac2484fbd89aa0b6c0694fb989a215340e34fad89d217927c6c39707dd3dfe392839a9ed70b8c1f7498583d226127b4c17713993cd60ff82409de30f040fd4ed7875607ea75cc2170d461eaa168c2d1048d0d461a882449d6b07fc1224ead8e52199a74ec6110d5218da74dc6f1101a1d6a745c31b0739029e07880a6846f133c16d86830dc9000e00182369cf717443d34e5f874a2c02729c69d0d2e1a846cc481b88c2206a727c9210dd935de08c8d769c9b03ac7b44e43840208a24f7c5ab139b143c2cd499b837e1e62485c72d080a239630d802c887b100421e47c9840e1f22471cea109f91f16215845b00e21f1409348df86121abc18848ad81f207b40fa8309062220ee2d990228fb709b4158453f810222ac05f8017049114f63508624861f1cd430289ef0ea90a9e350918e824318143aa88bf110222cc3b38624801b192476b4001801a000409082a708b6118403280cb017213fc7f6400d8002048422d800d054e117c2fc80650eee14fc7ee42a78002400a091c5811c5d003600090030242000403284611fd90006090800d08be1184091915508b63a7422d80cb017213fc000800d02a2048422f81230bbe17cc82b80df054d00360908001061e053c091845b00c6003426b87da861f048c090800108b614f4187811d0a1a14cc3e5c5b511d50c3e18785748a7b048c09080630a7a244c2b4800d120217cc29c8eba8a7b048c0908001023a116c03480670ac22404485853d0b6214cc3aa87230e4e2314335879d0d6a1b3c36b8911121e1a4c4cd47a5a30e04fa091c7a508b6000409187cb02a21f6e0318eb71d3a395a3e5c1210f9615bc46f430f861e002a3e5c1230f4a116c03480650a4220ec4828575201e231c43c87db0bd5048e3d284150002040c22d814f034222b42ef88e30aea403c29a88c5027e212c3e5921d08ce00cc09147db8b6e1f6a471c8ad0bbe00040a7812111bf002c29c8565120122b6000814f120a00040a7883b8242116c00f800f0856158448587f58e8e3bc23d2c12108c2116c3d280b900c6007c007842b0a561ddc35880a51c1105a60f481688f4b04843d2846100c61fc624d8eb08f4b116c43e80cb003e003c7e5842a89671fd42f642a78342040c90782a722ad0ff62f6887910750fee7798228861f14e448042a7835e14e409f412188b6032c05c8069202e0484153830f1ff62734897430f8002019403482a71f92040c80b8151006649641539017000201940348fc902a2040c22d81211d3a44bc07183fb0bea44c40d784b307fa17ec3d290fb07ce0c3c3bb47a580d2019c85e8059049e0af447143fba02e0a9c034845b000204840328fc902a23a7489780e300ce42f402c83fb226206bc25988ad21f6393415e87f111c61e92456c2a7202e000403280691f920544081845b02423a7489780e307f644c40d784b307fa0f9c187887c87fb01940348fc900ce42f402c836722360b241a088e524950fee153806908b604840328fc91d3a44bc03390bd0b6e002c27289e107f60ff41d5834106ce260a1fec06921f6072488d83e71352397c1ef43fba02e01a4153845b02423a7489784e500ce0ff485e42a788b6000480b81211d3a0a9c721815111be0fec1f290090bea0544034806700b243348b0910b22c60af407187f1035e22b21fdce4300d2019c86691612216451c15e80e3049e0fea334c5b50cd136a617683a907c127362ff84fe854f0a9c1f4845b00d23a74187881ba2a2118c8b0430f819202e400f800f1f1a0c3c358842a854f0fa40b4c81b2011048680b800100d2019c090904b206605a482089cd1b520aac153902b049a02e400780a300d2116c06587770b6613fc4a984e520b536a605c800f01492736034811d1f7200cc77380d7139a1ecc04d827f00d201947ca80672066032405c830906e60f8c47b834120a1273603480651f2a040c08e8fb9006649520b4c0010242405c03480651f2a040c08e8fb900ce43a4819412180d201940b48da9024206847f14121a02e00040aa806900ce019409090cb1fc244244e687f08243405c000815501be00cc034806700ca13940eb87e324ee1f1c72787f102423eb2727c06900ca3ef4090c1030241393603480671d1642f26d4cda909ca) (q (ReplayFast.packedGroup 6 0x297e098924688cf139420d8a5f17fe2e54315806d110e21342334d07863633d460ec5ad0262306e0bb924690e7302c5cf90cf14d512ae6d8831b0ae216942558c1b1a9a16d4098856509ca491c4398d6c983736c42b884ab0b4a1d8c8618c1b1a0e169418d8c130b6a04c42b284e5248e21cc60e4d078e620ea445888831a0e106c2728e3b21aa289a683ca73219e2e9a60dc5a5063633f427285b50262159492388731a0d12ae6d885710aee49342d287630636430c45284871bf24b6c97c85b50262159419b92470f7e4b640af8fe9077243cc1d584ab17c628e409d8c1aa5f3169467c84e50aca477c68252db8c0e0c6c2da8131066e491c109815f0c4e4b6c43f52f582620cd2979c05525e3101421550c38d2e430a431c50b10c52ffe5ff821717294bbe971847c90c716e44318802a5db1c0c8e7847ca5c70be464252e18d66228296ec73120f54b6e42f889525094b661cb820123de0b6c13b52a786360de495352d785be3422878c7610d3243c296ac72f125923463ce8838850f1cdc1434855819e13fa429c3bf07724b2413b44ab875221ec45c88d1233e20d442f8853050a21542c385e109554b4e35a92d18b6e432a965c51723394b2606882db257d4b0e1d481d114694b061788e9a87fb07441fe92b2a57f02ac2ee87868ddf0bb41d486ee9ec31d1c3c146ef8dde467c35a8f60a57b145c83852bb901a1bc2439c15f10e51bbe17683a90ddd433e1d481d1219e1dca95bc21304a94ad628b872ca563130c24952af89d24ab61758e9aa54f475419952a387523f5294fc37523f54a760968227066d4a5e43c88aea52b13a42728cfea51f49540278198a513142c2dc91dca50b121c8c585870e3216dc33886b52195466617686ec884f109c31c48a586420f1c8a59187212647bc8cc87ed0ab641c2445c88b11494a0e0ff8666a4330efc90c527f899a124293ec60f210149ee35a8780a4eb1ab431a526f8da613c437d526985be0902933c201243949963078638a103113484052618d5a404a92fc6ad0c7949760e883e0a4b31d248fb5255832a066407680a48f87183c3e1525385d20f6a47fc00111fd493e164834102a203849824db19b6216d418d8131066e402631987769b6316d48048db0a35b1d041df91f723de13542ee80c1235921ce40185b910e549362499217899a133c8654db18b6a0c6c09883350a66143c90b8db106f548ee30586b70ce5485e39183bf242e47da804c31b02620cd429988bb066e0de42888513044e467405c90092475492e03180690172032c281847ca48f488c1ce9245836e0652921c2cf01de0c3291dc0a5033548e61ce839f01220ca291bc08f01220e7a919c50d20e148c68c881732322452c0b78146a45f02fc2ee4329864e0ca401648bb811e22ea916c1f5032d48661cf839d01221c9490c522781a202fc186509ba13647da912c3bf07d9488e0ca819901da07d220cc8c9083144d61788c629b630c841e3874b23220e6c0b7922304ee18541069093226a36c2911c3c706420e6c8a580d105b61c242a885dca43b0b3c13b51ad837e46b290bc50d242d48661df91e5073e0b6c3c14c778e6e1ce463b514b86420f1c3a5914b06e1485e3958723073a06fc909c5dd09aa1e0a907c0d10bb936c6289872b0e460f1c8c8839b037e1f246d8520d86421c241e3874b240f0e6c3f6872ca3ef0efc3c247978b521e5a8fac403092147c619386150e59477e2dc887322ed310e34b8c42a3b713a42728d3ea2e745cc34c8693188d476634b86a51889472e34c869317c9471e0f283eea38718543078ed2a367199c33191b189a609228d6c0cd038a47928d4c2df0ccd466e2d38c82a3331d14190839b073a1f240b781731b612026404883707b60f841d581c90736066c12b8095053146560e48194a3230c841e3839ca30f0c841e3839aa3031ad437651739b461a7c622490b8e8e242a621c69d0d4a310a8b5c5a52379218e431916790b64772877c4030929403e80790ee9b33366434f869b187136666cc86a31885457e0a2855e96671694599515b85d240fa8acc5a70b5236028a9c74f22a3186c396514d9682169459b514b8f920e6a8a4c3a1073a0b6413b51458b52169c68651438b4e35ea8a0c5a5155d44e658185a5160944d6190899ea2631054299512f8b522cea896c6ad12c144ae3a6872ca23b16a45a0511b8b522ce2887c5a9160944262d6850f00aa014429943898d5e0e223cdc79b0ea9440637d88df0e0121b634a886d131143ee351887aa1f316cc0bf83a0a17f42fc24950f5842e463a878c3a911a143be1df8f7ea1d705e41e593090b3543a63028735231d439e95e8702a1ab074425950d18e9e0db2867c83d2565165e2cb872ca1971d043c050c9809a02a24e7c40f139d42fe06880bf217d430e35086a5187142fe184909ea17b013405150ab84960f6a854c0f10145428635a83ab0f0d393672682b6a13f130c26786fea13b14740bd859aa1371c948e850978986124284ac6a1061d424e1e3908f8e961e12840c74d0cc141f620484cb09213dfe7bf8784a0f71d84303869520f346e43134dbd8ec2181c34a8dbca0e31d2439650698e9a19aa832c5b9123d137e26f85e6a0c322644418988939300044e449a38002268a82fc00113891d5e39b8756a0b70b3c13e50598d3624b282ac5170059) (ReplayFast.packedGroup 6 0x19aa99cd355061948b6047808d24590c8e191933881d703ac05253698c26108431a53138b5e4c4a712c155029e38929b3c7290e420daa32dc65b0e594d960f48108a6274c4c2cf80b1037e034a9b1c4c309fd4c962149324a6c316a43ab46378a1e144c901421f8c2a087c31b535f8366480a192c32524054d6e2a982f8a47300b40b99238a56b1d4495a4f27856a0adc17e827c9e2f089c78b4e4b8336065c094935a9c4f0c643e7429784ba0a5a708cf271c96389c708449f893e19c28efc5a523bd4d7621085110a651b1e3638688a0771d3481d535b811e00b2916c0b7018248b2417c093105d4d660e2839ca61b02dc061830882eb05d49865357859e09e29a7c0d1269d4d5616782d50d114d4e167827490ab02ec42a53518376051a98ac31f26291e560668794a69f02fc184534d840209ea9a5c31b06694d261d38fd4906306f4901482f880600b2360c0d104e90ed61da86c1106220ba25cc303056d0f5625c83d4a68f0b6413e440f881e123a9a2c36d06d207040a352cb93324ce496552538752494a9a1c2dd048505b60b68195036a046a3f4c3190fd1266618c89988fd31fa41b3534189b63acc380533d8b5e14740ba933d267f49fc2cf533d8b5e4c4c2cd849102ea46fa99dc1710b354cce84f8492a2db1c0c99986fca0db1c9418c93311a1210043334f17a33a4cc409483349d0310049984e5b9d02396c78b906c822b04543964ff3a2c63fcc8b653398ea240ea366c68d0d9a09d299bc12900594cc618e831f00594c96210932486470c8c9985335809e10ea98dc51526253a0698d8e80a667132427f5331864a00b2997c4c709fd4cb68818e99049e4312995ce350a723aaa994cfc30a72442a4a6c00112994c9e16f8242a64b04c498f5317a62e488a991c4e50bd94c8619c833706320dea98fc957066e0c74016531b84a2092c73341e7875a0e940f3531982620ce28b8ce9321fe093c86050af89ce45c2740d0af1e2e3a0298bc1b903294c569018192a62716bc2cc531192a6260c1c389daa61f3784323470f83c2034c04e870ea61b14742cd43bd8d3a3f521ddc3bb07793f6e28d84909faf1d343314e2b9fb638ac2308fd694bb33cc62d813b14b94c2e303896892df00044b7530982ee167a983c6f30f014c1620084508fe713cc27d87f29cc3181c3384e4f87fa16cc18d8131066e393c0f4819b009a39841145303877e0e6a727c31b02620cd41fe856f1c9d4c061bd8332a5f71cc482c45c98b9227b297cc5c509c140ae35b902aa5eb16cc3bb52db879605bc1ce52d987921b543c152c38b961e1a953c5b308821e02942c6b705051d5e3978756a4f704c440443fd86360ff2918d1e307e148363a6872d11cb18644725153a2a600b28d6c1770739463639c90f0a31716dc3c3514b842641ea8a2c50d0a66158c87ac055085600ac11450f18c0e1a5487a507b93d6189a73ace75117941862db927a90a7015429943fd82620cdc8ea816f02ee214c1fe4e4f9c9e0dea81cc695116931d639b873918e90ff67278131066a0ff41bd458790a2121c43f885f0b0d214e4298e61877e08041cd4e4fa29648c42868551241936c635a86649b13145c30c912a9af70bb43cd4c8d8d9e27b437e87b70df530c6109886693d7221473042838d461cc4141887b117241ec45388950dda0a046df428989d21bc2141c283114e220444b89eb051236fa52fc6b30eed21a68308dbe90cf1d6c8c689ea90130dec19a455786f64702255d1c701a512a61198fb487ff0ffc25443fd895620241fe8db1185a36244338d7b0b4e121c68a83a90d321d8452f856502be358c2ab850b04ae462c5df83b910d20ba41d59038914b0dd497a486782ee297a404c4ab07fa219c6188d1907522a2c18d86a3114a32342da856514be04c46b2817702de0cdc39f813b24ba084c1d58bc305d22024441881706921c6c31348678aca219a6fcc44d0cc9341e34a82f11c9e27aa433cdf9235a16d452f8df902de49741ca815f0d2a0ff40988337042645144338c230b4e4b6a433d25d07561a5439883a910ce22dc1748d07101122de2d38bb490cf0ea43b090f1233e22dc43382e911364a145da51458d2a34348a292daa4bb400c5ca85dc94bf16d418d8a5e9bf305dc9538df8a3cb220c4654df98b5e05dc79081311bf121364268886a3731dbc10b89eb12420a0a86ac88310ed407e30288b28e8b1d141ba875e9b6f16946db91769dcb014497f429189d212ca141c6070dda0a0c148901f1b7d38ee17683a924b936666cc86930d321a5461d4df9832a488c06681b723c936fe30386729adb36fc8a44d118ec246e44c4454582761512468c8d107b5341e44189ea984f305453a8c25a19e2ea260ec0f303352ffe45b86071dc92ee6305873d0d6e2ede119864e972b47bc26a900290e704c40cd4865899a17722bcc8650ce10ff61fe84aba43205dc0b783bf06360de41dc885304020cca233c57909510ff62b88db1063612ac2338873183a34e42d48a83176e309427283fc90e70c6c60e8d0e88cf12ac6d8831b0ae2430c2338873183a0c6c69e8bb9184e106c1748e3b075216d40988883101121ce18d8c1d1a21119e2558db1063615c486187610c0e119c60e85a90e6221cc20d84e502620cdc109862b110e221443c88b7258617b2233cd07063636c48618c1d08cd)))) (q (q (ReplayFast.packedGroup 6 0x41c0b38577234617cc7ba4f7b87a603642ef85611e76067c0ec87e1246a17cc4f791a31eea059c080897b0291385e2c08e169eeb3dec2c08f74a73306940d08f30a72f3ccc7bd85391edd4e5610687b89f07068c7c153939ea603f4280446988d210f2038c03100e14e4634f869b181d4e3e7ea8c658e721cdc63253518176033c28051f5898647d298dc17d2623004c90f4e258052004c354842a871b0c5c1c64e0f8386052a499c9331c4a383a973c0490ada22aa0edc10303b5487e014842a83b706840a78039243e076a3c8c0f70f214b4659d8a0d03a22c2293ccadf156208cc59d5117840e0b5c12050db9e6a011c869c0bd10d5431691190b3836a0652265c11126a101f60a581490176004c03e440989961024642509f86320dcc02883349fcf100c93f4fd3898212d42f249058d5224127d6c05d00be0d2a7d4c6af05613d162d585c50b3539ee08581489ceb0b7c1234e6b8382052a1ddc3bb07724b9c1f54e558b5a39ea60dc5b90b9d2ffe34d87311bba1c34385907893c304c48fd49df8e4e166c2cf841124fd27763a487810ba22486266848e8a7b139c20d86eb124214f2452c3191149276e24c86ea8d97427c365868688cb11943aa49d986e647ea44dc373010d08c63038885113608c431349d380aa20ba4e6c5d12635272e3988bfe937f192489949a98d42366a4cbc1b302f9260e90082449287024404682af128525c6082819f02cd254e13c8275041e1a1a499c15502a63c92482c6110d1123a636486fc8feb1b2434447c18b5a273238dc8790b6e179a38cc617085d13860328e5509c23d140a98f3089c305440aa8f9885eb1c94391817705ea13820fcc5af1835003625f81f9001919ce2d48fac8c9b032c06486790dc9191618b83468c8339d43ac41d581be075493c80708c13117c8aa458b884649d22c2c74900d2019428a85d10abd0b9e0a8814f1cad06364a9818d13c23f9c173818d13c200044df856b1396002c2db8983120a04ec26c89ed1fa5136603380651f69127e18b83ad068d0bce34a8881112e1eac118cdbf0426095c158418d85e6276c39a84d905e6276c17380b9001e225c0c682310d5e0c0c1db86b50d92277430586970ce619c412b848705620acc4e9811f0b5e028a118c18d05ce220417989db0196019c00f89711d722764356878d1fa624cc3bb85af13a6123c869848713ba1b24276418d85ce225c17989db0e5e032405c806900ce003c4d4818d061225c41d482e9014a445c85c910b1bc61a9478386b50d92191443d849f13b9063617989db0e6a1d54464883d118a22444d482e711d201a4033806500c601642c286b50d922774305864f0c9a3f4c1188f1d0e96265c1d2831906e20eac3bf83db07ba0bbc12781c91d761f0499584bd0319161617386af05e6276c39a87530eaa232441e89a900ce1bf4171858506f64c422c2cf1d03f6265c1d59390876f1abc18186fc870304ec7da433d8e5a148c19b42f39e920b9e4ef8381019202e4034806700ca16144c182e713c2002c3a185b70cce21c44e589f506f224144d4831102760bc47e142e78b0a260c00089bf13be0edc4ec869b067a1ad403480630e721d54462879d0dda1bac26b847d082a241444e82e705e516164ef83b713b20e0419e86b500ce01947f383190e9e27841b68373271e26a2179c2e30426092c73542e793be0cf435a869b0e721d54462879d0dd61bb445f8897070223a425882e70dae277424c8e6085cf0b9c17987390eaa22f440988bf11021a6c44e8625042a0864125871b0c1204dc1a543b78fea0e061c089e100ce019400089bf1fce260c7e9856b120a3ed409d89ca8703277c4ed833d0d6a1cd43aa88c50f3a0e044d482f1076d0e0619e80cb01921b944ed873513be1d5446288910d6a22fc3c68fd30c9e18144ec86a9117a204c4c1871b068e0d2c38c871310c2230439789050756260c09d89cb0eee1d242d187850b6e17444e9858502be3a2c4cb83810d3a22c219ed2d12726019c397939513b61cd43aa88bf117a204c77889831fa6436c19e8347062e265c1df90c4867b277c35b89dd27263bc44c180cb018e0eac3c180ab257e1e1c39089cb067a1aac3bb858b0d0d0cf64ef80c9017201a40338065061a25c417590b31f5237543208537067a22ca86dcef11fa6019c86d442f8d5610ba9cac06700d219929c9c06700d219944ef89a905e202e40648311222e276a968c9e125a2002a88bc06900ce445c885864921714e461d283da8f1b0dcc3c6538f8d361d6c1788810a6131ab4940c42312c10f562db83d48d8f1a9c3634e618d2a3982771c5af261136fe34a8dbe93131a544c448db81b24a021a9c5a906a505d62d78174843f1ac410f48cd805623323e2c0330f8904de02e813682431cc409040978116025a1d9c19f1dc5097e12f88da801b19241d9800ca71b011c41950fb8e6243ea6edc7311bb50bee18082fb01a54e2e2d388b0a6df16ac9b753898cca198c30c8248a70f1d043c082e120050116022807ca70b1a4497a53838e8e1b8c3c152bba5761d529c0c0dd0f0d4dfe4f686cf10321edc37e537d991a20629bdc31f06694de6109862c887f1b4c21f537787d6236616a88d8a6eb0f141e180d2a6e70f0c3c182d525254dc60f583eea6df1714300536d8d2e1a746d1536b809222aa9aac68908ae) (q (ReplayFast.packedGroup 6 0x6e60dc81b3213524ce1df8b95200624cc8f74399873202b49034933a6ee4892496c6b713b62522483c1c50bb91ede3b283a5233d1ec6296833484130b74905824104120cca3c7c2dd1a11012602488a114111b1e1df83ea890b084c8e04297874e0a5a232c48507b50d86396866b24020d82024c0490f1e1b1c483818d0a261444287850d0e561c9c3a38523067a0cd423286d70d660874111802c88cb1d1c3c18781038a490497e85dc80931ec43638a890e8e241c0c687b700922a3c232841d084a4cc4396890b0c06452c4ab44658d8e2a240248a8f0f6e10543d8846504260154316842b110a389c4629183148d11963c78a8d14da139c0248a8f0f6e1b1c54484150e8e14bc19b87290632291c39c846510da10b454587e18dae1982024c7b70f1e2a3436387470ae229b427e84e709ba24b400b8053009201542b2833706721ca418c831b06f246cc5238a531442429475b8a610fc220b41d68251220524b636387b70ae21d1c2158401080e10143a38907031a41b48d4866089bb005426e436185ba0d8412047b78eea14cc0988a088f1f241c0c687b70e4e186430d878f082a4df43ba8533025604cc016478f8f6e185c54586c71512262444288c50f1e1d6c547478f8f6e186439386cf103227b43a389f50ae21f843c786648fc30b741aa8d088f6f20644f686cf0e8e1edc54789f52092198c2a6835509a21f842b882488fc30b7401582408f6f1b1c544892d0d4e2a2c3db892d0d4e2a2c3f08a370d9e1b1c54487470cc2113453c873721e22882496c18d120e4df246ec21713d640523f0c907031a1abc9be47b794da106c7fc47b18d8e1a8454446c78fc22a3c0c689070f462a3439787b70d3a1ec451b86c711ba29841bd830b07520c643e18de3125a169c2878a8091bb1b1c3d88a370fc22a3c0c689070f462a343db869d0c1e1d1c1b98a47230623143ce86ed0d6a198c3c1911707c60efc48290e114a6097454546c78f621f84547818d120e1e8c54687b70d3a183c3a390ff06161b1c5239183118a1e7437686b50cc6236641692090fc70c7419947e18ae2063448387a3151a29b427387b70d3a1f8474d8a8e8fc31edc0c689070f462a3453684e709fa444c4fa83790f620c2a3dbc18d120e1e8c5468a2105d628dc3d8c6b1044a404a191c32300591e8e36786ad26fe1bea363c3c112f63bc41f683eb09ab135446c46458dae432a320c7490bb61e122e1c1bf26b117063a386d70cc516f61198644831f063c35880068b2f165c7d18e628b2f165c127824d2115165e83b82512171161e2b6842a8357069c0cf81ab1f3114ee02d805d00c238b2258c24b1ce510f686587b723dd10ee39b85b923ad03ae4a0893f0e622d248ce83368087010c075437d809a10ea1afc50b1eb50d762cb83a086b7185c36343438b6a14ca001c4bf00050b2637284d50f090b1e16d827c858b1cf4119849e84f3131417b4259a2f20eb43d141f7a12243fc12590c083bb4dd43c241db849e3be2039c52f00e50766123824306ba48020eac0250855049e2d385868247083413a407380e6036497380390bbe0f4c0ed81d50ac2021409185f31f72049c2658e0f258e04040ee819f03b21f8c3e3812483bb390471e8e4500c212c41ab835b1c7e38e40d182c92451049e1e985df1c62049c0cf8e1f03ba126c71741dd899a0d0a093c0d903b21f8491a849b1c5e13346d285770b2a0b1c70f41238a4215b4039812701b24b9c04a93650072177c1e981db03aa07242b080850b62180421e81dd1c6638b470881a500c212f40ec87e10fbe48d43d881f7107e026c0918e1f04b209e471182c51c520b3415f8e37126613249c942c5837a0e5c01f4279858a0a1471483e3126509660d291a30aee1702091ce3302be25c446e812283bb15b42b081c90b62180421e852100e6036497380390bbe0f4c0ea8085099623740ee819f03b21f843ef92350f6225c4741809b04f20d7c030883f04b23a342c08e9086bf3aa42c08ea484f3120475784bd1d49096613f837d0572096413c8e7d0b0239e213cc275004e08341af814883bb03649738561099601cc0ea803907a6177c7238e3d034a07643f187c7024a04041b98148824f036403980390bbe0f4c09341d58bbe0f4c06c807300720554093c1dd0fc61f1c0934073a5ce15842d880730ada15bc0ea8279039218047dc82e59ef211847b74279a5ce38720eac1c90c0216dc04a936514062c4458f8e1d02a61cdc0e4936f1626142c32040738ac217cc039819f034a4e642658f3880e70364973809526ca14ec2e185b1006217cc2b6856f163e1584588843d0a420f4c0ea805b09ae02142ef81d90fc61f843ef92770f6201cc04d86a5255a2c7427984fb1c16132c4f788dd162609e47b9939309023d5c172883e84f309fc49489270b7a20fc15c897b21364dd498e8ad915da09e412c83b11ea1382e7988f2b097a4e4c41f82e51e4907560d0815303a9170e2f985611c3615b4290843d1622385429c8e0b099638344f788dd1c2e2c4a29dc0d925ce02549b2856107a6177c79d84cb0ade17cc29d939903b23db43ef8e0b1c3607dc25e85390b853db62658f6d140a054c7994f6d8996116c21e93968a77132c22d843d09ae105470a8f2b1eda054c5028a130a76119279dc3d301b2177c79d819f03b21f8491a8f7b1e66) (ReplayFast.packedGroup 6 0x4f563518fd4a5334a643ac42358baa08d291dc69d24754f4e18b8f4c902320443aa53d18c0a25c2884c3a51fa9401e11990cc9ff3143c884926c9d1b17148654e879d1a3a1a02dc08500b6035c80347098e121dd47fc47098b3a166401f87230e4e47dc38487890f5e1a3a9e7c5d50ff94c4e989848b01a6174e2e98f64a79b1b5c0b0868f0d56115a9e5c74b26894f262d7817724a94f1e30b861b04f94a1e112932093df27bc3814ecd81124a1a764c5ff23690a4e1498ec91d994f1607c81f4a78708cc9e0c13b069542e61b5836d05ba42e27d5d0311f56054c73353bf8a4e1dda9dec2f121fd4246354872b0a22144c8ce90910a520cda9ddc42123654ee60988ac28a4b0f0429253b79f6e1e12965c31925954ed63549090a7671d9418b88b2a76322a49d7c88f12e120a60a981a110514eb637a8776a7571544707471f8c0a1cec38f53a9a6ea190421f4fd98e8e172c37087809f6f0fb41f584d50f052afe7db8ac1074a2afa7dbc3a9074e2baa740c0691d013a7e0be8183037e16622f7c5ef1d3d3e7e4ba8fd8852702547648f9f05263eda9d3c2f904914e9616e8c48a21b129424e910c825304b409488e4a7471b2477853a18e8e1e123fdc7fb0f094e7e65a81d119494e76261848ea2a70144026819887f3022c1fc41f3816e03040f9505584ba45e2713c8b10e261892087c10f20a9224e2de889312e1256e18c8e2722a512b634b841b095a256c4c4539b8d5e0a3a9ccc4af272f08948955393844a4c7a9bfc10d02fd3bae775849d20ad42a602590a8a6f304340d9817ea6ef0be422851e9844a18fe3ba91e90c7e0cda0a0c1410ebd4d6628e851b23394c8e36480aa88cf16a4272846726454cee2e38f6492cb1abc4b252fd804e004c11452e7808e22aa946c4af0c7149de355826d056948ee27486ea93971a544e54e719ce217847374eff9dfe40bc85385e121493bfe77f923b049a40dc2f090d8a477395c2f08eba9dff3bfc86b4f5d825a3d725cac3bf172948d63648782a4531abc18187029d2f3a5c31c44278c1e109a84fd09f1135055e3ad81570fa6231a226c44d1dd9486e0368e9291a3234437645258632226c1b989d907d60fb41b480510a493d76111857e9dfb0e945784ef5988e13a461a4db78b7236da142c2851e0e3bd41408efc9d1f3f347ae81511d1d21960df8864864b0c8419252078d5e14021ffc5a70d2e121c1ff835ea3d310842148531263d46a618f81290b7545e6349923aa2a31adc375512b8d6218ea88fc7250e4604c41a18337220710549bc510188ea0d0a86ec0130252495283fc133221215fa5efc22302660cda3ddc2e117bd039607287ba850b0a14870828b21150a16149828520fd41de83b9010908f0b3c42350b9a402090a3ddc2c10f754246308863aa0ef1aac15b47e781fa1f9a836c4c7209317cc2ee45c18c2e170232fc6570cbe1cb232dc6550cb5411e3bd86810e593fe63c087210d0d1f9e16a928c822f045c3f34fc5874a09627d1c20d04f93b6e2d88532888714e4221484785360c323e8c4d31909045617c84528227044c08a468380c603d4069458f880a1f42088c111258d12fe0e18146888b092c2228649108e486c76d42cb8b6a16fa11bc2db099e1a0c11b8491092600ac2c7902304ed000e07482cb049e118400144458c920fd425f84449f3302740cd4f7181a610fc11a84c70dfd3b0e3b08ec28a93154c2a4872c9d9f18143284ec99d920a2c1408ece9d933b241428fa09ecb16bc99d4ec38ec61d94668484390863d92760cec11ee212747614ec1894a12647604f8d8b9608d27bdc1791d153dd684890c1049a3a4a7b9c3a1037a0e6a2fec5fd2369076e78381db1c113db60df858d03011e463c885969eb73d6c4fc40578e520cb4195831d063e104c02b802c9eb72ac40e88aa89eb33d6470e824f1e9d3d5e08b817c808b03dc0224f51874a2bb279dc3a915853ce6230845d1d4510f6353893b0d9210f486586fb0b6e17cc0054ea58d5a183c36787471d4a1982798c50d22553c9612e90dc852316a4148499d8eca1d844ce44b38ec212ca725c4e90bd9279e8c191e922f124c635687a88033006404680250022008c2d18f211c96169c498460d8d2218344f34ef78b4a3f524cac7630eca26524eac5a70b5227523ebc08d01221f5a757c37307820daa2c1c5b5245915e624386970af2160a756c0c301820f4440c4ea9818602dc46f87769d4b031401286cf0f9a1bec27a82489b7b1cc46de4e958126024474a4e918e4a1ca433048278d3e209a746d04702a63f12741c08d011e064c06080b703ea16cc45d44b7818a0304790856f0aca17721fcc4b707f139f606180c102d60f4273cc7251d59391e06180b72201098e048808f04c51f863a386170fc139163a391509c832bc42d28af29c7f3e341594e3d8b522bca6bfc5a90b4e35fa71cc0910126010271bc26d0fb638be15a8e2981de028a599cb331679388e3b086931fa9387e2e892ce9c37473c1f84e1789d22a3a70ac22b0c9d3836437816a9c17445c7eb4d1191260d1244ec69b1139224e3d08892976f0e241fe44ab85f612aa545c6051ded2a0634a8d1094f3176411a4a61902622e24f7c4d50df527ae12e839093b709b4139822892e31cf45db443d8d4e1b2437d843d0df924fe8608fd10682447a499c3791265))) (q (ReplayFast.packedGroup 6 0x18c3c9852f1d12401447f479380ca018c4a54121800225fc4fa89c909b2019403181210a5e1e4c0e4894b9c2223fa3c9c0012696079c4c8433f8192031c9a583d08243000406380b900ca018c7448121136e158447f81f5200904864fa89c9000225fc39c8067217601947e3834122321d5445e833f00d244846f2872f0a7214dc893879302421dfc3be86030cd6270a47ecfbb2695199e710845f1f2917963a58f0489b3179426c80c90172019c031894b062245c22f2c5e51e9226b22f2c4d90bca01a403394188bcb17944be84d900ca019c1b3877b1e09179626c8067070e252a26cc9a3124623f44d284d913623d244d685df0bca26cc005843d0b6e26bc4a590032196182c33345e591fa26943ac88c710f2268c065806900c6007c4b589ab084611f453c85a909ae124421d85e5134e16dc238496b929623f44d28759117e220426c89b1134601a40318eb912d61abc4f2847d09ae16a421d828f134d279647e89a50e6e13644d889a3082a11d443686fb0d9226ba451c69322a1136689b88a3136623f44d287370eaa231c43c84d90ce6063247ec5631345228e26c89a30ae6002a333c3ab0d6a0dd44be88fd027625c41198d1089b3268c33389b30ad6269437380c9017201a4032806311fa0dd44a5831112fa4ca409d932b049e1362438c06900ce185c36b90528ccf228c4d687470b6e1b9c034806700ca018c2e086651dda199c35a89ab13ca180c43889a50e6e4cac8c7881104a2252a451c9a31146248e2b6818c9147458435a87350eaa22fc42785b7259e26942dc89a70b5a143c238847f1146105429981311245458639a8755118a1e7491d818d226f15b44d1512582ee44942a1941b1dc54496395851b04e60e82826c7312099260639b87391301436e3ba8122a1a717543e05077874e2b4a831d375276d182640d8eb70c124582748c7290e4a1cac33392d71d21408602a807685b70e9c56141238d0e1a3416d81229e730b649bc481b90363ce47554fe589ca13a465e4fa9a75639ac8014e678466399a445c88b0dd9128e35b84a30dd53e7e1e786409e1b4ea49ba80aa9df70eb42de8df123fd19664c486591cc1202e83b82ae811f023c810429790160a5a775ca7913b5022604492e68b231644266840e8e9f44dc892849d1e19022602381ff0112436c43580bd1b6a0cbc05b8063119a04ac016408983fe022402390d281133e7c0ff832b2482011c0318089246e0ee47f291170e9e1e0a11fceeb20c5022686d80470e9e21ac05b8239047e0222045c2e905e2311a044cf9f03fe11e48e7832b008e018c8be8ff50e5a4f1c7d44085811202140458efaa56b0bc41768aa29feb45f42994fa988f21dd425d89611f510c8e95a83229f3f0cd418c90da916b1cdc45a451d8e5a146e28e851b00593b566518d29075a33c24bacfdd1fda129476c41af92ea3e7c0d78ed49fcb45f432d41af894a3f920d5c135034206ac0d78ff4a1a7434c12142898d3a0a222bcc5a70c161adc2bc541b891a0ca27f8c0cf091d3e462d48ab09f0713ec37f4f7d83fa0b0c13041a98eca0ef20d3d32b1d75067e0cf81a7034206b47f8419f9efa067c0d48f909efb3e0c7be50f98be613f27ded0f90c01016e0a8805a9eaf02447de4395837a0e547ab46718176033c28244a38946126433843598e6a21b202fd1ff06b245e202ec05d00be3ed2a0cd13f137e430292bc1c102893b9e082925689ab1e0c26a87848327064c0cd85af1061035e06f80d71dcd3ede4bd83c106e63edaa0bc7250e52198aa0ac6a10d4a30f2a09c60512d150463a585c50f09503e9d3866a95031cc4540540d8d422b820b0c6d702c1075600881d4a81706dc3fd540995760bc45aa54078e521c9c0a1811aa80b1a8467254038eca4b52a00c5a9167d4ffe18882aea7fb0eb41c653fb9e8e4fe61738f9aa7ef0abc6e88596993f07445794a9d992e1a5464f4a9395262a5434a8a9ca7eb174472a87490f0a4fce0de87fa95271a6c3498a92a7e34c4429953efa2ea2cf29f6ca0315fe074458a46758cea16629f5c6bf0f4f154405787a6a79b1b2470f53798e4a1cac7d1434d8bb20d32808c7290e4a1cac1069011058e198a99ec6d70ca54b2674f859ea48716e41ffc4e907fd477e27491dea3331a7c8cc44bd8c2e4f32221c4bd08853a0e1bc8e829d530de47544eaf8e963aba14bc699052d0d7e2d3835e9267098c4994ecf8e6a3b3a258c25109611b2e35386ca9c9f009c99e46238c46393a646cc8d103147e606692c8853b0a7492151cd854247e27d4c04725fd01c606b80709eef0c0c7d4464d9eee19323fac6a70fe912e635784b888e316b4238447b88f601120c3c18726f129e635491cc83771d2453c4185837606129f4c0f10361233601288cc877b1cd41de538d80c64e32220c5b308811b3635386cc9e4f1abc79342838ec20a0a20cc72f0831048639a8120a67b004c99e52858ec24a12646cf4919194b261e192c8a55f1a7c95750f98b5643e2434c69510d1470e30991c2a1d7175c87553e78802102c29940ed81da06c2432c59510c920ce0288832a7cb013c201842aa7c70b7412353e193da4e9440c53dfa54218b28baca0f03a22c2a725c5a91c95213642691748c8f1cc432353dd875a4f4a2c9c72b0e4647dc2c991d0a7b704ec0ab53d98e7a16f29ebc6cf1de1) (q (ReplayFast.packedGroup 6 0x25148c188bf1102108c29789550d4242544ac8e7927bd018e00d80cb031a0004032806311e214ac211852f06723a3c47d84e912bd032e00d818d003a00042b188f1129e1d644638879122e04c41a185b50a1e15ac60d895080b3002c06380b9031e007e0f783f0803b00044b1401b929a000600d89c90036000400e87770b6a405a000c4e10002006c26c897f003e063447380cb01720a9c2c487cb138e14148c188c710f223143ce800100d2019403180590ce648ec34e84e91c9616dc2608e9b03960ec4072824f0466211471884431d4d1f2e00580b9001e228405182250971162600f82a70016006c05c8589060645b22c4c01b0002270400f84d912fe06348c188c5112222fc44080cb0172271c2828589138a1f2c10988cb10e2270a3e5c4e91e35162634d8739000201a4033806320722ee425889c31b622042153c18d0002006c26c897f0e723d0c35586b10d5e417c4e089c7207213a41098f1a803f000400d84d912fe1ce406580b900ce018c2d88777003a3fac355801f240e270482f886d0c0e0a9c10985971e360aac064c499094a3c7a00ec6910002006c26c897f0e7201a4033896f0f96271c8c182eb118a204444886b5003a1aa482f8bb90b12270a00ec0c901720c340338063001e007411485968f97000435686a71382463482f44e191fe006e00d87cb09c224242b6818d09b2006c48885b50b5a24ba488c759117a215c2dc850b23ba16d448e44e1921214d426c801b0ada063400580cb018e019c03280631226263409d85ad13ae17742dc8e331f9e3ecc127852d1f820fa4270490f89ae475a484c01b0b6a158c4954903918e21e4462879d120319cc830923a87f71a7474d401b8036019c03191711eea003c00e83fb126e006c2118f13019202e40338063061a45c2326c97d066d16fe09884350e560d0a2b9c13b035d15ae06380cb0a1e1774391818d001607242708991032a47dc31b401b8ada002c033806500c6003c00e856306e6006c2cb821306623d642b9822911f609fc92584150b7e15ac08f81db0072036c04d87b30f8e04940818e35049e3ed22dfc913121224444c0889c8ae7108c49b924a8037002c0348063001e00741f483e30eee16fc23e852f08461484189819b0ae6063406580c700d2019c031801b1dfe0cdc2bf85dd0e4a39e43c1864d259123ee007801d0f6f408c114478d819202e4007877705520c3449b80768b7f032c05c86f90a05007e065801f0d5612422c2c6c507f90ec603380630762054c73843b180ce01947d985e11f6108be18b822f07620d1a2b9c2a9045113663c6800a82d30c6c98141218b5a16fa005c4d900c602e4064892302d20c2403381210b2e0cc47ac800b0f6e376226cc4d9124605a40338063017203241848597003a003c1148585018e01a493885fb201211f226cc0630172032449181690612019c090859706623d6400584d912de0ba42b54169801603242b98923018e22b40b488fb12023d1c032806327f12406198812091f7019c031902f11e7395c126903682d3136400581d1031a05a435787a88ae705a435780010b0a4aa497a892682d3002c49181210192031c05c806700c60c442cb857306623d642c287b71bb205a40f647b780ca018c0a781551c691616005892309b2031c05c806700c606340fa81d11bb115ce03380631246032405c83110b2e002c09084d90d221ac435583311eb215cc4f482f10ad515ce491812100ce018c06480b90622165c1988213000213642b982f1138e27cc303857120f627da2b9c0630192248c05c831100ce3d64005856b80ca018c74281511f85002e49184d90196032405c806700c6007c007801d0b0a242400588df0b2e084c11482a30d5e1aac488890f09220bc468391110cde4382005c7b711fe15ac4808573031a002c2dc828f120515ce47f85730f6f0484491837b06321614484891309b2019c0328f1d0e9623ec1b88765074a0eac3db89010e6e1d54464883d24a60f6c47982f11222408c2d187928f6f158c47f4585824223fc4d5856b06f61d24033806506320dc41d585851f2e4a1a2c2c121124623fc4d5856b06f63c7447d89130e5e269c0c68585120616943b184d9019202e4479830905d21edc41386910d322444474890e935723fc4d58571122526ae48084d90242248c033806500c61d4c3ac837b11920c6478e874b107a23ec1b883a507560f6c92982e311e608942cb49a78ada23fa491c92311e1269635b9198924725342b6818d09b2074448b81311246031c05c81f500c60b9c7a349a38ada2532491c94d09b2268c0e889229347253406380b900ca15b40fa8f9a932324ac2dc892e92fb1cac299496b8e6a1a4c35b881091ef1d8c9c548eb8b7219ca2f2c3ab0d6a3d8219fcdc525550486090856d0242158c06380b903ea0cfc4fa891309b224043ac88bf0bca207447b88eb0b6a04c40ca934b02be23ec4a5c3a527f923ae19f88ea8f271a847ea43f3875a3a1a19fc121018e02e419f856d03e90cfe09084d90272158c2b6813100ca06340e88f8f067e179448e433f827624aa090c121082a405c0c7c131126a0d0a090c5e50f26031c05c81f50bea49c40f688ff0392000409089c112fe27d44e484d90196019c032801f0ac226dc09d8fc71bde3f34297818f13220cfc7688f690936123c1f9479380ca) (ReplayFast.packedGroup 6 0x1aa41cd8d3900f60c3c5ff82171bea00346eb42998ece1dac34386891b4a123c12b8029053205342528db30276075a26cc7630ec234f469f86a725ea2c4a1bbc00109821d8c3b08d3d015e0d9c390842f181604e467a87411a8226f4385876b07560f2c25a80d31a7e13ec35383770dfd13063b187611a7a02bc1b38721085e302c09c8cf50e82350405f85cb0f0e0eac25a8d3f06121b2a25ac70b0ed635ea1b3c7630ec234f4057844306ce172c3fe444387920fd636f878286cf1d8c1b3856f1a810ed66338b9f0ece1c4c178888b12e10d9e0008763027233d43b08d3d137a02bc385876b06ce34fc36486a7246a0eac1e580d31f060dde171879a86cf1d8c09c8cf50ec234f4057870b0ed61d54464883d054e1ad43c0878307560f6c1a7c2ed18161aac136842f0d160b2e30e8920854f1c2c3b1813919ea1d9c40882f1173d04e600080af0ec21c2c3b38763077e48dc09c82a70b8a17342e58d3d059635041a78783246a1ad436f8d3f01a620440f58f6a869f04e415385c50ec602bc392874b0e8e4c0c6338d3b00f62e7c1198dd6854f1d8c15382cb1a821d8469e8d37027216dc05787690e160d3c39287210e921de48e888650d0e475c35391da869f1d8c15382cb1a821d8469e8d37027216dc05783bf0ed21c2c3b38783246a1ad469f88110eaa0b8c46383ef10f207242f342cb800224cc05742a7800202bc49981390ba215d20e5c6a711d104e609c80af24b20efc8018574831b47dc39183bf27421e1c7bf909b0b5608dc2cc4139815e0efc9d087871efe426c3b087630b621ddc33d8d3d046e11c2057c765031a32940578fef197d02be15381c90ec61d9465980af196a4dbc26b876119761c2c3b38755118a1e740e586b50d9204e20e5c70b0eca06346528763196602bc65a85c5054e07243b08cbb0eaa22f44098dfd021632e44bd8c4b26de1c5c70f87871bfe32c413c83ab1bea192429c834e815f1d944c9876319661d8465d818d194a02bc0e58cbf05961d1c65c93a318961b9c15387690e2e1c2c3898755118a22f44638891102621e45c0823312e20d1c1668fd303460ed2165c0010d4e1b243b4870b279e48d43c083c50b6e478c48786fe83971d943b08cbb087a02be3b28cbd0ec232ec7f280af059632fc1b387870b6e072a165d00323de16dc35a84750ce502be3b2818d194a0f0462580af0b6e1d8c65985d1196232f438a83770ce5072e3b287690e16475c65f40af8eca063465283c51fca177c27e8cbd0ec232ec3b18cb31bf60b2c65f81cb06ce387c3848cb10f8202bc6dc80b50a7237ca1b3c6b50dae32e48ff880d24750b2e3b2818d194a0f046258cbd0ec232ec38990cb0c8a1ad465c923b11524ebc5c042a78eca063465282a7197e0b2c1b3900307ea32d427e8fe508860f946f54475a52e48ea221c76509fa3f946e443f580021d940c68ca506ce25ec62589930ec632cc3b08cbb054e32fc3a093cf03ba400c0f58a510ad232c473583b1827636ba1b3c7650ec632cc2e88cb10b8a32d42db82cb031a32943b4871506ce3bc46258fe50bd20dde43b916714a10d9e3b287631966174465885c5196a16dc0c68ca50ec232ec1538cbf0ed21c5438587130d6a1b5c3bf8cb914a2179c43b885b111e47742a08c4b026a0ddc70a8366859700043b1876519660634652876119760a9c65f8741279e264c9d186c90d4e4df491a8c4b1702432c65c83c326ea08cc12383071b86059437f42a78eca1d8465d87631966072c16583b119620a9c1fa87230b32166c6fe80b5015e37d429c8dba87eb1c2c3b28755118a22440c68ca50ec232ec153897b18961c4c3c086b50dae32e44b88b8087631d242e88e1f0f4e1b5c35f42cb8eca1d8c2d68cb2854f1d8c3b28cb30ed21c2c2db85c509be32d20e5c70b0eaa1d943b08cbb0ec632cc2d787770d5232dc3b487670e0a1dac45f88c11102376c7138213082a16fa0c6c7650ec232ec3b18cb30e16063465f81cb0b5e0a9c3bb86c50d5632f45f5902d1b510a9e3b28b8103921d8c3b28cb3039616bc0c68cbf07a61d8465d876714a24e7c362936f197a135c96041cb8eca2bb20c6c76507a61d8c6598a5103964e7c0c681f11b8e0dd462593f5196204ec6d793ab0f7e1f020c6c7630eca32cc28785ad14a2072c65a83d30ec232ec0988343114a159414786c5189606346588e251fca13f409d92c71b71072e3b2876119761d8c65985ab03963c445f541cb8eca1d8c65985c51d1a1d8465d86c9197a400c1d586b50ed60bb41ed88390f3a46620c6c7411eca1fea09cc6eb1979044e3cf85ec82171b5c4f140e5a6be066a065c1a310224aec16684b501ce4b32063c5c514d902e62e28cf680d30004096933680cf042c0a340638226051a00dc5ef1c01002e19987250ebd0006005800106f227d4000400f8c1640aa006c3f500190006000800f0262245a007c0630036000447880c70172003c09c833903de16d43c6400f8002002c00d83e9122e003c2da87770626066a032c2250d62396202cd2070619006e000894d00c600044b1801b09ae002c02c8373128a1ce423a818d0002158c03385a500c9019e000894f031a258c8eb85b900cb245c4a8813105950166031801b08ea0162031c0011345007624383628037006c2b6801d00360004005806900ce032c20a806306e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b4394872123560e84432878090b722344b8484585961e0241fc3c7087120e600085b30b8a0bd487592a6901b16cc41d86c50c45201e274869b05e21bc445788791c951e2e18d8741078e1e2a3fed34b0afe0a8c8c3837a8fc347cc9698f148fbf0c6c1e585c320051f6e30e92bc8f974bac5d347af878e461c33d91ee8f3f0dec9a5479b8b724a623c6c1d11c951d9e79d8afe8e331a8c34d8c148e2f0c6c3a38fd9274e1f8238ac737254516762e28f451fb61672389c5af0d891c2600085af0b8a02644c287770df213ec279937525251c161d28afe8d7f1b2498e87810e461c843a5859b0f5e1fd235ec74927d519fe000874b0f0a0f3c95340c78d92171414c80c7263a1c8c3a587f50f5e3d1232cc00d1849193e1ab8e6a807f00fc2ce46458002033c9a88e768bdf00043a38fd903b90d662e2829913da1b2465c8359197517a60008ead26f9162610087f48ad71c94394831d246a1ee43fa456993da1e043a58c6c84fb09f416382d90f0514e635186951825149630b9354852f0a5c80a4505862e0034303825d05760e4435a881f0f9a227c39f8cf289c31d2c29244d9801a4b52260ceb9042e0ba414bc297111112d616c8953075e4e52165d1ab05961fd2207c2131eed0ed62438658876300043a58fb6875f1c8c20785910ff90dde8d3836086cf0e9c1d28bfc869f0e9c82642a78e8e1b5c3c141f98d3a1a846a74179800241fc0989125279104e68f7867b073d031e2d585c50e4e1c842cc867f053102be33d8786801b00341a782a702721d8400680c7015e05e417a8b1a82731d846a6876114e6003428785ad018e14cc20a8139015e1c2c3b38713063615fc109862b110a23143aa8d590ade159494f90eb03f20d9c6998c6f029607c41d842a7801a16b421980af001a143c2d680c70a6610ac20184710b8a17442ba8741054d0d3e83f80ae865306743964179815e000428785ad0a663c849ae842923e20ca4016872d02f6277a063c00d015e41fc00680c70ade04c42b280af0b5a43ac3a08f210a1e0c6c396812b027207c40578761028e06745398d3306ce36bc09d8c6f078e0dd49b340c7801a143c057834f02f24be406387611635031e00685ad0eee17143628679018e1e1a0bcc1790ae90d3e0bc800d069e11c20cec00103390d9e8ba8d44869f17142ba42a7863610120bcc00d015e41fc065c0011caa05e42d685d1213a11c43a48f210a1e0c6c9068cc70d7e00b4821820d230d031e05783cb078e003409c831b0196031c1538d010e820d3c28a83771c3e01fc82383a0869f29740a58dba854f04e406380af078e316c06583ab0e2e1c2c5c88755117a204c1a3822b0466170467d40c7818e02bc1e381390ea60dec6f641358d520a3a063c0cb015e0f241e38139018e1c843a387410ef6091c6aa8c731ab62eac217823305e20c2c6ea40c7819602bc1e383ab0e2e1c2c3b580c718e6356c5d582f107b620dc40b8347045608cc2e08d54818f032c057831b001a031c09a86170513143c3964135975202bc1e38c7101960eac38b870b1aa608cc1a38817106e494c1a78c14818f003406580af078e0eac38b870b0ed604d45228a1d05e20f6c41b8839102e1e741a382890466031c0858a70826b0034057831b078e0eac3b3876b054e0bc41ed88371072205c3ce8367026a31a48c08e8c826b0eac00687170e160d1c1a48f4d046604d41bb8d2d1a62171432243778a2a174470f855f0e5a1b7420643678ed60eac17883db10721e74144434f801a1aac14742a780020034057826306360a9c17182ed16ba1f6c2a18223043a05ec902851c854f02bc1e38b7307561c5c3b583db106e20e440b879d1e9a0a245ce85691741032e05783c70756003409c87610e2e1dac67e8c6f1aae032c70f8d33174e0bc41ed8837102e3d3453942998b8a1e02065c7611aae04e467e83ab0d6a1d843b3876b174e0bc4468400d8ec61d8469e800d1a7e1a9c4508b1280f748d4991931d0e4a1c841ce88650d0d00363b1813919ea01ec06590cb001a1d8c3b08d3d069e02ba006c76300f6032c8f783ab0dce003469b813919ea1d9c3b583db10721e748ed86f081971d8c6a0870b0eaa232441e8763027233d44dd89b90eca1d9c3b582991a762e7c17883db07c2378c065833b04660b446eb42998dce01ec3b1813919ea1d8469e80af0e32302c176830b1bc501ee3b1813919ea1d8469e80af0d6a1b5c3648d3b1a7e01ec6a08299078e0ed203dc7630ec201ec69e42998ec61d8469e86c91a7e1b5c69d86b5027233d4057836705320a9c96d8b1286cf1d8c3b08d3d015e1a041dc4299801a497414c87790ec61d8469e86c91a7e1b5c69d86b5027233d4057870b0e260d9c1368c0b233222a4447864f04560a9c838855b06e20ed2153c763054e02ba1b3c7630ec234f43648d3f0dae34ec35a813919ea02bc1cd82a786420ed214cc7630ec234f43648d3f0d6a400c1538d40801b1d8c3b08d3d06ce1d046a0800d00f71ad436482a71a7d00361b387250ec61d8469e80af001a0f24138839a801b00043b187611a7a02bc1b38721085e302c09c8cf50e8235043a58c670e8e34ec3a48d2b0e4a177c4dd89b9137a1da438587670ed6130417b83770f0e173406980d509b20bb425a82a70eaa4aec16683af0d7a22fc464883f100e20f43ef83e10532) (ReplayFast.packedGroup 6 0x5e41c5464583d24d941a19335000e26149b780bd017602fc0f0438b8b6a1ddc359813126ca0e2c3918725068610d426e804f04510e2e25393730c8a172c2e2838a8c8b1e0432281098dba04221c5c5cd03c105e608b84a703d216d43bb813126ca06547cc82ad0556255c2df83ef27ca243c41885cb08e1045e08b838b0e2e159427e817919ee4a543778a5d0b6a04c44d88fec8ddf0c841e392db235a49720bcc71711421a4400681791a9e351c39885a9137a309a0bcc6ef0e62045c1c588a10e2e26f435987af0b6a159479b8691001a0c6c09887df02f2491c92e815f0756274c1d488270b4e1f824e9cc091462302c606886317b51bbe4de8717071613f44508691001a303c6a182ed0b5213a4377830b1bc126f608b838b0e821c623f0c00d1a6e29ac8ed85a90fc126ee4e98a448fc307443f04719863604c44d3857e8e2f15bc1c54659894626221c5c11713ae1c5c6a78cff1ab629d460a871907520e2c6a385a90e6219621c5c00d13ca0e2c4f44717822e275c9c889bd19f2340418d8435042643a467d89bb0b6a15843bb87170d6526f608b89d713e64e440068a710e6226ec53b8d49137a305a4ddc75b117e220418d911f086a084c83d860313761cb2538d391001a35445378c0f1a861cbc4dec3a9137927de098934a93e74e442b089e513de1cc42da87770d660c6c38b8435042627cc1d489f71a8235548f288f693ef1cc400690e920b2169c69d49f3982e43a460849ef801a35446078d2f1a720ea439b8f8693d33e1c69f49e58a1e4be24ebc1171e6e16d418d81311eba10d493d821d0e960f1c48584050001270e4e18c0c93a700344de8c6893872f6c604843b1461247e1e69382822f045c2da8131114a15943bb86910ade173c39889c10b6e4c5c6bb8533082a270c006891f139333fc3cb8cf6923f057c00689c70b521e5c48f81d114e9271e65a8a6d18d234b44e2c3ad27fa39449e949c386ce1aac4e183a519fe33dc67e867321aa26224e1ccbd14a232ec65a939f1312435472549c18e82400c40487fa8b9f32dc67c8d43138231ac6978a6f08770eb40e88ee127a5045e79b811685c31aac0b0421b8b4a10ea08bc13104360b842da81171aee4c5a08bc21b05c2270c2e781310b6a14cc20a800d0aea045c2e89071086a180c1098629110a23143ad8d5b1a9245ac6a045cf84360b846a88cf90eb6231c43c8d430b6e15d453785d103a2173c69c49c3938632fc1d28d00938727043b8876f026216d42998fb9082a00343ad88bf11020c3c9ef862506321c347488cb9221233ea08bd3170aea06fc08b49c1996e0e9467c49bd83a20a424dcd193242a1e2231bc25d1f89086e09882e10b6a18dc10d874b06321e2499089b9137714342ba49b98a6646dc2ba84050b1e40d411d8eb284370b8431b821a86cf0d9c65283a917d526de1959020843704c42da89ad0a6615d43a4821b1362157c9f38eb304763a0402a9320936301fc86249ad826226b231bc2e1136216d409888090e960c6491193210c6e4bcc29949b380aa10aa4d8c5b50262202417092df0ae926be031837093571c9c395940e83c316d445d89ab03c218dc0ca41099256078406980f1021120260de924485c315842da813105c220242e285cd13561c8c393872b0c6e10d419a837b00c60dc48a989a725fd26ae2da85330bea04240ca804f243e480a404c1310f0a1c943a5880885c30b844d1cf37026216d42e585c50b9a268c1e681e10e1e4c840ca92fd1061268e09883d1017a268c4d589ad8e5620224d5c5b50a6617d40038108934704c42da837b26420cd408f87dd03310b862da87771e6e04c4170874b079a0c643c0932113461acc4d3cf37026216d4111821d25e200024d1c6ab0dba24ac0f0837d02110b8679b813106f60cd439287810ef60b8432287fa9327033c372498d860e26324c8c17f26fe4bf42bf46cb877e48dc8e386cb123b06ec48e46cb877e48dc1f791c70d96077c17a843f0f051b2e1df923707de471c0ef843f13024afc3c38721098e1b2c5db498d915e10fc9614981877e484c8fb497f8b26403c2cc429d853a03bc981830d0e4a110a0c6c5c5031925f635a897092c71d0496c86c9127610bc91a90cb0796258a4b7cb191d722b0a4b1c5dd017e4d3c489400180023fd24afc0011ead023e000808e92b70004831451d8002147228dc0010a350c8e00083229067000441944d5800213524acc00121212556000931292a700049db4951800227ba4a7c0012725253600091e8928b0004946493380024d62497c0012731043e000810e9257000473b48e580022392493c001241904a600081288c7f000431f49238002256a48ec0011e19163e000858e922f00044e947e780021f9a3ddc0010f75244e0008f708957000425544af800212ba02bc00100ad2446000904083bb00040ee47a380021e8a17dc00105f5243e0009374877700041dd443f800210fa485c001247120be000882e9213000478b48ff80024b2a47dc001266123c600093248fe700043f948e980024c7a387c0010e1d239e000923091a30004485441f8002107a466c0011199073600081cc83c300040f04441800211020b2c00102c922be00091e2913f00048ce40d38002034a445c001231100b6000802c90ef00048be487180024612422c6c904da2112217c6c9085e)) (q (ReplayFast.packedGroup 6 0x4c40f044419e6e04c42d1876d135a14cc2d3841518ce0c3c99d85c5088215a215dc5610eda045c67c8d511a5e1d644f788bd107217144098cb70cfe4f7463541f983f2045c0068291163e2c5c57f93ed162a141415d8ad923061ce441588c71faa2b0c43c8f512046179c2db89ed163243a4109852d0afd14163508b168577003496a875b1ea2231c38d9092852316d409886c520460ff437785750a1a14cc98887cb251d07e62de833b0ac216c408b800d204607e458f8b170ece2b0c63293d483f3045c2d89023067604c436289ad03f20d0c29c928f02be20342b0833b06ce141414882bb03f11416006938f1a690aee38a80b9938a1cc418b85df19fa181c282825d0576142c1c886b519ea207c05c88170f0e1d5e1d593d28e2b00343ab8c16818f1b2435380c7246a1e0425ac4b5059507e608b883b0ac24e140fc45bd822e16c48118561001a16f458f8b1716221d9c561873727a916f608b85b1204615840988f370d8a430c0fc880d06ce16f40f0c74b0cfe3e342e689a30f06171436a81e08b7b00349c78c728523003465f8757196107e60068cf91aa234bc38a8c0e822f1ebc0fc829112de0cec2b28fa90ade045c5018b1102762c541bc84fd09d23f32170c73f0e6200342dc850b23ba2164430887b276645dc16d86070c0a11fc58d82e1163107e60fc81170e0a07e4148890312de158408b8a0316221d6446288bd1122204c2d38b13031a171457693d307564e842de496f8522045c4afc92907622b62481c117163d07e60fc87af822e2c72164c2c90f0513661df8e8b02d216c43bb818d053e0a8c1f781870afd07e60fc8117163e1ebc26c487390fe22546df47af822e1ebc4948b1f05220ec456c87390eaa22fc440889710e60efc0b4825712061d1c3c186b50dae36fc58d490384ae2c648bc8b1b04da25bc5554873822e1ebc58f892905220ec456c873914061d5445e8813118a22445768873162a16f43a389028b7b0c5c08b8b1f0e721ebc58c8605155616f4119897107560d2c35a813b01562c42439c92907622b64576831705b61ce43aa88bd102622fc44b8731001a16c42b0877716221aac7a68b1b20720dfc3038265042622cc23f848712ae14249648b12900f143449347fd8b6e0eac9d04291822e2bfc148856f022e1ebc58e8b1527da201c5554291822e2c7c3d7875b118e21e458e82910ffa2c549f68e4a8ffb2c7c3ad88c50f3a2c74398800d0ac22c4439b87fd20b221cc1bd895f158647048bd8213094222724afc5b1163a1a6c3bb86ab16361216242886690e7257c84947fd963e158458887370b621d6c462879d117e225c34d89290ece1ddc18d8bdf0d561ff458d85230256181c43684a316320f763a388e50e590a461ee81170f5e1cc42b78443001a2c7458a93ed0d360a423d7c117162d0f7608b844310e6045c2b085b107ba110c5768b1f163a2bfc5018b110eb2231445e88c90f3a204c41e93dd15b21ebc5618b1d06321ddc1998aab05524ef23d7c2ed23323b5c1ed43dd87ba0dd43d78117088621ce08b8b170e62003458f8b1d0e0a41623d7c3dd022e2bfc08b8443162e1a843d7874b163e2c7443983ab0f0a257e2e285a7162521ce3ad88c9107a0f6c1788aaa8f5f003496a8b1e8f2f2c54501843b1621173e12e826487bb0dec2b785650b9e1cc408b81f90e0a110c00687af0b6e21cc4af83dd075a32f43cb8cb48f5f003486590030d6a0eac1ee87af19fd0f76006887b106a0f748cf8b1d05e23d6a4afc9bb18e121ce00689c88f5f33dc2748f148e9f3fec9644719838a483c1e847058b522c5235ec5330c9a144c2888223043a00b2334c5d10d79110e7a8870519490e7e30093510ff50b567488334853b4c442c741978e8e1b5c3c441799e1e44f4252912882df02fc06781ec8273066c0278312822f045c0bc83bf0b6a1ddc14e8b9523de400c2b2856f073e3cb40b782d50d660c3409c80bb02ee49720b7cf2d077e48dc3a7819702de0bea1cfc1e503be46bc4af8177073d0a7608b81790b6a1ddc38c86b3053a21cc1df923703d207940ef85750e92496422185d901a50a76334829d1e5919a60f481e502c615d400386688e3305e408b85b50eee1d3c439811702f207a42ba87490e311d3e1df82ab054a3cb40c4839e89ab0f9c26a4179826205e20eec74f03ba126c24c8f0883bb448c2528f0a8037006c8058499094a38120bcc179022e16d40ee850f0a261ebc0ca8d771062400a3d7c11702f2077428785210ade15940ef925d07ca063a0eec5b50eee0d0c0ee819b009e0c4c38e41dd86864c442b785b5117615940f289d7033207743a0935f0baa0de44ad41dd8e82432c0ee92170dba1b843d791e123d9275e0ef81e50eee4f9486f81890b3e49741f283388f5f1ebc3c249d3878239f448749bd8dca1e1a4d3c83124060d8e2e6878481cb03940cc41798b6a1ddc0bc83630d6604c42ba85b50eee14341a18e25251e1f2c3f0c9cd0cf2387a3e5c8310c82480a3d7c47110610e2e2da838a8e2f06640cd931126bd0d8e2da87770d5605e437783630e9215d2377c1310b6a15d41c5c9cd1c3e133c7fd4363826216d41b18199033606cc9af87dd134e255a1b1cf37022e04c44ec85b50eee1aac412809f055a0aac19b85bf0e563a0474889830b2e2ea45d58ba70f960d8c5d24179822e) (q (ReplayFast.packedGroup 6 0x16c42ba471b8c621c6a406c7650ec22fda192c4cb064a0dc233ac7270b8a19d414c47eb920a010436e848e861f1d2c1e391871ba20c3a3efc2fb26e11f2e30793ba85bf1d2c16482df0f051eee7b6811a85bf0b7c1b846d5879a1b540fd47af821a47523cbc0bd01a2140a3c5cda723d6140a3acc38d129d171e2e386008e8b0e34299471b8a421cb238cd0bd05651c5613b82cf017a45b2384d2e726d618f2377c89f0c2623fa190c74b230e1f2419043638e960f3c1b146db87522b2a36ccc01074e32a2368cc03074e32aa33fc02b002e08a212cc76504b11916286855e8c831f0426685fc89c7077c2d7817109c5174e28a85d28c47048498d87c08bfb143c2d685e9a59204342cf45bd90ee1cb22c2c1e5032915f61e783cd09e115de9df872c8ad3148c39645398eda18ac88d44f189e213e406945178a5e11f2282c0171199134e2658e8a896f13742c7438d82660e3225ac7750bf21bea221c7750df9105e368844b0cc9103e086818282231d9408843a385f60fba1c6c12b00590c8619083c721260dc42e684cb028e0e8c0138ede86cf1a7447b430f86420e74265837085c30f1c76e429189a61eea12cc76119c5094e28b89268463053c3f541178d2a08c2088c3a721f5031e36c86db01a502e60638fef0171032e106827a818f02e406380cb21260f1c3c581111d15032e08b80c70172032c2b7842f0b5a408c3a0831b1ff20d9c19b870527722c5c3988aff1556003458a90cf1405032e05c856504a6031c05c8741022e0c6c3ef80cb085e264412c91d51ada148c2bf42598d4e258a129c0b90aca02e406387df01721d0408b80c725b21abc1ac8247108a4934701814b05c22c4a063c0b90e8a096406380b90e82045c129850f046a0e349fa8ff902960c3c4c1829119f62e4462d8a5d17fa08cc10b8f9c861f1d0436793e127110a4608b80b90e82032c129838d018e09649fa8ff9082e0c3c207829088834cbc37f440f8d42105c2d6800d026216fc911841502be271c20789c30b52085c8dd44178296329465a8c4b17022fac5288cb1042e0ba40e8813b1f164f147d042538172032c12c80c7022e0c3c12984170aca02e220bc2910b6a04c44e08719262e06fc92e440f96e6287421d8b9c84a71cc40068ca5196a312c5c08beb19661a8c10b82e90b4a1dcc8cf87f90756094c40c8cb8871f1b2435384b5246909660638117061e02e467c8cb7181e2e8c12c8c6b114a2c5a12cc2e9075a0f6c12c883704ae097440b8d4d058a0d6c6a540cb8ade02e2063c1170172032c063438d8bae400c0de87c086b327b425b8c8c85232bfc3cb8ad88197380c35790230b462bb4065852d253d032e18785e90e62003457f8b1915562b6416286a114c1031e08b8e03162d02e606380b906b2045c1c680cb071e2c7a03dc6c90d4e01ea063c0cb163e0a4406343598196045c7018b1e857710c43649323263a105c1c4429181960d6458f40cb881e045c05c829105760e341df881906ce05a4220844320fe390c2bf80cb0ae9110e69d8c0b173e085c87444418172045c15d84e105220e3421783bf1d1605a488b807f063620642bb8991019e19042e1931d09260b82207c11701720a4415d838d085e2c5a1c6c3bf246e16c40c686c524320e344c6929308aa05fc9bf93f0871b0efc2e681b90f0e4eb41f742e196322b6458d8b1114062aac16dc487027608cc7d742bb822e02e414886af0f520efc2188e03204647142fe92288523110435082bb071a045c00682e105221ce43828aed16264e6c16d8fd4857702e408b82bb09c23bc436a83c112f61abc437843102ca2542170c0b9022e0a444af42bb822e110c1c6829105760b6c56c838d0e72045c148800d1dee2c5215dc117017238341c685050e72045c81185a301720c0c1c682910886110458a82bb05c22c443a4891d0a1a02f40e58b1b1f46103c81c4505822e0a4456c4443871a031c576438d88820d642218117017216c481182db0ac213843628505071a257c18b8b1b1626097428785c51e8a11c40af847f07222084132438d8ac231946058c1317b6143c2e28f4508e2057c23f8755117e207444b838d21423982282d02309c23194561895f16220c5c397850b001a2c6c243860704ba409a221caed06b3045c1ac80b8888302e408b844105222c5a220c117162e0d662d890230e1207a40988645032a1c8c28989a681730d6405c8a76885f380c1c743678d42045c348828f0f521a9434b8c0f1a9a10bc3a4884486b30d9c1ac438f8b6a16121b3c367022e02e42d886c514e615845348737204628c48788a1c86cf02e4537435981720aea187c3671c06110a15dc1170522280a0fcc4871b6d07868a5857e817307e43b880b903c22c7c57f8b150b4a2c4c41183ab0aea1d242e8878483c302e4063c291022d02e62b081f90b46045c81180b9163e2c5c5888ac30eb222fc40e8897018e2b643628b1b231a2aaa063c1170b46408c3a580c7078e461c8c89093073207ea063c74b15862c5c3b8811715da031c58d825d1b7e099435a81fb05320eac589857d071d02e608b85a3204615843b881311e6e1b1415d862303c226b42208533082a4a3c0af830f182e32fc05c8d34861f1db43b89183061e22fc40e8359062e4ff41c88bfd04ba33f21acccb90b4e1d1c1ac8cb28883110463941e19e6e) (ReplayFast.packedGroup 6 0x28c0f0845b9e6e4c64098818f18d6084c111934b066a405452a8e811d22288c1628a9083c31d4c1bd85b5263204c44f292e7136206867498fd102a23d7a051c7530e721d5445f888106f6028c6348a6281471d4c1bd873901462b2c05c806d1d264b9c98c40a38eaa22fc4408c69172d01c63a9837b01462c1c03881a103c21d8465987390eaa1d4c655845b118a22445618c13159a1944305897d0f99116e3b08cb31545078658381f103421d4c1bd80a319561d8465a81e1196627ea0f0c1d1209d06863a9837b01462c1c0388cab12622aa463d8c7314022bfc036875306f62afc0f091c118e22c249738e6680e31d4c1bd80a3160e32ac356845b195a177c27a92a90ace439c3ca930d269e2fdc8f383090d06413c06a80ef1d26068478781530f5a01c2656c75306f607c4656904e996b1d845648cb387521a647ef8cb18b4624da656cf5b0ea60dec53893091d6a0e1c9684cab924a08949438ca59e26258c1994c93884223ea328cacd158a182c11984370ca131fe81482e304960ac488b903098f71d4c2ba4c73a21e1d84636c69725a92c1e05185b5126d2b2e3a9837b13c920e618b93c281471d4c1bd80a318da31cc63d8b0715ea20e45654c7b8e721d54464883d23824d2c0288e4307720eac5838acb24a62aca639c6af0f52028c6368b070ea60dec60481e715ea23f635788fc98e3482c88b83b898db1d4c1bd8e0318d74c640989021031d028e051856d230622fc440930b0171028e3b0869518da31ac051875306f61ce481c821323822afc7ef8e3d18df460c464883d117a204c39c83ad03ce127c1ed824b1eb531b60518c6b0e721d5445f8881202a2b0410b8aa8814731ac39c875306f61d5445f8881202a084c990833323820c74793804b01461abc05e830526f20ac2635c7390ea60dec3aa88bf110231a680a8c6784264c62632cc09209d24b6496886c98b707440f34c4ba3c241c2022c04508be3a4a5fbcbf71fa1309e0a587bf1cf642ca612c3a515a9305e1d48abc8cb3182c32c4c038d6a0eac8c5475998062b5a31ecb0d03a22cfa10fc9250d624da410f863d08521d62206cc97192632540078c78869b0d342064871813221c20f1c5ab03c510ee1d2843a93a70efc4e94c158e6a3bea478c8f1125525be392896e92573cdc49549e59e6e27921a6c7490699304e75287a298230c6475748938052393a1c9c3931e710e661cb839887f31cf444940578e56015a075c72f01d5018603083f88777098c1dd49558a2a25524e5c76113951c7e398871e981f1aac71b453d8d4214f2606c7350ca1256671c8958929b24944a6492f924a24ba007c73b001d242648485c6953b2a7434d86931929302e1d58f6098132c1c50581d11671300e56f81d113f92ff6894913308ba44f25fbce7b26f605225facacf074e2be236dce5f15dd078655f831b04c61dbc79886030c32183c30d838d03c21b6a5dbc3a515aa1ce45db4beb94020e944ff4a77874a2bcc56a8aef13fe4a2464f8efd14ee4f6a478cf3711e12f6e58583a9159d2ede3aa88bf11024c2a5d5c3a515f12ea68ab916308be3aea5cac74d0e522e5447d4ba79afe26242d491428c8317f424880cf0f3219024b7c72b12de3d125d2cec325a916f63a385bc91a32f7c9784529884a10744ab89d711d214a44684ba38dc2256a5d0c5290e592e7e05b80c103ea00625ced103031d16f647285bc972b113c3354b9184260cc4898862c9717142c9d94465919220f4462879d05da11948cc4b838e8e0ee474593a107321e0a5c0c3cb0b864e825b9d40b0f092d763b2876115f1189639788b11faa220c38687370e72189463c4b3d8eb622fc44088c10e5e4b547138258943328645b78b8525122e0a422c845154d2c7e57a83a71595268e4d18af4963707247254b1794720e9c52a4b1595f60e9c56849a3874a2c1a271c0bb09c51136226926924f924ae09885bf0686089c4d148718b8a3f644f186e31255102e015840b10e12c4e5738b5115a22c347038afa884f089c2134b11815a1cb253bc11d0241222e9c083ee8bdf13bc27b890f0bde17349c1888a94e71cdc39c8c7e94e3108c92f41c38e561c94684941683831c9c39487210236070c0e0878492cb1cd464946f581760f140ef86f512c929be0dd891d0176079447346f5837e0fbc37a878694d717543c34a69a44a1b1c0dc92e48da31b441d483a517e920ee3b2876117151b6641d86d894c33f544e0c73513812976394831d063e294620f927494631dfc38046db8db62c1a4f9cacd074e2bda4f7caa907522a8a4f4c697156d0e561ca81bd0f320cd24f2c131031e0cd44ebc425083a23ea2e9c5d30a2a05d48af45c786660ce409688fa80d301a447d8334882f482433241e383c6171a1c1c31b23820e0c1cd420989e21c041f188af0412105a4e4d28310e1271e2d48ade938b16a459e49c388961772226c74d0899270639b873918f526ee2d385a91af91b2e18186ca8ceb16ac33a47198e320ac233ac7210ce926b606882409347088443b498d8b4e2cd24b7c5c5072a1e124b1c421063a0e324afc0f10565254607890bc929f169c5974903934e05c42e287fa91ff23fc1d283a917f123fe60283a71959233628c889e914b1d943b08cec908b0e9c551483b874a0ea45f9483984ba279a41bc6b1044a18f2415c0011043)))) (q (q (ReplayFast.packedGroup 6 0x2cb220bc5a7158d0a662d38af0807f0d8c3a585ab082e171414c803f099e12442ce802902f9105e1e3941088231d2c14c413f8a1e04fc201859e87ef169c56e43df85d20a5a1d9c5a923350e166128ad68707023449c436f8d5e3232160c4e90d3a48ec72586730de23f4c16081a524550d9e2d38b0286930eb4855849e864f18c483842ef9efe0e143c342cf8e4a0b1c1c98782856b224c28d8ee305ea1474208802c84c34d74326842911d108be79089d4845b1d1c4b7872c83c3087447441d7929a24941128f010b764d7421488fa83470c9c135816787423dcc9bf4157924a08948d485bb0e520c7420f912a827f143c99f87c0820f0ea44fd40e7844a108c780407d952a0d9c541407180e2039c572807101ce1d6c45f88810ea60dec0518c950d4201f2073c0710ea60dec39c8755119220f40738a65144e041c51d82e924a60eac1d68a59238231c41c183b91d160b3c03f8ec6820f01c40738a65144e1d4c1bd8a0f04fe243439c8755119220f445e8813117e218440e89f714b20e9418b83ad1296079c24f89e7045e0d241ed83b3045a098408382ef0ffe20047669251247e1f9409f816703ae12048bb40e78e721d54464883d00e2039c0ab8bdb034607841d68af900e21ce43aa88c9107a039c0ab8bdb034607841d5875306f647046388e8b00fe24fa10ac0511c8507861ed8ab705d22b3a0abc0e70e721d54464883d00e2068c0ab8ab703c22eac57c83ad07b60bc45a841e180e2039c0d181570d5e1ea49f781e715f1055e3a9837b00e2039c0d1934b023a47041128c7102ae2adc2b680b925ce486a0abc7390eaa232441e88c70fa64fbc0f8856702ae0574818824f06820f7a0d1c0e700e22c2a0acc6af1f75039e3a9837b08b61d4c1bd80a31c0601c439c8755117e22043a9837b1ca608545e5807d973a4c62038c07102b227f403881591486285c3ad88c9107a01f451692532566068c34c876107524b54462879d11f223d415a8a4d2582466407385e303c101f603881591486285c3a9837b07ee29344fe875b118a1e7417886930dda1ad44b58a4b258201f452486b125ea0dbc52384eb14890fde038815913fa0ad603881590ec21d4c1bd82b500fa29246588c6c856b01c40ac8a430ea60e94520831b24f505660388159090a0ad460b84a12396105c1fb44a1856a1d6c464883d00e2056424284a1154a179495989310eb117960388159090a2af2250caa5157a237457042b5856a12160ac875308ef0dec22dc0a318d50fde3ad88c9107a23143ce8b7b16ae0bb48cc89a507b61ad46058b7882b31d4c1bd8cab07ee0564038875306f6116c54e8aa5082e1dbc612848515c1116e35783f70eb6232441e815900e21d4c1bd87a903e21d6447e8c2507c21a5c5528ae1186231fa20bc75b119220f4462879d15ce0bc44b586ed07b6179457143f782b20ad60388ad682b31d4c1bd80a300e21d4c1bd8159042b4c644f28223017222ac90d41598ea60dec5bb807d8d2a181c633907a80e301c40ac821500fa280450886930e721d54464883d118a1e7495a89f913f625ac37692530bca283210ac15900e2085415a807d06161d4c1bd92b521fd0dbe4b09013277a11ac20b42b5842a0564038807d0ea60dec1858aa903422b0210ac2b5042a0564038807d0e721d5446287f7117e20743a9837b0ada2ae458e8ad1162601b417492b723810ad60ac80710c7a1d4c1bd81f1209d08663078f30842b05640388b0c80fb01f43a9837b0ea632aa0d0c2eb21fd056603e8753026f0dec051c18f1e6e1084484407d82b2028c09b8071141601f439c8755118a1e74448875306f62d1c3498ab305e22ee43768b430d6a15844f182191649056639c8755117e220480a82130d2a028c03888c9107a23143ce88910ea60dec0ac8a01142247045f589f905e22ee437683db0d6a0eac1d687830e8e295a0acc1370e721d5445f88811312158480a82130d2a028c3a9837b034205648e082151c460ad425092c0856b1ce43aa88bd10262a9c9ee8aac843304ec7078fd082b31ce43aa88bf110240541098989082a1d4c1bd91c10b62181c39c872f15522bac9d985090ada056429942158ea60dec8e086db264204ec73d8fd0834304dc39c8755117e22044c4901504261a5405180710ec21d4c1bd91c122fe3f7c2d88415131a143c090856d131617a405c8e9320fa3ff2051c0a30e721d5445e8813117e22043a9837b0342116a0f0c6bb0d7211da0d0c1370b661d4c1bd9319026227942b092e7184e068203eca63172e1d4c1bd85611a0a15b409d80b91fa201b403e8e92826f1ce43aa88bf11021d4c1bd81e1026e280410a90151415085610991c117d631bc4ff41378ea60dec03881e103e204dc632875306f61ce43aa88bf1102405410991c1131210542b388c9107a22f442b821505e208646378c9f07c1086653b8bb70ac602e210ad17f18de2bea09bc07103c21ce43aa88c710f204dc68f8d151812392a0e7c2b520b60ada09bc75306f601c40f085670e721d5434a88bf110240545868219042a225c1b789890c0e04da0acc0b91316486a09bc2130e721d5446388790fa623143ce88bf0ec21d4c3978b0526420ccc08e831511660fdc91d84e91c961aec35c86f1039e04dc12881588acf07c47ad904e83c31ce43aa88bd102622fc440875306f6) (q (ReplayFast.packedGroup 6 0x4704042800b1d3a02e4199831d0e521c94395857508c605e430480b50b82235c17b86c10d1d01de03b80850d4e1ea436285750f621d7a03bc2fb01ba01540f5882d05aa01da148c75f0e4a14bc19a40dd85f6021453c86f901ba20b497e867f0aea16c449a81331c86067449e82908df3021453c856f0ebe13f43928721066a04cc2968f111c8619fc49e85cc89ab14ac78842fb83d61382148c4630b9907ae04280dd8d561ea44914085810a0ce42978947010a16c406e889b105a0bec1f883eb03d617fc26a893701721c04148860889ab251c042833301ba1ca42d886f885f7251c2d880dd05f6135449b871c8b97124c0ee44d5928e16c406e808511360ccc17d8725105a135430085cb12de124c4a983c3061a03bc0ee46f98c72297a17dc6f90bfe1ef20bcc8d90f1e0faa042c0dd02f2251c2d88085126e01da042c179128e0bec49880b880df38ac042806e929b18248d8870085f71fdc37c82fa82f303744a3817900aa16c429789d9066a20b447d877708421aca416c26302d505e641689470b6224d406e84c702f1017e12e805e877709dc13d80bd019a03441dd482d81ba251c2ff83f10f7b0fb407e82d30619131e952929080df01bc71642d58442108435c407780aa14bc03b40dd85aa0ccc19c8725098e20b42d88feb01720f9c29780dc87cf0fac4a683f081bb03741f685ff0fed03761f380dd0c021ef4304482d801615d2263c2d506720ccc18e91c11136404426383f102c60aba263c7290e4a0c0441691b3004a131a4a6c16307260aba4a3cfef0ae90b564a382d5044a1ea415483f1129a4c142ff894b8ea602e24a3c9f50ae9248e2ba875f0eee1ec639287b08d7323ec35c456982560cbc2de42d584460874112856903aa4c4421588771246100429782d48ad3251c11285690eea0fac1f881b7129625361f885ff0e3924d649a85329297088c10e81ef016e1aec35e8877065e1cb43a185748ad31ea44a3821d0ad11c763fb80b88ad315d438e874307d61ffc8e281b7039a0acc2b49346928f0aa44b987a90ae924fe7ce8fa705163b2a49ec0b523621a3a2fbc45f20ba406c2fb8f189273390c47e43fb9422284c27383fa921b13f430444d38c9e134a484c0f9267123f6344868b012606721dbcf77058e0eda005c37900151fbe41687ef07dd23e68d888d7080244b247ad1a5239122ce3ba8c8c8b4312242d046f98df23a82417c051236e1cb44198613045120065fa8ba48fff02f406681ee81bb17cc06e87808b9b182405c44c78e4a2e8ca0b448385f246fc9d34463807a0bee2ff83f0806703145d189e309a20d82018c03300623b12042c46308be3f82029c05300aa0ce202ccfef0aea16c402c83730986021417d87ff12ae19340a488012152131c4ab80830b62193409988e50905131e13c82cf0b9a4fdc26484c7103b0f8c3c3480185f6020c4ab85b10c9a04cc4a28a5e8b9b0bdc16785ff0be617343c8c79127c60fba3ffc0830b621ddc19885330a22144c35e889f0d65020e1b98263010511a6393872313910bee9f482fb08d2108421487e58a5e1f32234c37312ae052423485b109861ddc35987e51d221d1c46847e5859e4fdc2f985cd87c64e02167ca2b17662df4167813b1fc50bee2d8900923ea16c426183730eee4d44359814b055217fc2f983ef08e249040398a2b17662df42f2813b1fd101ce6ec807303b50b3e5d9843717a500f607e803c810b3fbc2ba85b100b2130c1b980850c121ddc0d389570c9a052419681b124ca182405a85b1059e18042688747274d0b3e1f481630d660abc88b8597057f28ac5d9857316f906c62d887b511ae18041f28786834f0cc429993e70e461c9c22882492366034479a4085810a4c142008fd9049102162d887770a5e021421084290c661f32042c5b1098614bc290877706e6021419b857f0e4a0c74748808313061acc0d382cf03620a9415580bd017e165c3728bb317a610dc9f282be859f16c430082cf0b9a172c17d82ae834f0f9473240858656015404281a7043a4c440ea85bc834f01542908e450451021602a832b0b62130c29785210eee0dcc75a858104fe0ab415482a3043a4c44468882f029205a49648e9f010a18043be83ee810b14ec04283e50bea06447f983d5034e062c02d90d7222643dc161824f242116062d88a5e898b395c0398e08857f45948ae866f21d9069e75881a71c9216046b0405b88c2442c8668f6f1e323f8c8a382bf049e016a261c98b25ce4dac3264483865a1d1c19e40598aea16c43bb87e5090613142ff83f107da03f4169805889071eb42d887770ffe17fc1f883ed01fa0b4c186829f0a02439426484c3227619bc24147ffa7d23c3c2ff8073209d1f963d687530fca1fde89e8e9308c644a23f2d305080209248d880d10a5e0cd48fd81c28f9b0dcc474857f01051eb64c592e706711d6606880bf238a251a3a9ce93227a1184899456984c60c6c9a586bb0ad10a0e6288bd91c820a0a36dc72908251aee39486190c361ae61c683348d631ed446b90ca8d3304ec5d9469382763262328ce0f0f0917962438bbc8bc72a3c09d8c908b3f19ac1b092090e560cca275c60b0d6e0fe2267c57116a512861d5893d12e112162428fef16a512162428d2689234ec491d44858ae215bc69284fd19fa346427593ef03e2419a240c5a90b4e) (ReplayFast.packedGroup 6 0xdcc18e81b10b2e045419b80370a5615fc05c83ef063e4a2c18e83d303b213f41da8eb7214a419c7f680351051076681189190f720762167c6cf1fad00de08a833706e60c740d88597022a0cdc39585330afe0fbc18f928b0e4a0f4c05c82cf09fa0ed475b915520ce3fb401b8828876b13942738bc486fb3adc7979066859f1dd4381844322da1dfc07882b7039626e40ec42958e4a2e54227877f0c8904560418059022a0f948e291b50a5e255c1a081798e9202e43c2854d0c110456196808300b214bc2868957026605e48549197015202fc7808927017218242a9811482f304cc4ab852d00b2143429783ef258a0cb40418777124e069c1a0817909fa02e4304834d0a9105e628683ef0d8a02e425c83d302f203fc48e41798b2e1bcc4fc85970a6a2a8c142921518ba35b42a981790523415c75181531fb905e62cb81791d563af47318e85088a39ca0ecc2851545069e16e81d880b3016400592e7131622ac04088250afe004c0f280f50327064c1f74059801601641bc8291031d016600580590aea07a42d992490262063c0cd805306264bd202cc00b026215d42da808300b224ac130863325e9016600581310b6a15d40f4819526ca020c1b992f500b2013c9f28313252620240d3811f21e9069e0988575086a15fc3ee85c508e1016609885b50b7e1af41be81a70b99009e6ad84e91a91003e26889e28017002c1bc800f1042130a007c00f004e14ac49b805883c7193c08d4059804e14ac02c800f204643d202cc027001e002c041837312ae01642d886c50a5e148419b857f04c21c9418e83b710fa09ec14a82cf048a0ed420190ef24fe078c31143b5923216c4362841525920bfc1f193ad0f050bfe3808597050a1ad45b08b65076a2da2167ce9108021be214ac72503d717cc98341b18fde1ffc1204027801e002c0418373004e0cc402c85b10d8a069c29984690a2224dc05c81eb036106461738e3480b3002c1bc8574804f002c041800f004e02e4007800b06f215d404180590d8a1934291832d03220e340d884f309f617fc2f98e4500e506c6304894d04920fa426886008323002c00780590d8a0de42ba8083032206c40f5c4f309f617fc2f980728323255c326802b02660cb404185bc83171dd422186fb05fe215446140d797ea40e458f405980160de4410402780b2009a042ca2b0d322df202cc6ad0c2a18ea013c6ad0c761ca43098294801f01640078085004e002c02c802b002a1f92013c00f00b2009c042c2210171009e0058027002a020c4a280b8801f0164007822109ba002c007833106f201640ff821d06e6009c0a480150aea177c2d881a70c1217fc0428609015200f47ac81db1bb200e406c81eb0462035c71a4085801e002c1b9837900b208842ba85b1034e18242ff83310a6611a43bb8121043a009c0a483d3059e27043aa8609040207fc015801526a202a4359939d08aa19b4002858102f21274704400f8016016401580150f9a14bc0074073921e222a007c00b06f2016400a8083004e251401587cd1f7615d41b983d300e606c42ff85f326a2003c2808790801f00ac2288691004e052416789c10eaa231444880850d56003c20d8462810b27043aa9351215200ac228802702921acc04282730cfa16043cc81791c12127475841798bee117c7ff40738016016400a8072810b00f41428b6516ae28545af813b08363f72039c02b0f9a0c742918e4480b301640bc80b880b729d42748a6c80b305e404284c500aa002c114827f010621dc195833106f210541b985750a5621f408f869105521aac988842b11a201640a4891708021ccc3aa88bf118a22044488b910cf63ad4231840d09b2076c7ac80731d3e00e41f285ff0bea4cb47f9819105ee0f540c5806d00b63b9c812467b898a002c041808500aa05e419593110b791316005837312ae0524042837902f210542ba852f10fa0cdc33d8017009e1be498282450d82165c17183e909891be639487251d2246cc4d681c68cf7020c19b837312ae052420a83791d023a44122867b0d830b3c2c089c10ea919ee2cb82e307d20c4c262c4c500da0fea2c0c8c5109622fc44086910b02403455a458197922f348578bae88c7231444888bf1102003c806898917a1003e5e48bcd175e003c5e54179810a002c210842901060e343e6863310f902160058083010a255c1a080b900160de4041808512ae0d041b9817905aa15d42d887770c9a04cc1c681b109ae4d4485482790bfe17cc23185018fce2072231c2450b2e0fbc1e183bf0f321f0423182af0d564d1a231c6b304ea0674142841316ce2d9420b847f12b906c600581b10c110d0674b813312890bee2ff860885ef38d41a08e7282f3002c1bc80850106255c2ba85b102f2193216ac72b0a220a561c6833682f304cc19685bc810b002c1bc8083066220ac113837300260524111804d005e15d42ef85b10eee069c299872308d23ad404281790cda02e430485ff0be61e0433d86dd0a0203540f580d71ce638747048e851cae39fc0fe829483d73f747b3823120ad035e22f80d71fc63dbc118905c82f3002c1bc85810ae90216005833106f215d42d88373034e020c4158223044e00f42e6405987a60164242400b8f5a002a03bc4e509ce2a32005c08500ee0ce400580dd8a5a1b12005c077067214bc03b889b03d6))) (q (ReplayFast.packedGroup 6 0x1b628680619462157a02bd10724b500f6534803180ae0fa4018803d0b6a1ddc098813880af018402b808300b20b9c02b88f100610186018892b00af00c4041837300b200f42da931109ba04c42b0805700c201d403680b107ca1f543bb809f0656163c48b82ad0a9e11c4072409f81721584098833704c20d444058e91013e3a02058c06d00c202e4018803d0b6a4c4402c856100ae04c426e819b032a027c2158401080e02c419592bc81630dcc03f80310262016419b87251d2219141228d7304c101b6036806125c200c2036c03100da02a635588a080db19b41b9807501720184018803d0b6a4c4402c856100ae04c420a808321ea4a3c19b807f0152066c07281c903be0f940f2828f04c225543488351222e0ae4063828508fe02c40ec807700da3a147318e7f1c1203a41ec40b188ce2d8a054c7290e4a143498893e5000e048c05d87e1240501d6018803d2622016409884dd01060c6c2bf87490b1d0186018803d0b6a4c4402c85610262020c21790230d8a01848e3891c80c34a3c1c5883080af04c402c84fd10aa10bc81186c5251e4cd48fa9203033602c48da403d8062016401ac50d1f0100c601a80310106016417380350a5e094c0184035806220dc01880350106016401e832b044e088403080570aa6152417c862f09b6114c75982f680af00d41f1803114f200f4110921d0772016475f805901060cac113833100ae1ddc31780d880af1dd431a87270e4212bc3dd855e807b00c40418e97007718e430a8613071900c601a803d0a561ddc01882a921e900c601a8059007a158429582bd0eee0dcc1f484dd0fde14bc1f182e306f215fc05c803106060aac14f86ab07f6015c2aa87a721de00ec172815502fd00c61b98379007a14bc2bf80b9006a01641f484dd0fde0f8c171891926a600c42aa807500ae0fea03ac035007a14bc1f18059006215542bf84dd26a624641b983e90fde14ac1bc86c500ae01d2018c03d0a5e15fc26e803526a624641b9837901720cdc39280590ac214ac15e83e90fde4c441f182e300620fec02b80a7a58e1e12018c9190a5e0cdc392857f0a560f8c1f4837907a61b1401887a721de00ec172817f02aa01d650589fb141e27e446e8a1280773adc3f88e088063143429a86451fce3a7c0cf8057014e00ec018810305c900ee7318e1d1ce63a647048e49007601d2053cfa51f3638d47998f891db200ec06f810480af02a407f8e6301e20a2c73f403d80b200d41f18179006a015c01e83030552238a01ec03501fa020c02c891d0079015e01a83e300b2015c181843909f9015e01a80fd010600f40538f530dee12d40c593630a5a015c19b42f78df6489a173c32b0c620362082c10524410af67a984fc84a7020c01b41ab8bca2f520d2c133100d05fe833846120b904f6870824f215903fe7c293fa81e33a6471a8e1d1c12395c17b813c81b341c495e88cc806b01642b0803481533b141738ed880df06ac03740618c1e094a01ac17f00b201841f287ff238a46d406c80350c9603c201ac0d9006a01843ff91c5236a0f940bf8059015248a4078c6e50155036601a8061238a46d41f2805906561d3410c80d911a205e206cd1c507ca08648da80a9a1ea05e2030c0590a1a00d419580f1064e00d40788225044e02a40d284fd01fe05fc1b980590656086475a850d0662020c1bc83d3024214cc3ba85a326d218d41f7889f092a180c39083ab23a604041b2834d13a63b0c30485d915561e040ed8dd90d6a036403041a586e600d402c832b01e2089411380a904323ad4110850d02fe0cc4041837907a61ab432589370e2a45b437e83ef26d20a3c95885a301aa1dfc35a83ab113e4d041df907102023b0c301863100c301845558b1915b20fe4576406197520df47ac81db1bb200e40d2922102aa3a147558e7f1ce63ac415e81fd00c10df64228abb13d24b52078c17f006a0cc4195805906fa103410e822301e210ac20392bc81e31434299877507de03c417f85530a920be431040f1a2da1c0c37e80f11f7e0aca206c50d25fa43d433f91450eea0fbc945840d05fe154c2a491b70c41103637e93410efe1d24322437d80b200d419580830e9a0df401a8331065601642868f3101061034076c4fd01da02e2206c8b30a650f564688532835706ac4e8814f07a90df698884b684a740ec129802c82ff00d419580590a1a05fc30890708207040c3d241ab82a206ac1be43d59c2638621dbcec110863d8a1becf3f08be3d020d5c15502a63ca422f8f2a82ff0dcc01a8059065606c4286833101060f4c1db87210c3a05fc11186ab11a2067435e812103560bfc2aa8453023602fc06791c5030242f471f41ab8d56110c8b687030d02257a0bfc61d040a1c8475a92fd21ea3fe4114802f009a072c27e82ff0aaa153422980cf238a05fc4ba80b903560df47ac81db1bb2053c08180d924410df61da837d13f10ede02c8035065648ca17fc4fd0b9906c630b8f30818f185c0638e0b0d1d00d601a81158ac20162076c34d0c1100d60418373022a0cdc2bf872b063e0c7401b80b9006a0f943ff91c5132e1f5476481b104c20edc20a80ed0a5612e43628275027e12e417f43b78a661dd438142618b2e0ed475b914f22263de47f6924f21ad00d608a8083006e00d20ecceb7214a094488940378c7e098201ac115066e) (q (ReplayFast.packedGroup 6 0x1cd481c44978dae1d1c08593a50f05119e7ea8fdf0e6a314a230c50f0b5a04c42f4445f809e0c9a22ec5ad0ac619a220ccabf00a61174604911b08c2106441e84970eca079c4b28fd488bb2afc029872f08ce1d5422e88bf2272117c43d44678e6a26ec23340798f3201e49a8936e88bb12dc20b898d053211741fb44b79faa12d63b1876515e10e3e3648749279a0e3a256c6c9071f0e3c3c0449b862e181480e445d875a35ea00fc01f08ba126c34f8ce51b16316c64b449b97e630b462d8be2892f29546548ce519ae38ec5f944678e161cd439c92fb1935118e6878d1d1a3e1d8c1de40af815e0e6a01bca8914f60a1c541401f803e00da230d10f1a3e302468a8c5f230613a4283445f8ec62c0a22ec45d0d3e1a8c68f445d980a1a6c600444597f628fc21d8c2088732a5c64c8ce7087635c2206cb0f080f07445a043f989ca12b2172c2e51c39083e0b3820f07cd0fc63988a8a87cf45241ec937e8653067414442d592ae04cc16a832883bb0774569400d801a1d9c3828fd487b3033413b8f728773349c9428c06876f43a44dd433f9b520bb419f43a993ae193200dc3b7003605440d742f7883a0e320ecc5b10d7906460ec8aa0805f00bc623869b187903fe07f81911c390af617b82bc873b235c13c86fa803f007c34d8a38872b10a4649438b80fe4eac3e0437d99ce097461e437985f246fc9714327864e03921b2c6671f250c9e05280bb24050bde1d383a9195d0b9e53383a514b50b3e09d8974857b2fec1d28c0685731c8c3908412856f1cac36d42959a520e94678428b8d3a1a846ce4261891a104a129ce2f0561073639081cc8463436c964402789ce009a0f2c5ab2139077e6e681d483bb0ea458741d9994604ec6bc41d58e6241e2083c1071401073635386cd0d0d06de03f92b90739067e80a88cb1b3d064e4a9895b072a17542d0418b891a17f2082c9c102fe1d5408288bf0ed61d8c3b28ddb199905fe0a7809e82f31d8c3b28cd482ab1d8c3b28ccc829f1d8c3b28cd28273368c96e8d9c820b1d547ea88bf1102041208ac9d71b4e11f2082cb1f119627ca07bc61d0d1d03a667183a71871018681c87ab15310166749904f02a63f42029c69d0d421a9461d4037803e28f2017c69f0d46367200fc69f0d462a5200bc7290e4a1b743c084cd0d1d005602c8561003e0164074837325ce02044c588ab017a02ec07980f501ee0cdc00a8013002e09040a2872b0e4a1ca401783ef017e0b3c2298060805f03a400f92e7131615fc04080bd104a03d419b872b0e4a00c40418037005d00c615782b70d563e8a017c373003e4b9c4c5857f0172020405d8337104a03d407988ab0026064c39487250e56051400a80bd048200bc00b80f701aa02fc9b5805904ea0a141f7810508a6157c090877f0ca6125c02980f1006201dc08a8139049640bc0a78f4a827340dc0a78f4e822b3c1c24d9110820b198c3bf8975154603c40818115049640bc7a58105214d045681b8f4f21b204162f082308207411488a85e1159103c688990d704964292074c7ad003d00c67ee845d1fc5007e02c8561003e00c402c80e90206028c078410390de29ba078c01f1e6e00c400f80e901e201a62e3821d044601a2078c031003e02e427e85b502624f9c3a940e981d2007c01880a281d3007c0188c6a81b31aac1f3401f822a007a058d07715f900f606b8fd4803f016400f909f13b2226c018803d06321d4417c850d025646dc769865f0aaa434201ec03d09fa007c44d805913b201d409580b912521bba04fd401162a3f5203ac52f0c11014e27e83b521ee45a48b7866f156d007e01e84fd0062014c00f833926960cd4146831f01be02e403a806d0fed01d6018801f2696014c1468339007a0cd418f80df00ea02e200fc03d003e00c402c81330256027c0328de7095e02c41978963068102c60328de701b20cca04fc03d00a600c427e809f06360c74197828d01720e3405884010fed027e01e801f026604ac029803100b20ccc04f80e9043a4d6c76940e9a44e19fc229409f807a015e29782fe80a700c400f803d00ae0ce419a831f1d22014c0eb8de701bd014e19a84fd01721fdc02981d51d01015e018801f00b200f427e81330256015c19788070432075438e4057826638a401884fd00b20ccc18e8057013e0e34215809303b9015e199813300b21d3446c80651bce015c4a9407589fa1d4a02bc8fb063e495c14a401f8062007c8e283f0803f00f427e803100b201d419c8335063a015c1128223003e02e435c809f1d6a45c4063c3b52279015e0188335063e0ce441680c701be19fc229805681bf227c9b4877526b9031e0188335063e0ce402c84fd1d22113c036889f0e3901d6018801f00ea0cbc18e812b007a13f4018838d016210041a0871c816304ac297834105fd027e2278e9080eb00f40188059066601d4112821d003e0e34297935b05fd007e05b80c1003d01d6018833302560164286882d0e9220ba02bd0f505fd00f601e830309c2015a036c0531d01015e01e830700b20c0c416891c807b00c41f583f1036e01640f780b70a1a00f444d89d9213e0c643a8899f236e04ac29686bb095e067431090230cfd00f60188059007a14ac29789372046451419c403d80b200c41f5803d072a0fc40db87ff1caa1d2402b91c5236a073403691a703b9) (ReplayFast.packedGroup 6 0x401a07ec6c903961bec9a7879501fa201426d427584ea18de0388b0f09f72b4c55d82e90c6d09d635386c9095a1c843fa868709f64c7426689210bba00ac06682748c6f2bf4574863716a500be587914d005e05e455f8b490e621dcc3d08b4f15762bf41628ae886bf2cdc5a9835f1655001600283348cf74bf449c459b824215b487a40cf85d62042002c59b000a033c19b466f919e23541e185e08c4b2a845158a9b149e2a3c2fbc6b70c1612422f0c7ff07dd04fe18683ee819f0dec00a85ad0a1e0484147865f082a108c23592fd1ff24b2439985e10d8a3cf409f80cf02f91786348837b002a15b475a82130d6619e42f0911d0162084c57e87650cf517863aa88bf110218b458f911b0c4a1d946fa8dd71bfe1924670459b802202dc0608de9051a07b4435837b1c2223ba0e6c67f0426073406b458996a2219c5a3411b8d4a1a746234005866a0dec00a8337042615b4002811b0b12035e86183b701ae2b4c5098b4916822aec5a9859b10fe40522cdc8130b3632246c28cd51ac20c5c39e93c28b37225442b8dc118b24a2466440d7a1863b0c4e080d714c1162611082270b1621dc2cd80de8237001419a837b188600542b683370426046c1db8105076e3b0c00a80b1099e123e5a4860703a9046e19a837b000a127400a856d066e0004247811a893b39ac70785e08237088411388770236037a247c1811eda060e06680cf078a26f20bfcec31382027c4e08ec314c220044f986b70cdd001619b833506f600542b68589000a17dc2564005866e0cd41bd90c9002a15b42c48eb5042605fc97e81830d461dd41098053076e4bf40c1867f21923ad408280b102f22d5434984150d2a0014204939d091e11f405f92e8800b19b434580050d6a127234ac1791ad2360428586948d47014c35183b7a23a0edc88d46a380a619b408280b102f22d5434984150a66142439383af0d1e001435a8695093b13a424e8dad1e291a661f291af0f091a566488d9119be363439e8317130d1a4e0bc80b100a619ee8dd8b48820b014c08246679b16363c75c8c3282ff0cdc19a837b002a15b42c489590002184402089050b461cb423f86b50ef61ccc0bf80b102f22b4c5aa86a50cce0fbc1718b410dda229c430887b0e0e2cac8bb8bbd191212446c2466796aa07245a0847588ea392a0bfc755117e218433381c907de0b8c33d881102fd19ee34e86a5183e30a48bb8c328ccf199c0bf866f8eaa23143ce88110dd619a417584e9159119a64228a610ec61d945c246678d3a1a9460f8c290f3630ca2c4d1f9119d000611082270002108c2ba41cd895a073439085888cbf4d7433f465386f602e497384511d2643d480043cb87963dea22fc0e508be4a3a328c581161d16767ec87470b39193e79081210a5215d2322c7471ec24e94331463f892e170231ec8e5067916762e285ab0b3a4fcc9d0463b992e2a5409d8d6e8c673c0c34a90188bc7178c6b445d986363a2c9bf80cf0b8626f20cfc7a10e3d04e60cf81388a6b18cc6904501993e296a022d133225201145fe4445888a301a279cabf0a0222e427988130bb10af655f8a13057a14d431e459b8e4206fc0de811a873f4e1c372439787420e5c1cd40778d9201dc91a40798b8a16ac03c859b0e460e7a319cce7075a32621bec37d1b3517f63b18765194d179634686870dbe233a1dcc641139e17f21cfc5ab0b8a0e7a1b5c74b06d612fc3c241f9942647648ac8abf1d860ee420381f90e6217fa1cfc5e5073d174e33a80990a39154e83e85d28a3314342b193f08a0f146462542bd857a46842838ed482eb17140ba872b0e4a154a315c62b10a218146cf4397872e1dec347457995422a6c53f8a87151e2a7c28585b90af106be2ef81ae8c4721f4090460187361fcc7de45ff880e2cac5a09065166d11165f38445186917de39087f48bd32ba45958afd08762d022f2c5f516e517860a58787019a264a2efc6931ae117665748b2b27ba2bf20eed4150baa07745aa45d583e21cc46048dca8b9b249425741f99b0635c46cd81f91b19171e3b2876119dd0ee61dc8d28896747646228ef5096630d21dccd210772348a19fc407067d16868c992150f0510e621c8d208b030e9457e42118cfa084229ac5350a01154e4818f4485ab15fc18d826305a914064138ad283bb07743b18b3683bb44740ee887b0a0221645338c631a16344c9448d1a8a0344743b9887b107a21644538501147e2f9c6158c21251230d2280c50122f5153e6c68d831ae22a5c4318c988a9b33c45508d29194635e421d8d9287eb09d43dc83f48a6b14d428345498f721fb43c14535880e13ca283c773234220f46d48bfb075a2f9a280ce17080e36a221cc4391b1906fe3278650837b06040de81bf0f0913ee3dc82d907a200ac7f844f394b60eb4527404b981e012c93b407798921e0202dc07700b5139e20b92d489cb0e5491944dda23640e44e244b7a5aa253c4e284b71375098628d8260839b1a9c36481cd095a1bfc39093530fe9136e2ee931c839b12b49ce81cc8317062c1c644c3833a00b44e786870d1a1b7c13a41d183a22b22232c98d06ce105c232875a82ab130c0aa8fd50e6e1cd46b544d9a0f6446a268c1f109863192194cf21065113160aa92d48987130c386870b0e6a1b440ea44c38eaa377445f888111fe1b6446586d0896f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c947fc85ad03160ea2082c10500be430c4e080dd02a61d5445e8857034e1784168417f9eea03d40fb410581ba00142b5805f00a61b0408284c5042e1d6c45e885705a10376063800c813f0c7c392872b067226dc33f938d0fb1003604f8419013e017c002872b0e4a260c18f87290ad60374118809306f6003418587251ff207dc55d400d86f62704185831d0e4a3fe40c581f70242275c00640dd813e00142b5805f03b9027e02f809f00e22d245878abb15a609d41748217052e2bf204fc00500be0c74392872b0ad60fd4185837b01ba2b4c04f832f10920a1208dc56d017103761bd805f000a15ac029830b063a25bc39283f50e56260c04f832f109207dc14284170cd1027e2d885330672197c041c0550b0d017e02f809f02fe0014041816b002a29745a9811b1575017e0418005002a05ac52e831f063a107c06e832f02fe027c621812100bd05fe002808302d60c7c00a831d083e29e206ec005063e020c00a831d02d6107c3948638813f031c041c005013e020c0bf807101ba1ab418f87290e4a0a3c2c58941217e227c1ca82b711f21ed43c0417f800a1ca43548083063e0c742f289170c6903760388abb023609d204fc005063e020c197809f00e2250444f85b126b9020e002831f00f201c44a08395068101e671c83952769001604180dd066600540b5800500a205fc09582990cfe01e43378229040a1fd432081cc8237046c35c417f800a020c06e833302fe01e43ac80150f160af433f8c850a2d0af606e807901061d643c58005066605fc337812b098e01440b58015044212bc2118877105e0af42e58461081211f20bfc4591c35017e02f877102fd0af635489050ef60fac48483ec85330884349426f8d46349a0e8c69d0eaa22f440986a50531037603c80dd080506860f88f5b010a3e3a06ec005010601e406e81a10d0e3c842d6813302562afc03889c10d921a9c35f818b033a1fd42ba867b0b6e175c13784f10dfe0b8c15e81d1221e3f543b28dcf16fe32a410b8be883a3270455f8755117e2324440883d07c23d6c60492d11d7207444fd42bd8eda0af43508d1518124a6468242bd957e1d54464883d07c21a8460441a186160af4219854d088a068455d443386162afc0298433221e0ccc10984d0886737b496a90ff256a500215ec30b086601c42e391730a9a1114587911d057a0bb46ef44339e42062c1108e9c84eb01c45a940dd81ba01e413a441980e2100e58785e91425037603c80dd03bb10640ee40dd800a14b4041843301b901e60638079080619fc2b686528807020c1994079818e01e214ccc0517f230fc1628be480f3020c002809f00f21ab42368071161e2aec56990bf16a60ba420193570532097457e42998532438a201d0fd0533121c59b407981ba15b403c40dd861601c42e391d9161e2d5455d82f11bbe2cdc2d384f2813f1aa43d44083800a027c34a837b0206020c06e847b0806430c42483311cf61184320847f005609ec55d837d15a6085c5a986070532097433b88991106405214ccceb18b2296c14c8cc886fb365c6b88c99152e0df4119813b1f4d100e1bd801501ba11ec4e090c3066216b4230864108fe10242018755117e22f44638897102621e407884a50bc2203433385cf0ee22fd473086b50bce19f47a987908cfb1c041eb847c8bcf07241f2918b0bcd199e51b8c2f18322f8441c8bf08bc31d5445f8881042e3ae480a8b4a894b430c58f911b04b24b52078c755117e225c861884510762a8c07884a50b9f16a47ea44a59786173c5c3447b8d4e0a3a06ec47b01ba035e5698b491576085c06b4153a186054a23dc9c10a5a1ddc362869101ae1d5445e885702a6069c16ec21705a32b244fd8ac7157a091e9448ac484230f948e291af0f0d069e7618b1f01e1054e3aa88bf112e3b0c4228aa301e2054c8a08fd482a72f0c5c38dc1176903c688d92d48107027c002869506f60cc4081808301e2255c0998461051e1acc0c5819d0421040e168824705ba1782078c0050266027c34a837b0662255c42480831cf614bc29685230eee1acc0ce872d01e22aec5aa8ad305d6040c1eb847b050a444c882867d0191040e55d86cd14262d2410b80f7a05e3e940a98e6281e3014c424837b06621d6c45f88810d8203dc22c83d708f621ac94d83ef017e17740d380f1098a041410b810304963be425290c6820b014c1db8104898b014c58f911b098903de3998053002a1b3436882e3244e369c168847d08123214015935301ee1ad43bc88111dfe199a368c3ef034e165a366c3e90ffe091c2cb46c19f2219a2267d08520de093c72e41838f32266c0c1409f800a0cc41bd80150d2a29c421193b51886027c26786b91575124635b84908d732d545a7860b0d6e1a8c5f3849118691a8e17586b70dda229c4548897111e41545dc8c58813f270404f8b1513e62fd442287550d6e231406788910f3a2ee445184e917c1027e04f805f08c211fc3ad88bf112e1a8c96a9401138a252489746a38eca1d8440688a5255e336a14cc13b046624fa02fcec300bd027e4e0872f1076017c230847f0eb622fc44b887b013e27144a48ab480bf4b544c684170532271402f89ba8d2b0dec063c56d0029003655d869509fa031c00646958d3a2ae2349c4af14a11a1e356828e89b701c46318d231a522ee46934437886e) (ReplayFast.packedGroup 6 0x28bc564928917dd05fe6cc81a682a71acc147414b954a0014081810500e200540b581231b32211441d8f911fbd048e2138423250249943ba8001044215a2082c00502061d1c00bc6170dae3a5400b8105002a1e043c183c50246177409cc44b099a12f4829412382a60a22082c63f0009040e02f8079818e01c202fc6170dae042c0638644802f1aa42768525250202d2004c60b09424f62002c05f000a002c00480170d5e01e41468303013e2d2435a8abb15d22d4c0918b4e80f3001400b90230b5a002400581cd1691005e02f8009000a002c03c801707a6040c24e8abb01ce2ba42428b4f0c0a08cc7da85e309220642073cd9b1b3a36346cb85f71931005e0058017020a2ba407386510b8e2bf488e87310c6621ec4588815106a223444184db069204e2073c0e719cd04165e38b7d171e2ecc5cd843b145501e606380050016002402f807915d20dec07a80f1218103d61228eb50fc503c61198b4e81cf366c6ce8d97193214d4275407997aa2f4c5e78bd70c0e1adc29e811a80130014005805f00e2270414680c70206039c357939b06064ccc078809f0d6a03d4082807902962b9408b800882971d544628891022e4f445a541238c0e0bcc42d407993822b8418b8755117a204c03c410595661d544628117156d03d657a8aa715aa03d48c188c5117a045c42b8cd1198a4a2452c409f8d5e00541c4809f09f210c42f8878681eb332c66d8a5319b20b6c66040f19cd6052c0da843081cf001402f80710016031c4e08e5301e204140739401138e27148c188c511222ee489740e79382394c07880e70eaa22fc4628ae515ce2b8c44088970f3a1962073c9c100e2394c07380f1020a040c24e805d051a0f4c18b8755117e231445e88c7110222443ce881310f203d42d6817f024608c45a68b270ce63d34601923a82ff2cec3aa88c50f3a224445f889711021cbc3028233201a4ecc7678fb50a6e35942518d6681eb01c424e810307a603d2082c755118a1e7445f8897156e2ad44968ab881eb01744e0817f020903c64e08755118a22445a28ae115662d0c5dc8b4681cf01c424e8e5302060a344e08af501ea1dd40738ad5154e03c43aa88bf118a231c440889110f238f457b81238a1e18141c3900d12e22e4420a86b512ae19342f392c90306190419687c121a6273c2eb877d074503d6038849d02060a3c073c123020900766668ce519c60074670400b924a075c073822500160dec652409f813e005206bc2251d3901e65a18b252786282a02fc0050d561ea402f828f053203d418f800500f2052439587251306005414686ab051e035c02e87770b460f4c3d489c1020a048c13d817f83ba1d5446288bd118e1e74409885710f2079a091c9c104ea1d5445e88570229041656f8a0924f20e0459140f199b2330452980dd84660e0203cc0f5063a001435580791e42062c311407981ea0c54002805f00f205e457e8b49033e2ba203cc00500be1aac3d4866d04fe01e406e810501e2048c0bf40f1938203c455242b783e23d6c7fb410582fe048c55340dd81ba041456f40dd938203745ba40f5800a1aac147800500be1aac3d480f5053305e400b8b4915fa2d045748731166e0c5c5958b4f1426142c30288412511073657e8ae902f20c5c0cfcb3715762c3c5958b4f0a16067c16240f5800a017c35587a900f203d41e98015051a1ddc06b81cd05272b7c13dcadd15ce086c56d4275989e315c626821b89d2086a0e6c5a313821ea40e681dd0eaa231445e88c70f3a204c42b8879022a0c5c7d681e783ce08c49448b29164e48ec9ec8c030ce508c650888ed0581079e18b8a0716624f0c5904115822a2bc20eec755117a215c55781d393f24a2455641cd93821d5445f88bd1102204c0e68317141249e49e08b22839b3374109852d066d03d635587a904fe03d456f817f870a2b743b185a5281a298207ac9c10cda03d4091c9c1020a1d5445f872f02461d9418b817f0b4a07345808b090a16407a0e6c765074a1e4a0bfcb03182a2cc2091c10515e227043aa88bd10ae0456577928913fd04164e0872f0eaa22fc45e881315e6041408a8d171a0618145c54115858a2cea082cd0d058a35f207ac0dd154e03c655785a50eca1d5445e88c9102620f455483a5075a279c0f3849f07b64bec0fe81d324d503763978bb5170e2eb45e091ff0ec6142c24d4079800a017c35587a900f22b8206bc2bb0d92027e1e183c509e20e2203cc75b117a215c59c8b2f164a4a24505405f81ce0894005837b00f20cca00bc01719021cec64e40178e7a1cfc6ba400d99d608cc62c4005800a0c7400b81cd04f6017c078800d02d60054395872513060c7c7fc85ad051e275c0a4864d25921acc19688490c8212244a98193078a0c1c47380f31cb62db40428292802f03c406e801700be035a00bc00d000a0c7439283f5002e017c2b580f101ba05ac00a872b130603d44ad878b013e0cbc0bf8aba81eb0374002856b01e200345aa805f169200540b589d7063a1c941fa80170e521cac196832b0a661dd455d8ad302461a24175821708121b7c845830d01ea0452078c0dd000a1cac392898300be00344e08105039a05ac00a831f0e4a1cac7fc85ad051e275c32692c90d660cb4320847f0912254c4ad83c5060e239c22c8e5b01e10736006816b002a017c0028153863a)) (q (ReplayFast.packedGroup 6 0x4e0a005c00b000a005e2b180148017002c00b8005016201c45aa400b81ae2c3c002801701ae002c2b080b1003e1cc45a4401f8ca2171c34e8abb05e2447443d88a70de2158c013400b8016035c08189b5003e005c307800509ca4e5c5cd810505d6301a081c10301ae007c00b860f000a002c08a822522562494272411585e20416185911d26da171c30786511e620c7422681048207035c55d401f802e183c00287490dae125c276801f0cd5035e00b800500e202c630b86d7092e3f5a00fc44f0dae277200bc01716aa005c5878017003e001405880d701b3089410f40d785e2158422e911d0d3a19445a08179169213a432340b19576005e058801700e2001406b8b0d22fe1584a00810301b2326c64b87350f25036639c8fdf0eaa37c406c410388ba053a06cd405058a1a846ca40b19572005e00b80b1001601c400f800501ae1a7488780710d561d24286845d130617f406c89a3160a0e14274873925762c2417190e90426393425840d98d3a1cbc45888c1230647fc63040d781ae007a00bc0b1001600143a4850d08ba260c06c869d02060e14a018017189d040e17887392576040c7ef83a509d22bca081c7630eca375c1198cce81632aa4017800b1f2202c45bc81a916dd02c634e802f0e723f543b28aa6805f0e94553401f803e01c45aa801f00e245cc55d802f1a4609bc603402f803e01c427d401f8016007c002845d009200ba00fc00b003e1cbc55f94010162040c458876515f5040e46091ff169902c600f8ab901621a945f240b18e72074200fc00508ba02c4005830b157e12d400f92d522720dec9de401f8016001434d8049003d03664dd83f71c8230541b340b180160dec2b340498c2238e42728a78802f1d8c233400b8ac200160028017001627b440c86cf038a00cc1e88e0d013d00ce35780bd05fa0b6438c400b820603640198017000a002c05885ad022a160432880490eee084c1548abb090a0e2c5a48afd16562ba450983170e7e04ec08d9015039221fc1f788130ead045601980170016001405886330b8e040c06c811507a60124109911d091e121208dd01510fe221c40987d30696056c1278fc2822b00cc06c911d000a1d1c00b803301b2040c05881151e4216b42878b5325ba2a04109841512ae0484964813308fe0dec2ba88e51b7a0ccc35a88fb08920d843c14115801610e2081c0d90066005c00280b10206160408a41038066001400b80b101b2040a08ac48516aa2cdc2438b4123be2caa081c00b16921cc43198179229a22e442f8b3716822cac2dc835e81b3001406c850f0cea08b206cc03301b2031c32840d98066005c081800500f2002c9b680d91691040e2d38b3681b3001400b80790016171c39888b111062d4c3038969023501e63a386170d561b5c085816108da3d842c883768067005c002800b00f202c403880330092084c06c89c70e72137206cc0b10066084c79085ad0a1e394c03c8589042602c43a380d902062b9445a8ada8207084c39c918f113a180c20a872d065e1af206ccaf516722b845928a0b09d21ce418b813b23ae1ff46fb4049851e3c8428787470c9e0ee4320832d01b20c040c94033816201c472980790e5e01242d189c722362ccc72087392306181c43688bf231e4ecc20a82130a1208bc4ab8777002a1d1c35e813311ca0cf419688fb01b2254c2248413060200cc2494049809229cc3aa88bd10ae0a4c59f8a11166a4a24594404982061d1c09182932306012446288c70f3a21e44808b2280931cdc3aa88c710f222f442b8813118a1e7403883d30e8e012408a83171f5a08c49e983ab11c248ea024c7370eaa22f442b8813118a1e740248b2d0276142c2a085b713c64e8435a83ab0dda4f4c1a28cdb049640e2091cb39165e086c592410395622ab455c821b155d02c630b86ab0dae1a2488b85c080f31ea4355807880bf1b5c30b8138807b2afc25a92d4802f001400b89ed10321b3c73e81c5007a00541e18208807b00f400b8005103239f43d189ed038a1d1c9d283d101a20b4c02f85dd1ff20dec70781f70341017e00b80050e8e27b42d88819038a0f4416980d1017a4e9473e87a30d9e00f41bd856d1356020455d8e5b0cfe4bf48db883310a600b200bc03d002e171c058800522e6040c02f83d3002a05ac09181531692453455d8ad3090a181c10b81d4820b13f4013930e8207031c02fc0050e8e005c01e85a115760c2c1bd8b5521fe017c1758bfa80bf2d5487f82f1180e349c1758f24802f00143a3805f002d00f60028747020a01c400a816b007a206436783c5078613c438083e3115e1aec225859e807b0014081810500e200540b581230e8e052c0a981830d6a1e043c183ab078a1774225818b02fe1d5445e8857007905fe39b8ada807b05fc0cf803c83171ce403881830d6a05fc6cc816b0eaa22fc45e88811026215c01e8317068e08ac33586030e52186c30c8627071a4a8201ec17f1b32390476182dd0079060e0bf81830316067c39b8c7714e631d45ee8c7d2372169412e89ca833f1d5445f819f157a43c4599419f82222af20c5cc57050631520c1c73902fe1d5445f88bd10ae060c39c818b033e169459990f1158d067e08889fb048e2b1a0c5c8970e721cbc0c58b330c0e43c473093b30af6308a0c5c1111591060e72087391d86366401e821715de) (q (ReplayFast.packedGroup 6 0x1ba2002d15324a9000e00280070b5e000c00688930012007400a4043843a088c195851c803b3cdc02f4009801201940024009803a00140038003001a224c00485af2046010c00a828d00bf04c435e8425083a07840164043a45a0dec036401d80060034003800501320074438859d0bde005200ec00701321714001800d000a007400a81e9130a13dc2778072803b0014003817524f50036002800700171aac7914009800a000c11288f08007001c002800300121744085805e8013000c0348007000a116c34a874702623fe43274003800a001c2d7800b002a1ddc0b584e30d2200240348077003a224c02f81450b5e04c42878121251e440420a89d7084a107423c846b02be10d41098eb5269a0df4315887f24e6105406e800d00862f9c650825d052e21a487b8e7f000643b2021c317046631046cf83a713d5007603b80690012002c00280070b5e1ddc0b58015003a1c4c3f085af008604c42878121220210544eb8425083a11e421a82131d6a02943b280dd015232445f38c99194632742d4834e81531d9405482331882365c6d083a70b5246f206ed0d71f6a3d3c73980e302a21f12054cd910bc612a2052ccf114b6316466f8cc909d204ec7f6407780d200240058005000e16bc3bb869102d600545be8b8f16da2f3c18b83a700ee2f5412e81310242105494789d702be10d41c88213103e220c3154077801200745e3800b000a001c2d78777002a1c4c3f08bd70086021427481310a1e44047f6401f8c4a2a7a004c005000e002c03b871300be27042718893028a01a42d787770d2205ac00a801d02622794090841513ae11e43aa8435117e231445e88c704263fe475a88811122204c43c862d04b2039c06e80a900122f8c0528c78801316a412c8a61162e03a400f80ff00121de42f340dd98a2295466180dd19c1039e5c48b65177e2ebc052c3a726c101de034800b000a001c2d787770d2205ac00a801d0d661f844e085af008604c428789e50242275c23c8755086a22fc45e88c704263ad4440881310f22e4403580770152036c3b280a481b7365464b863b095102962d480a48153044464540a59faa046c58b8b1b01fd01de6728cd7255e2fca035ca2300ee072407f4069800a002c0b5801d0229017e3a489cd0ba2154a00ec007000a171400581230029002e23b8004800f00140058105000e02a400e8e0300bd0076002800b003a041400380a501520a34034827f002a04c42da85631142380c35e8579082a275c212841d020610d40f080e704263ad4154811f005a11e43168f5903b6040444480390ff204943e387b3013601ac06d8254815300548d48157025a14bc49740a5800a02a4003c105001600140b5800680fb2e3c5b681ab17aa097487940438f7e43740a44007826216d408a804301ca001c05d92030b09001e052800700f9048e25381e9130a17bc27b84f509de01cc4e992930f0e1b7c186411b99ae4d24616401f986e0e9c670401d801600540028105003a007c08d8e0d10321b3c1e28137038613c4094870107c60cd208dc105000a002c091801d00bf007c3a380150262158c79b85b51142279402f86b30d7a14a479a811f033611ac34c86e10cc9017e3a386d702161e0c02f890682230c5c6b18d8727862a2200ec1050246002c00281310b6a228400e86af0dea010c072920301634954947807d809a16fa021d2fd12ad007600a89e511421a442da81310ac6270414683d300861aac35e841513ae10d41098eb505520a8c08f847903361d540e483e5117e231c4408879174e18b400e8077174a4cb41bf813d1cfd01de5e68e4b0161010e4e080430eaa22fc45e88c11102204c42b8077022201f43338be5185228f49448c1e82232fe46728ee919d101de5e68b8d16d604e4088404393821d5445f88c5117a231c4608881109e1e74409887900ee046c03e866702960ecc4b3804282970c5c7d685a900870d4c1608e4b0392066c0ca8043030a03fa03ec76513821cbc1d392d513760ecc1198eb9062e0d2c03e85a90276358a08dc76502724b541d3811b16cd04e62d488b680ef27043aa88c710f222f442b88bf110204e403b814b17e223ac5f6414ba55e335c10b8cdc827328645c34123800a048c3a380a2826f1d1c4f190810f0619840e289c28247002c002828d020a045208dc765077a0e9c5b18b5f04362d8208ac015026223c42da856300010416063800a82072f5c5e38bbd1766490c5ea40a391e2028c495832b0e35035e14a8da107e23672058cbbf21d22f0203bcbef255e332a034c6971351002e002837b0016380c22d406586f6116c0988f370b6a49ec03493e71d21002e1bd8065000a002c2c1806d88b604c44f285b500d24f9c27e87ad1295002e032837b000a002c2d992f50d6604c498c818f13ca0ab438b4065826e0012013c6a10d3a2f32005c00506f6116c26a818e800b002c002856100ca009c2e889ed08b9019600880b70182030c6f4893b1c1a07cc435807106f60f444da89a1131e0fcc48a4027801600143a4850d0ac2009c4f688190d9e176c3c7801706f60f442b180bd05a6110428687750d763cc4834831d00da113c3a24027800a005c002837b0016009c03886510c6e01945a487310d422bf459b8abb169e2ba458782c5102e23da019c20d04f9009e3a484ad00ee00cc991401f8786) (ReplayFast.packedGroup 6 0x7400f822506364c0c151829b0d8e0efc1f792f7009606e404f843f0da61f7c47a91d106de08dc35a83310eee0a84109826d0f7e057c12b939b13021ccc295805d0a9e006c0398a9e80bb1d544628891003600dc08b8a2715ca4f4454c404b86364c0c133826d03721ea414791c5042226043a386e4803f00740018009077e15fc00f843102c612e200fc009000600742bf802b031a04748e0831b260609ac133826d23a21efc1df801504c60bdc14785ad010a0a7c152897f05920fbc2db859502ca1ccc0e484590d9a3e4400f82be80570c6c981826704da0efc8e8937f1702176200ec00300120c6c8e89303003a080401580510662390c91283bb0d520a3c0c3402b8056000c18d8009260600741df9267008a01ec42380bb04024744025822920fe2642025c00300120c6c981801d0056499c00a842314f1011606380088057000c00483bf07de000c004801d005647140dc831b23a24c0c13180450bba163483f80011c8501160018009003a4bdc01583bf06364c0c10087ff04ee01ec0dc81ef01f6072486491d10f7e057c8fb8787201e02bc39986b508e21ddc2d1852b008a006c5508475151d01163ad88c5117a231c3ce885710f20114025805d00c2029451b8c1b146501865468c1b14f9017602e8061183617b42748c1e80c32f842b98c1880bb029402e8c1b1651017664785731acd012e0258a85014a28d2025c04b2476357c2b98c868097320c2b98d5c808b02640228ab103a62a92022d23b176900ae1df831b0bf617d43bb80af05dd00760018009003a0efc2bf826301160f2c2d6802b115e4eb4535402b800615fc2978009003a01b40458593077e0c6c00a856d00f61b9c424811d170647443df9303222e095c1f781c9238a1ffc22c808f01f609dc06a8fc9005608342388c850e6616dc3bc8045057e012c02e8217099e2d4c80a887f110e22543e9887904ca018454784990bd50186064910d1ddd01760d78a9680972f9c6108573147d011629d90c30eaa22fc46388810fa60114025805d1f42420c843908d211241ac16681ad0c92025a02ec05d01b6085c4fd404b8096133c064806101b7446c26f8a88819305741279073093241d2045c3bf063647449bf81870b860fbc3c3852d275901b65388014803b000c18d8009002a15fc2b683bf17064c0c00e806d0d660a3c8fc85d880db000c2bf831b001200548e8810d04c6108c1a0405d8096057412690b1216a126485b404b849609447368e69093239ba022cf9109be2ac200ec0030afe04cc18d8009002a15b442491d1021a04748e083bf17061efc981911707a6098c0ce827104e60b5474e802d05ee1ccc00e85ad091a09844bf842d08de11cc2db804507d201b40258abb00ba085c5f38c21059e28fa02eca970bbe25d2025c75b118a22f446388910f3a215c43c805d009501b685290990932428a02ec05300da01743b887690b9d017602e91d70116085c1188ac50a8a2af2045c4e901b501b60368217185e2f843028233181901b60298d8b151230b403692ac80973e4455891d7009601b60648290809713a4514404587de165c0e48f911576007e26f8bad16ea4f6c510401da6fe061c05d813e8013000c18d82630012007498081770b5e0bd41d0820322a6147428d8ee30d0a0ad200ec04b001216b4811804500da087400e807100060dec9a5808503e2413c206801e808b000c131804b00da088c004821d0a36007404585c50b5607942cc89170006098c2e281e5005a16ac28d8599091241f42b68ffb01720dec022405f8616165a025c00300120f2c045806d25fa053433f8c71003a01c418d907f1ff20dec721874707360f243be828f08e21acc79e80bf269e05bc43586010342284c7d58b0f080e456c02f401d81160024001831b003a150c355817b0096088c06e404b809615fa00ec0e700060024045806d25fa31c418d826320fe3fe44ed819d0b820e5c2458679081200741bd81f1227e430482789bf25a10076004808b0cfe166c198852f0ada007206ec0030636098c4ed819d07361a3447e877b06b9022e001831b04c60024036822501ba47540bd889f0f7e01c407180e70d5a022a073c28f0011022e112830b0b5a4d741988a13161e07c40d0808b080e40fa071c0dd00e201b41128003001231c423686ad061615b41bd87ad22e22aea06ec135001101de5e2809917762ec40af91950f350026004813100ed033ea048b0e8153220443086291b1a35c44018d8280d3102403440a58d3e033a04ccbbb17620a1c5e2401d817209240224009800601dc00e80090346021618d826317be04ac2de40778f3e000a007d1b1001d01966b88d831b1a16e4032407390e64052032cd711b3a360c1ff8d8c803b0024001831b003a059c032821500db155c0014065800601b42ab401d8012000c2bf800318e201b400e82010b820c6c032914880db000c63887470636183c110872d0b8245241ec845480d31f44345406587b2264202fcc4104662f9a00ec31b07423dcc4c8400d9bae378c1278daa8013000c1bd934b00120564001837b23820c6c9a581670402014472183e70d5a1b242768eeb23461bea004c00306f64d2c73d831b02ce03d48e0800904da0a6c03890ff1fa24304042819101e244d2004c00306f6470418d934b02ce08040288e4307ce1aa47dd4007a36e)))) (q (q (ReplayFast.packedGroup 6 0x104000800313b2012e55f804a8083042c2c886c28003003401f851f0a1e007400189d9000100f6321822f007a250201fc0030e96010400b8079007e0c642dd800d0e4e0d8c0318fd9003a084c4ec851f0a4215b481192e7274e017405c4041803a000c1b180410cfe1d2c006872700c6005c7ec8213003e276418c850f0a4215b499e92e7274e02e402e89ed0bea412403789f913fe27ec5078a0b07be280202ec2fb01fe281c2d3805c802f007400680030e960c6404b85750a22147c2908513002e088c10e86bd20460de48df80b70a0640ca00bc00d012e147c287801d00062764000801701072afc0414017800627640068727003e1fd400e80970a1e147c00b8001957e00044ca8643045e01ca04bc01d001a000c3a583190082025c10e82230a22148428981d90ada1ea41bc91bf016e4b9c05c92070c11025e04b800306c60074020874b001a1c9c03189d9063214842b6937725ce02e417d80ff13f228344ff8a0b13f628042608a0e812f003439380030e960c64144801d00820034393801f0fea000c1b1867f0e96018c4ec83af0d1e14842b687d125ce02e417d80ff07f628444fd82ed14010106498801f001a007400183190b761d2c1108041007e27641138877011f310c7618abf1282119496a40419c72241453c80410dba24cc6d2404b9b320c2c0f8808f223a2d245098b0f16aa1cc419f804a811f366401e8f91138a446c46e8416811707ec99380848107430c0418b4914261cc488e8ec30bfe2c3a041cec32186139c76190c3096e4b547c88217223501fe7618b9f00e74b544a04069897e0dc2025cc07080e12ca006c0030e960c64006920123f60d5403f402f817648ba006c0830aea007c00189d90e960c6400e91b7001a0484299877523f600bc5ef80690f9e012c371823b0d9e022c15991cf209611f2025c74b13c61e0c02583cf237e1772034c0030e9646dc2ba807306321cb400f89d900d247843108379010a009404582b3239e11f42be808e80d31874034808b0566473c23e939d2356023e3cb904a811708e44a8847c810b1d2c0538370805f000c00685330b461dd4090874b003a084c041807306321cb430189d9005e185c76190c3157e00f40ea8b48805f000c3a5867f157e084c18c872d0c06001c07e805302aa2d240bc81d4801b000c3a5801d236e084c041857500e60c64396860313b21054202852b10ba10941149023001a185c7798e53010a394c0f8802f0b8e2aec88e81d518123762017c4d91679003600189d9042601cc18c874b0e5a180c00f80070cda1aac00682e3005e1dbc042c65120f6268a017c1f1005e0a2c88e8b4903be46ec58787650a0100be0f8875b117e2324440883d0c5214e46048dcd07c24b5434e8d1e804f07c47ad9037207a3d549318f7c801b09fc0f8871901aa009c6ec800d181218a444288c50eb61944145911d03a9009e0f88f5b1f22009c6e69037207a411455d81fd101e00bc96a408380e6000c3a583191db61014041801c80ff07ec03dc65b264d01ce00183190e961cb430a87c300e64c9c9a181fa80e7000c4ec83190b762afc3a5872d0c221f0c039857508460cdc09085330c5e089c76185a3037a01ec36a926f25c64bb427c830900fe250432192d480ff185434981c1122501ee00191fb0e960c6439686110c2612542dd82270f86007c4ec8c4300f621ac05b80bd017e037c372804a80f70c2c76181f1157e4b5403e8b0f0af2101c6ec407380060c643a5872d003a18c476d4071850a285200fc003003e46441e3874b00e202b43c2407180060c6400f83c70e9647ec2698371061e196c3c1406580ca366a036d07b006d007e0018319066e08043a5801f04f901765f58a1314162ffc508401f80060c6400f83370402088c04888770122007c0018319066e088c3a5872d033a04041008269278e090c340829b039601b42d6805c80db000c8fd874b0632012a02ec00306321d2c3968603003e0cdc151829b042616ec8e6827f13b21ea40f8853310ba01747ac81db1bb200e446d806184b6049202ec027157641ec559404b8f0606f40f1401f80061d2c18c801f061e0f1c8c884cb06e21f24015c6171622065a00fc45700061d2c18c80090e4e007410088cf0f7203344d7401d8006276499040178baa2afc029801702f22c3c8a685ff1425005e029875b007a22fc7c889bb129e105c4408eb880131d2c396820d0a91000e0018131002d000e004874900060c6c00e85150ba247dc00f83a102f60c6c131837b00fe47049a5855f05f220ca00fc00300121d2400e85d123ee145400f826b0636098c1bd934b036e157c17c838c803b000c18d802b02d20072015c017003e05640018017003e09b4015837b00e2470414d80cf21fd005e001934b0012005c1bd40458ab2414a00fc0090e92000c18d8263003e05a41d0837b23824d2c0b3810d0a1e20ba00fc0090e92000c18d801f06f647441df9259073202aa00fc31b04c647049a580510402043c721872d105e18443d7401d82ce1e7a004c0030636098c004801526060efc00e92db235a01147ae826704d612ac485844700962604365831b23a2005400f841d0571012e97a829f25250116001831b001200741df91ad25b64c0c02289810e46005418d82630262045421a8343084a390a00fc865201d007600182630012) (q (ReplayFast.packedGroup 6 0x2b4c55d8a131682433c587400d8032002400080030e960c644cf82190a1a1584006926c803f01144cc401d8c2e1b5c7eb40198006226c00480010632267c0d8861b00322f7c4ab85bd011a3c9c00f40198006226c000856103e2002418c899f0c3606c40188d89003a0e3400c899d157e430c0394033811a0102018c0090002000c012c31904310026004800100061d2c18c899f0a1a082c03d93430f05002600080030e960c64004803d03760094198836906da0f040a1899f08ba14342b08031092605640f88205066201444178229109202dc986863110d645c47ad823e804b012401e80090002000c3a5850d026600cc01286af04a50096001889b000215840f8874b009200f428680330376117418c899f1f9600247cf86d5007e021c861802500a61a0c02b92c500b2012c509840d00fa23cc07b40599f22446c1db8217082d015e0018319001204ac04240538092000c0008319133e00fc01e90c30012212444d856103e21d2c2868033037611747e58057157e3b0c02940579426103403e9045206e092c8174053850a139a025d0c3157e2e9201fc00311362afc000856103e2012422e8ec3001204cc0958319133e12bc321803e8093000c000803d00120c643ed893b0632267c30f838c808f262c02b403d8006011c0048001007a158418c899f0a5e158c4c580ec808f002400080030e960c64023833106da152c0a18555105e15842b18048808f011c00080030632012c28384e106162afc004833b08ba14342b08563081e014c0f8898b00be3d6c55d82b71cae40f481b9045205e2aa407088d305860a04059882316c5012e004800100060c644cf8561025604cc2b184af238601264c5892909fa01d2023c0030012000402383190fb6267c2b0812b0266158c30f819d237e262c05c8453016e140c03a40478092000200bc02d008e0c8a004c00100060c644cf845d001247ec2dd8337008e005c81181bb133e08142b0850d0ac6022c29592e701720d341ab86090aba13fc3bf83050885005e00180010632267c3a58016808f1d2ca03814303020f3c1b84017866e16ec2b0856325ce234407640098002143422e80030632267c3a580091f3e0604a03801d002e19fc1c78006802f06ec2b0800313b2158c37780b7261a13fc32540098002158422e80030632267c00e8205001208a4006c04700aa158c0764009800215840018319133e1d2c31786310ac61c2427e81bd069a501c304892901bd0006001874b063200040048263061e0f1c8c8850509960dc411e838c801300040018009001a0cc402886d50e960c64095934506d600c46da81ff079e0ee44f68505237e17742d88c130f6d003600180090632003440c923d000600240068819079e498418c80010e9600c41dc8ec3026604ac44d801711ca02dc02c81ed157e430c01fc94100324b52006c00100061d2c00486d5001a090c2919200801b000c3a5800100120c64018812b0096016401f83b91136003404140598266408c35782530a4e08349a3404b8e9601a4847400d80060c643a58031077204cc095889b126e149c298872d1e0212bc55f800c807f000400183190e9600247c687a925c600fc2b6898a807f000c3a586ad0a5e15b405c81eb0c1100c6099812b1276009e353819d0aed007e048808d016e030c9ff4009803e000400481330256000c3a583190a460f7404680b70182030c4358147182207b4188803106620164477401f800204ac001874b0632148c00f8331279642e46da80cd00cd007e00180010256148c004852d1e22014c00f823907ae0aba00fc00306321d2c000812b02660024025852d0a5e15d42918f1100a6094c01f814705be0f3444d801f11be412c05f92ee803f000c004808706321d2c000812b007a012c29685231e22014c01f814705be0d541e683ab113607c41dc827f067600c42cb91971eb62aec0138aa701aa40f48229037003e0e9412f40538e960c641068dd1268e0b1c3c492c706e1012e0008009007a000c3d486ab063204ac1b1814705be0f34608874b0a5e148c2b690b90066262c9bb80b906621824854904b055d00f6099812b00061d2c18c85cd174224ba00fc7110bfa0d9c5cc92fb172d002600184e1000204cc095874b0632148c3968009003e185c72287c3007a16f2020c2850b2e250a01ecf210095007e004800306321d2c000852309c20c2c099812b003e49b401e402580460094310403d80a6212455f874b007a032c5ae83b9050a139c0fc403d80a61d2c3968abf033a0ca4117899500e5007e00184e100120c643a580010a461cb4099812b095e3c8401e400980060c643a580010a461cb429784e1061604cc095856d1316002430b8e450f8616f42d08d99090608a405c808d10360a144a1897712da4b044bc40098002148c001874b063204ac1b1814721721ea4198817d1e8a1cb429784e1061604cc424801f0d6600240ce82851235007e00184e10e96184404783408003000c00f9187000100fe3a580cd079e0b2200bc6cf0cc50036321807e80030034393800313b21d2c18c801d002e00fc2ba85110a1e147c2908513008200042dd8223043a1af48df808d012602dc06089950c1a140c4358063045e017496a801b1229017600d8bea800300343938017007e15d4287800100831b3c09b4001801a00fc287801f002e) (ReplayFast.packedGroup 6 0xce00a837b0eba006c01992e706564ddc2b782fe806700541bd856f0eba006c01981210afe00d201dcf5b076a419a01ac0b90d6200d43048081017a02ec1e8925c806b19c483687fa806700541bd856f0eba006c196937713160bfa018c03523fa2dd409d8bac804b00ec4fe401b802a0dec012801a805308e460e8080804b4f8c73a91ee803700541bd8033003600c453c803d0662497c87c8029004900f600a837b006229e4019801b0e8206fc01e85f30bf2432c49b84c9004900f674b822509ae1ac43a080150146048442a848124ba0eac01b8107007227f4501803b941a10dc50240399eb628840898a1a806f07c407f403596e204ec5c9403393164b9c9b58e96803700541bd86b10062182400a837b0e82028c00d83310075006e00a80d914f20dec3a081bf02423a5c92690c90036280a018c01506f61d041ca852f0e360cda015c0150ade0dea014c4c92195001e7888006804b0e7c865401f83664f1200cca21143e289450e841b109a504a00bc5ad0a1e08d43a740138022005a005c5b5002604bc0724009849a3d6a001c2d306210006001831900020024005801904c646448c38173003e3d7413585bc803f0f1c15383fc8033002c00180010032007c2d79023004a00840608dd30052051c6084025803e0064000813100060ec400480010e9647ec99080430446239430b8892803f00640008e03003e00640058009000600040128021018200a41b983c100621fa2014c091245a1dd41c14025803e000c0008319001200643a581310b6a028c5ef8519100d007e00c80011c06000479b8019003e087411182250426002c00183b1001200043a5831913c204c42da86bd0b7a21dc20a840508561cb40b684790c06185c911846b02be132c012866506aa1e242db802f03ea394c07f806d153e2a1c0938064804b006400f82250012000c18c874b0446087443b872d0c2e394c00081310b6a1af4202842b0c0611e42de816d02021054109800b076209fc35a86e10dc6196c06980d5013a3e640e488ad007204e4081807720f611d45df401d805e0c441584019800600043a58319003210d40518ff88033000c18c874b000204c42da843501464bf4002400b8012000c000874b06320d8c48f800b04c60f1c8c882e1230e20fc7b0832502e61b5c10383211eba16f2005c0030e960c64005801f044608742e9800b000200247ec8003123e0d8c79b870e8017002c00180010e96009400c40098006000418c8009078e46448c381731ba20212004c00902620002004c001003e0024005801d1c064bf200ec0010b6a002c0018001003e00243a59023005500260008131000216d401980290016002400080351126007201ac001000600a44ec922d003e00cc10e874b0632163c35e4033800216d400f80030e96002c97e800100573fe400240298016002400f800300021d2c18c85b325ea1acc111821d023e04c42d988bb033200ac4d380290232001a015c6750a39002e00080030e96028a004c01f000600043a583190012098c8c89187061e09cc0b9858f0069002600f800100061d2c00486c50d9216bc3c081cb11aa0b2a004c00102620004019800b0002000c019801f0056002400ec01f043a088c13f800313b2084c000874b06323cdc2da86bd10ee1054468858f08f21cb42b1810102da180c911815f030a00dc145915902f2035c0548875007a075417380ff003a07246898d1b1836342a01ecd8d152e1e34690403782be2764109874b06321d6c45f88c7110221e4314803701fe07240fa8189017a035407c8db506e20eac01e806b00733d640ed803900c2026a01ec76f0eda1c4423140338002000c00f80090e963fe40018001003e002497e85b5000b0014072804d064d00263a58319253a089411086111c72002428e802907ea1faa015c74b06324bd435586a925fa00ac096833125fe49b41b6854b268900ae1b185b30e9622ec00289a70b8a104436f8108804b4bf42d981311ff203944d380b0803f000400c8002803b0e943c68cde802f030400b4019863210d200bc091016e030c06289f110d600ca006c091006500263548e3909850006004800304c646440008319002e04340d2918723220f1c3a583191ba200341b840178006002413180010afe461c18c874b23220f1c00b83711ba200ac10082d704ee088c6c4801f1221005e8c8800da0a217448494009801a00740ac80030002002400b801d004a3b9400c403186323bc44bd8c110ab6196a006c01700060004004800d0032088c00e8089004a08f418c8d89133e1584095838d0cae46fc05b85030a5e11f4023401f8caa07ea00ec01700060c64000800923f60d543a587830f0a151c32d40178002000c18c8009003200744f680170662154486840178032007c0008009003a1b3c6fc89ed000617449eb85c90446087418c8d89002e02dc9978e46803b00040048019003e08940018319003a0cc48688563000215842aa8046803b000c0008319133e180c2b080090032007c112801d044608741098d890e9627640f880310b7a005c0a181210ac64dac07f8a93142641ec50540318a1a024404680b701860c4425d856307a9007e00c800100060c640048d890e96138455f800d0daa17244f686cf119e174400f835b1d861c9c307926d25fa014402a87270a66430c2d180eb25aa))) (q (ReplayFast.packedGroup 5 0x242348f3501a24e9a001c01506f6001c00287430022000c74b842108521f2c290800d11d1004600b8004800700541bd8007000a1d0c19b872b0e523a440018401038e46cc0688d0880073a4405a831d0ade15fc00a81210c9a02e43ba801b09fa00740b080030616165c32e80108007004c1c98002803b07c401d401b8eea0d6200bc53f1d220cda009d38323de4e8436b82c70039000e0e782b101de000a008d1ef274a432a006c0c31a110026396840b2365001e4c58331002a0dec0038023018609042968ea90019001e198832d002a0dec002874312ae04cc31e4005802a0dec00280071d060cc400980c3016e4c343eb8310800f001406080150042052400888ab016e07b4003801506f60014198852d1d52004a003c0ff11dd001600a837b0036001c0048331002e380c2da90f525fa04842b7842f0009005e0048331065600541bd801b002e134c3ae9377017200542b781f125ce3ad407f8024802f0024198832b003600541bd875d25e64ddc9738015024215bc05c802f0c11002600a837b000e006c01a8017001216fc0988e030b6a10d44ab928f0eee1b14290857f0eba15bc1a881490196117c0b8928f003e025402783130142165c07f8a211446289c2d483f8803f066c9e2859700e20a145b18b5f16ae2d6c21d8b58802f00541bd8017131602049b5857f017a02ec09083d10ade497200bc01506f6001c00d802b0eba00a4013857f00624c4442a843d002e007a018c0270afe00a400a837b0eba00ac090802f90aa007a013c02904f2135c00a837b0eba00ac0f88035000e0cb473d8133025614b42978523004e1cb43bb90231ea6260c379859713de3d6c7c88365005e083c01984710b6e47bc1d58031007100ce4e79096805f215400a879913be007e00f87fa805300541bd875d005600d4003801b005200bc3048521130600bc30480152622052401b8025804a27e2017c451073a1dd49f34029865a14bc9bb8608803f00bc9974007803600541bd8033000e015400c8229040a00fa00cc32b043a1d7414e4007800e006c01985b5260a4dac00a837b017204c419b831f06a20524014856f09fa1ddc172801f0b2e0ed475b80191fd9007e155819b003e0662014d36b260a04c419b8351002a0c2c2cb856f076a13f475b8fed05ca00660a88019144500264c58239010200a42bf8337017603cc2d79314800f0024195803300aa006c00a837b007a087443b8006807b005401e837a807f1d742908140807b01543a0852124d90026019936b0a5e00541bd856f03e20cdc4ab8351029213f407f805b1d6e429486b800920cd00d600d80b8800f1d742958405000d) (q (ReplayFast.packedGroup 2 0x3402a801904524bfc1028008801b0d0c393800c801710d42df8957063a3a442008fb9005a02d4238804f0015000e00a837b000a000c006860f0c3226cc00a837b000a000c006861906561d0c008800f274d0046003801506f60014001800d0e4e183c29987750ade4b9c05c83591219003619587430282) (ReplayFast.packedGroup 1 0x10ae2001400083750aca000a002c9f50001000e00a837b000a1d0c00180a3000e00541bd80031d060014004857f0015002674187430656)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38761 : (runProg 6 (evenMask 217) (s38761,get4 s38761 0) p38761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h84 h90 h94 h106 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38761 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,Z7314,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4738 u14 14) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5241,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u128 128),Z6723,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3776,(R Z7512 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1077,(R Z4876 u76 76),Z1077,Z1077⟩,⟨(R u38 Z1873 38),Z5479,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2758,(R Z6829 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z387,(R Z4014 u76 76),Z7699,Z387⟩,⟨Z1222,(R Z4982 u14 14),Z1222,Z1222⟩,⟨(R Z2079 u102 102),Z5596,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6983,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z649,Z4334,Z649,Z649⟩,⟨Z1450,(R Z5103 u84 84),Z1450,Z1450⟩,⟨Z2310,Z5821,Z2310,Z2310⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7176,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,(R (R Z7386 u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R u90 Z899 90),(R (R Z4761 u76 76) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u106 Z1746 106),Z5283,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2556,Z6749,Z2556,Z2556⟩⟩,⟨⟨Z294,Z3824,Z7552,Z294⟩,⟨Z1108,(R Z4901 u76 76),Z1108,Z1108⟩,⟨(R u38 Z1935 38),Z5504,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6860,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4068 u14 14),(R Z7741 u28 28),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1274 121),(R Z5021 u14 14),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5641,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u121 Z2955 121),Z7026,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4416,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5131 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z5866,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3339,Z7204,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3623,Z7437,(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R Z4799 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,Z5305,Z1788,Z1788⟩,⟨Z2625,Z6772,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z324 71),Z3860,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z4924 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5552,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2849 u63 63),Z6895,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z519,(R Z4116 u14 14),Z7770,Z519⟩,⟨Z1358,(R Z5040 u14 14),Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z5685,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7075,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4490,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1586 127),(R Z5173 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2425 u63 63),Z6271,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3390,Z7245,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,Z7476,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z4831 u76 76),Z1046,Z1046⟩,⟨Z1825,Z5438,Z1825,Z1825⟩,⟨(R Z2660 u116 116),Z6801,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z3898 u14 14),(R (R Z7641 u52 52) u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z4960 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2036,Z5572,Z2036,Z2036⟩,⟨(R u127 Z2868 127),Z6921,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z611,(R Z4180 u84 84),(R (R Z7825 u52 52) u116 116),Z611⟩,⟨Z1378,(R Z5065 u84 84),Z1378,Z1378⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5794,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7139,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z788,Z4666,Z788,Z788⟩,⟨(R (R Z1632 u28 28) u64 64),Z5215,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2463,Z6513,Z2463,Z2463⟩,⟨Z3470,Z7273,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3530,Z7332,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4744 u14 14) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z5249,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2515 57),(R (R Z6729 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,Z7516,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1081,(R Z4883 u76 76),Z1081,Z1081⟩,⟨Z1908,Z5486,Z1908,Z1908⟩,⟨(R Z2767 u125 125),(R Z6840 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4026 u76 76),Z7713,(R u1 Z405 1)⟩,⟨(R Z1229 u84 84),(R Z4986 u14 14),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z5622,Z2083,Z2083⟩,⟨(R u57 Z2936 57),(R Z6993 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z680,Z4356,Z680,Z680⟩,⟨Z1464,(R Z5109 u84 84),Z1464,Z1464⟩,⟨Z2320,Z5839,Z2320,Z2320⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7186 u52 52) u116 116),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3609,(R Z7401 u28 28),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R (R Z4765 u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1758 106),Z5289,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2584 u52 52),Z6755,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3828,Z7567,(R Z298 u102 102)⟩,⟨Z1115,(R (R Z4908 u14 14) u84 84),Z1115,Z1115⟩,⟨(R u38 Z1945 38),Z5515,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u126 Z2803 126),Z6866,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4076 u14 14),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u90 Z472 90)⟩,⟨(R u121 Z1280 121),(R Z5026 u14 14),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2171 106),Z5650,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2962 121),Z7045,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4442,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1515 62),(R Z5135 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R (R Z6021 u52 52) u116 116),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3353,Z7216,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R Z7445 u28 28),(R u65 Z65 65)⟩,⟨Z969,(R Z4807 u76 76),Z969,Z969⟩,⟨Z1794,Z5418,Z1794,Z1794⟩,⟨Z2632,(R (R Z6777 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),Z3864,Z7612,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z4930 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z5557,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2853 127),Z6903,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4136 u84 84),Z7782,(R Z543 u76 76)⟩,⟨(R Z1364 u28 28),(R Z5045 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2217 108),Z5691,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7089,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z758,Z4506,Z758,Z758⟩,⟨(R u127 Z1594 127),(R Z5178 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2433 127),Z6331,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3422,(R Z7250 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3741,Z7489,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,(R Z4840 u76 76),Z1053,Z1053⟩,⟨Z1845,Z5447,Z1845,Z1845⟩,⟨(R Z2664 u116 116),Z6810,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3947,Z7661,(R u7 Z344 7)⟩,⟨Z1193,(R Z4964 u14 14),Z1193,Z1193⟩,⟨(R u38 Z2044 38),Z5578,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2888,Z6940,Z2888,Z2888⟩⟩,⟨⟨(R Z623 u14 14),Z4200,(R (R Z7835 u52 52) u116 116),(R Z623 u14 14)⟩,⟨Z1389,(R Z5069 u84 84),Z1389,Z1389⟩,⟨(R u108 Z2274 108),Z5800,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u62 Z3182 62),Z7152,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z800,Z4682,Z800,Z800⟩,⟨Z1649,Z5222,Z1649,Z1649⟩,⟨(R Z2478 u64 64),(R Z6547 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3488,(R (R Z7281 u52 52) u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7347,(R u65 Z20 65)⟩,⟨Z859,(R (R Z4748 u14 14) u76 76),Z859,Z859⟩,⟨(R u65 Z1704 65),Z5253,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),(R Z6738 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1087,(R Z4889 u76 76),Z1087,Z1087⟩,⟨(R Z1920 u102 102),Z5492,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2772,(R Z6845 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z424 65),(R Z4038 u76 76),(R (R Z7721 u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R Z1233 u84 84),(R Z4993 u14 14),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5628,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2941 57),Z7003,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z696,Z4374,Z696,Z696⟩,⟨Z1472,(R Z5115 u84 84),Z1472,Z1472⟩,⟨Z2332,Z5845,Z2332,Z2332⟩,⟨Z3320,Z7193,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7413 u28 28),(R u1 Z36 1)⟩,⟨Z924,(R Z4772 u76 76),Z924,Z924⟩,⟨Z1768,Z5294,Z1768,Z1768⟩,⟨Z2596,Z6759,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z306 7),Z3833,Z7580,(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),(R (R Z4914 u14 14) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z5523,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),(R (R Z6872 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z4092 u14 14),(R Z7751 u28 28),(R u106 (R u90 Z485 90) 106)⟩,⟨(R u90 Z1328 90),(R Z5031 u14 14),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u106 Z2180 106),Z5675,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7050,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4458,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1564,(R Z5162 u84 84),Z1564,Z1564⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6195 u28 28),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3373,Z7222,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,Z7454,(R u65 Z69 65)⟩,⟨Z982,(R Z4814 u76 76),Z982,Z982⟩,⟨Z1813,Z5425,Z1813,Z1813⟩,⟨(R Z2637 u52 52),Z6787,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3874,Z7620,(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R Z4934 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5562,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2857,(R Z6907 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z548,(R Z4158 u84 84),(R (R Z7801 u52 52) u116 116),Z548⟩,⟨Z1369,(R Z5051 u14 14),Z1369,Z1369⟩,⟨(R u108 Z2222 108),Z5696,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3060 121),Z7109,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z777,Z4614,Z777,Z777⟩,⟨Z1600,(R Z5183 u84 84),Z1600,Z1600⟩,⟨(R u127 Z2439 127),Z6377,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3428,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z163,Z3757,Z7494,Z163⟩,⟨Z1064,(R Z4844 u76 76),Z1064,Z1064⟩,⟨Z1851,Z5451,Z1851,Z1851⟩,⟨Z2740,Z6815,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3978 u76 76) u84 84),Z7675,(R u71 Z364 71)⟩,⟨Z1200,(R Z4971 u14 14),Z1200,Z1200⟩,⟨Z2062,Z5584,Z2062,Z2062⟩,⟨(R (R Z2904 u52 52) u64 64),Z6950,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z629,Z4226,Z629,Z629⟩,⟨Z1393,(R Z5089 u84 84),Z1393,Z1393⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5805,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u62 Z3193 62),Z7158,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z807 u76 76),Z4704,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5228,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2484,Z6579,Z2484,Z2484⟩,⟨Z3501,Z7298,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,Z7377,(R u65 Z24 65)⟩,⟨Z880,(R (R Z4754 u76 76) u84 84),Z880,Z880⟩,⟨(R u38 Z1718 38),Z5278,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u121 Z2547 121),Z6743,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u38 Z266 38),Z3805,(R (R Z7544 u52 52) u116 116),(R u38 Z266 38)⟩,⟨Z1100,(R Z4894 u76 76),Z1100,Z1100⟩,⟨(R u38 Z1925 38),Z5497,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u62 Z2781 62),(R (R Z6854 u52 52) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4052 u14 14) u84 84),(R Z7733 u28 28),(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4997 u14 14),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2125 121),Z5634,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),(R (R Z7020 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4396,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1490,(R Z5124 u84 84),Z1490,Z1490⟩,⟨(R Z2342 u125 125),Z5857,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3326,Z7199,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,Z7423,(R u1 Z40 1)⟩,⟨Z942,(R Z4778 u76 76),Z942,Z942⟩,⟨Z1776,Z5299,Z1776,Z1776⟩,⟨(R (R Z2610 u116 116) u122 122),Z6766,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3841,(R (R Z7586 u52 52) u116 116),(R u71 Z319 71)⟩,⟨Z1129,(R (R Z4918 u14 14) u84 84),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5527,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2828,Z6877,Z2828,Z2828⟩⟩,⟨⟨Z499,(R Z4104 u14 14),(R Z7756 u28 28),Z499⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5036 u14 14),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2207,Z5681,Z2207,Z2207⟩,⟨(R u57 Z3022 57),Z7065,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4481,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1579 u63 63),(R Z5168 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2402,Z6215,Z2402,Z2402⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7468,Z88⟩,⟨Z1025,(R Z4822 u76 76),Z1025,Z1025⟩,⟨Z1817,Z5429,Z1817,Z1817⟩,⟨Z2656,Z6794,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z336 7),Z3878,(R (R Z7630 u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z4954 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u38 Z2031 38),Z5567,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2863,(R (R Z6915 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4170 u84 84),Z7818,(R (R Z570 u28 28) u44 44)⟩,⟨Z1374,(R Z5059 u84 84),Z1374,Z1374⟩,⟨Z2226,Z5703,Z2226,Z2226⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7126 u52 52) u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z782 u14 14),Z4650,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1620,Z5208,Z1620,Z1620⟩,⟨(R u127 Z2444 127),(R Z6455 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3445,Z7266,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3762,Z7501,(R (R Z188 u76 76) u84 84)⟩,⟨Z1073,(R Z4869 u76 76),Z1073,Z1073⟩,⟨(R u108 Z1859 108),Z5475,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2748,Z6823,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z368 71),(R Z3991 u76 76),(R Z7688 u28 28),(R u71 Z368 71)⟩,⟨Z1207,(R Z4975 u14 14),Z1207,Z1207⟩,⟨Z2075,Z5592,Z2075,Z2075⟩,⟨Z2920,(R (R Z6969 u52 52) u116 116),Z2920,Z2920⟩⟩,⟨⟨Z641,Z4248,Z641,Z641⟩,⟨(R u90 Z1433 90),(R Z5097 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2299,Z5814,Z2299,Z2299⟩,⟨(R u127 Z3254 127),(R (R Z7165 u52 52) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5232,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2491 108),(R (R Z6665 u52 52) u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3515,Z7307,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R (R Z7318 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z4739 u14 14) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5242,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6724,Z2507,Z2507⟩⟩,⟨⟨Z194,Z3778,Z7513,Z194⟩,⟨Z1078,(R Z4877 u76 76),Z1078,Z1078⟩,⟨(R u38 Z1874 38),Z5481,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2761,Z6833,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),(R Z4018 u76 76),(R (R Z7703 u52 52) u116 116),(R u1 Z389 1)⟩,⟨Z1223,(R Z4983 u14 14),Z1223,Z1223⟩,⟨(R Z2080 u102 102),Z5618,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6986,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z650,Z4342,Z650,Z650⟩,⟨Z1455,(R Z5106 u84 84),Z1455,Z1455⟩,⟨Z2316,Z5826,Z2316,Z2316⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7179,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,Z7387,(R u65 Z29 65)⟩,⟨(R u90 Z907 90),(R (R Z4762 u76 76) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u106 Z1752 106),Z5285,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2560,Z6752,Z2560,Z2560⟩⟩,⟨⟨(R Z295 u102 102),Z3825,(R (R Z7555 u52 52) u116 116),(R Z295 u102 102)⟩,⟨Z1109,(R (R Z4904 u14 14) u84 84),Z1109,Z1109⟩,⟨(R u38 Z1936 38),Z5506,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u62 Z2790 62),(R (R Z6861 u52 52) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4070 u14 14),(R Z7742 u28 28),(R (R Z464 u26 26) u42 42)⟩,⟨(R u121 Z1276 121),(R Z5022 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5645,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u121 Z2956 121),Z7041,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4422,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1499 u125 125),(R Z5132 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2348,Z5869,Z2348,Z2348⟩,⟨Z3341,Z7209,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z7438,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z4800 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1790,Z5307,Z1790,Z1790⟩,⟨Z2626,Z6773,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z325 71),Z3861,Z7599,(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z4925 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z5553,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2850 u63 63),Z6896,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z535,(R Z4124 u84 84),Z7776,Z535⟩,⟨Z1361,(R Z5042 u14 14),Z1361,Z1361⟩,⟨(R Z2213 u44 44),Z5687,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3046 121),Z7076,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4494,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1588 127),(R Z5174 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2426 u63 63),Z6299,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3412,(R (R Z7246 u52 52) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R (R Z7477 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R Z4832 u76 76),Z1047,Z1047⟩,⟨Z1831,Z5441,Z1831,Z1831⟩,⟨(R Z2661 u116 116),(R (R Z6804 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z3903 u84 84),(R Z7646 u28 28),(R u7 Z341 7)⟩,⟨Z1182,(R Z4961 u14 14),Z1182,Z1182⟩,⟨Z2038,Z5573,Z2038,Z2038⟩,⟨(R u127 Z2869 127),Z6923,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z615,(R Z4182 u84 84),(R (R Z7830 u52 52) u116 116),Z615⟩,⟨Z1379,(R Z5066 u84 84),Z1379,Z1379⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5796,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7146,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z794,Z4676,Z794,Z794⟩,⟨Z1637,Z5216,Z1637,Z1637⟩,⟨Z2469,(R (R Z6527 u52 52) u116 116),Z2469,Z2469⟩,⟨Z3471,(R (R Z7276 u52 52) u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3534,Z7334,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R Z4745 u14 14) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),Z5250,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6731,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,(R (R Z7520 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z4885 u76 76),Z1082,Z1082⟩,⟨Z1911,Z5488,Z1911,Z1911⟩,⟨(R Z2769 u125 125),(R Z6841 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4030 u76 76),(R (R Z7716 u52 52) u116 116),(R u65 Z415 65)⟩,⟨(R Z1230 u84 84),(R Z4987 u14 14),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2095 57),Z5623,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2938 57),(R Z6995 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z689,Z4360,Z689,Z689⟩,⟨Z1469,(R Z5111 u84 84),Z1469,Z1469⟩,⟨Z2323,Z5840,Z2323,Z2323⟩,⟨Z3317,Z7188,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3610,Z7404,(R u65 Z33 65)⟩,⟨Z917,(R (R Z4766 u76 76) u84 84),Z917,Z917⟩,⟨(R Z1761 u102 102),Z5290,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2585,Z6756,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z302 7),Z3829,Z7572,(R u7 Z302 7)⟩,⟨Z1118,(R (R Z4909 u14 14) u84 84),Z1118,Z1118⟩,⟨(R u38 Z1948 38),Z5516,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u126 Z2807 126),(R (R Z6867 u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4086 u14 14),(R Z7747 u28 28),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u90 Z1316 90),(R Z5027 u14 14),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5672,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u121 Z2963 121),Z7046,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4446,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R Z5136 u84 84),Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R (R Z6023 u52 52) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,(R Z7217 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R Z7446 u28 28),(R u65 Z66 65)⟩,⟨Z971,(R Z4808 u76 76),Z971,Z971⟩,⟨Z1797,Z5419,Z1797,Z1797⟩,⟨Z2633,(R Z6783 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z329 71),Z3866,Z7613,(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z4931 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z5559,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2854,Z6904,Z2854,Z2854⟩⟩,⟨⟨(R Z544 u76 76),(R Z4138 u84 84),Z7784,(R Z544 u76 76)⟩,⟨(R Z1365 u28 28),(R Z5047 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2219 108),Z5693,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7093 u52 52) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z765,Z4594,Z765,Z765⟩,⟨(R u127 Z1595 127),(R Z5179 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2435 127),(R (R Z6341 u52 52) u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3424,(R Z7251 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z158,Z3750,Z7490,Z158⟩,⟨Z1054,(R Z4841 u76 76),Z1054,Z1054⟩,⟨(R u108 Z1846 108),Z5448,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2665,Z6811,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z3974 u14 14) u76 76),Z7667,(R u71 Z361 71)⟩,⟨Z1195,(R Z4966 u14 14),Z1195,Z1195⟩,⟨Z2047,Z5579,Z2047,Z2047⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6944 u52 52) u116 116),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z625,Z4202,(R (R Z7840 u52 52) u116 116),Z625⟩,⟨Z1390,(R Z5070 u84 84),Z1390,Z1390⟩,⟨(R u108 Z2276 108),Z5802,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u62 Z3183 62),Z7153,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z804,Z4684,Z804,Z804⟩,⟨(R (R Z1654 u94 94) u128 128),Z5223,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6551 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3491,Z7282,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z7356 u28 28),(R u65 Z21 65)⟩,⟨Z864,(R (R Z4749 u14 14) u76 76),Z864,Z864⟩,⟨Z1706,Z5254,Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z6740,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3792,Z7533,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z4890 u76 76),Z1088,Z1088⟩,⟨(R Z1921 u102 102),Z5494,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 Z2774 62),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4042 u76 76),(R (R Z7725 u52 52) u116 116),(R u65 Z427 65)⟩,⟨(R Z1234 u84 84),(R Z4994 u14 14),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5630,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2942 57),(R (R Z7007 u52 52) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4376,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1484,(R Z5118 u84 84),Z1484,Z1484⟩,⟨Z2334,Z5850,Z2334,Z2334⟩,⟨Z3321,Z7194,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,Z7416,(R u1 Z37 1)⟩,⟨Z926,(R Z4775 u76 76),Z926,Z926⟩,⟨Z1770,Z5295,Z1770,Z1770⟩,⟨Z2605,Z6761,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z315 7),Z3835,Z7581,(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R (R Z4915 u14 14) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),Z5524,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2821 u102 102),Z6873,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4094 u14 14),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u106 (R u90 Z486 90) 106)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5032 u14 14),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R u106 Z2187 106) u122 122),Z5676,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3018,(R (R Z7051 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z733 71),Z4462,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1574,(R Z5163 u84 84),Z1574,Z1574⟩,⟨(R u126 Z2390 126),Z6203,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z7224,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,Z7455,(R u65 Z70 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4819 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1814,Z5426,Z1814,Z1814⟩,⟨Z2651,Z6788,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z333 71),Z3875,(R (R Z7621 u52 52) u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R Z4935 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z5563,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2859 127),Z6909,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z551,(R Z4162 u84 84),(R (R Z7806 u52 52) u116 116),Z551⟩,⟨Z1370,(R Z5052 u14 14),Z1370,Z1370⟩,⟨(R u108 Z2223 108),Z5699,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3071,Z7112,Z3071,Z3071⟩⟩,⟨⟨Z778,Z4622,Z778,Z778⟩,⟨Z1606,(R Z5185 u84 84),Z1606,Z1606⟩,⟨Z2440,Z6379,Z2440,Z2440⟩,⟨Z3437,Z7259,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z164,Z3758,Z7495,Z164⟩,⟨Z1067,(R Z4845 u76 76),Z1067,Z1067⟩,⟨(R u108 Z1853 108),Z5452,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2741,(R (R Z6816 u52 52) u116 116),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z365 71),(R Z3982 u76 76),(R (R Z7676 u52 52) u116 116),(R u71 Z365 71)⟩,⟨Z1201,(R Z4972 u14 14),Z1201,Z1201⟩,⟨Z2064,Z5589,Z2064,Z2064⟩,⟨Z2907,Z6953,Z2907,Z2907⟩⟩,⟨⟨Z631,Z4232,Z631,Z631⟩,⟨(R u90 Z1421 90),(R Z5090 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 Z2285 108),Z5808,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7160,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z808,Z4710,Z808,Z808⟩,⟨Z1659,Z5229,Z1659,Z1659⟩,⟨(R u108 Z2485 108),Z6635,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3503,Z7301,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7381 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),(R (R Z4755 u76 76) u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1724 38),Z5279,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2548 121),Z6745,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3806,Z7546,(R Z268 u14 14)⟩,⟨Z1103,(R Z4896 u76 76),Z1103,Z1103⟩,⟨(R u38 Z1928 38),Z5500,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u62 Z2783 62),Z6856,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z436,(R Z4056 u14 14),(R Z7734 u28 28),Z436⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4998 u14 14),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2126 121),Z5636,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),Z7022,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4400,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5125 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z5858,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3333,(R (R Z7200 u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,Z7428,(R u1 Z41 1)⟩,⟨Z943,(R Z4780 u76 76),Z943,Z943⟩,⟨Z1777,Z5300,Z1777,Z1777⟩,⟨(R Z2611 u122 122),Z6767,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3854,(R Z7589 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R Z4919 u14 14) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5528,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2829,(R (R Z6881 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨Z503,(R Z4108 u14 14),(R (R (R Z7757 u28 28) u52 52) u116 116),Z503⟩,⟨Z1341,(R Z5037 u14 14),Z1341,Z1341⟩,⟨Z2208,Z5682,Z2208,Z2208⟩,⟨(R u57 Z3032 57),(R (R Z7066 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4483,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1581,(R Z5169 u84 84),Z1581,Z1581⟩,⟨Z2403,(R (R Z6227 u52 52) u116 116),Z2403,Z2403⟩,⟨Z3385,(R Z7238 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3719,Z7469,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,(R Z4824 u76 76),Z1028,Z1028⟩,⟨Z1818,Z5431,Z1818,Z1818⟩,⟨Z2657,(R Z6796 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z337 7),Z3879,(R (R Z7632 u52 52) u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z4957 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u38 Z2032 38),Z5568,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2864,Z6918,Z2864,Z2864⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4172 u84 84),Z7820,(R (R Z571 u28 28) u44 44)⟩,⟨Z1375,(R Z5060 u84 84),Z1375,Z1375⟩,⟨Z2228,Z5705,Z2228,Z2228⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7131 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z783,Z4654,Z783,Z783⟩,⟨(R (R Z1628 u28 28) u64 64),Z5210,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u127 Z2446 127),Z6469,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3446,Z7267,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3763,Z7503,(R Z189 u76 76)⟩,⟨Z1074,(R Z4870 u76 76),Z1074,Z1074⟩,⟨(R u108 Z1862 108),Z5476,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2749,Z6824,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z369 71),(R Z3994 u76 76),(R Z7690 u28 28),(R u71 Z369 71)⟩,⟨Z1210,(R Z4976 u14 14),Z1210,Z1210⟩,⟨Z2076,Z5593,Z2076,Z2076⟩,⟨(R (R Z2925 u116 116) u128 128),Z6976,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z644,Z4316,Z644,Z644⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5099 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2300,Z5817,Z2300,Z2300⟩,⟨(R u127 Z3255 127),(R (R Z7170 u52 52) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4734 u14 14) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),Z5233,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2493 108),Z6679,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3517,Z7308,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3525,Z7320,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4742 u14 14) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z5244,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6725,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,Z7514,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z4880 u76 76),Z1079,Z1079⟩,⟨(R u38 Z1877 38),Z5484,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z2764,(R (R Z6837 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z392 1),(R Z4022 u76 76),(R (R Z7710 u52 52) u116 116),(R u1 Z392 1)⟩,⟨Z1224,(R Z4984 u14 14),Z1224,Z1224⟩,⟨Z2081,Z5619,Z2081,Z2081⟩,⟨(R u57 Z2934 57),Z6987,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨Z651,Z4348,Z651,Z651⟩,⟨Z1458,(R Z5107 u84 84),Z1458,Z1458⟩,⟨Z2318,Z5830,Z2318,Z2318⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7182,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R (R Z7390 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u90 Z908 90),(R (R Z4763 u76 76) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u106 Z1753 106),Z5286,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2581 u52 52),Z6753,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R Z296 u102 102),Z3826,(R (R Z7559 u52 52) u116 116),(R Z296 u102 102)⟩,⟨Z1112,(R (R Z4906 u14 14) u84 84),Z1112,Z1112⟩,⟨(R u38 Z1937 38),Z5509,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6863,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4072 u14 14),(R Z7743 u28 28),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u121 Z1277 121),(R Z5023 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2167 106),Z5647,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2957 121),Z7042,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4434,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1504 62),(R Z5133 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2351 62),Z6005,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3351,(R (R Z7213 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R (R Z7442 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R Z4801 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1791,Z5308,Z1791,Z1791⟩,⟨Z2629,Z6774,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z326 71),Z3862,(R (R Z7603 u52 52) u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z4928 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z5555,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2851 u63 63),(R (R Z6899 u52 52) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4130 u84 84),Z7777,(R Z540 u76 76)⟩,⟨(R Z1362 u28 28),(R Z5043 u14 14),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2214 u44 44),Z5689,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z3048 121),Z7079,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4498,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1589 127),(R Z5175 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2430 127),Z6307,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3413,(R Z7248 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3738,Z7478,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z4834 u76 76),Z1049,Z1049⟩,⟨(R (R Z1839 u44 44) u52 52),Z5445,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2662 u116 116),Z6806,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3915,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u7 Z342 7)⟩,⟨Z1183,(R Z4962 u14 14),Z1183,Z1183⟩,⟨(R u38 Z2041 38),Z5574,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2874,Z6926,Z2874,Z2874⟩⟩,⟨⟨(R Z620 u14 14),(R Z4184 u84 84),(R (R Z7832 u52 52) u116 116),(R Z620 u14 14)⟩,⟨Z1386,(R Z5067 u84 84),Z1386,Z1386⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5798,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7147,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z798,Z4678,Z798,Z798⟩,⟨Z1638,Z5219,Z1638,Z1638⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6539 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3472,Z7278,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,Z7337,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4746 u14 14) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),Z5251,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2521 57),Z6732,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3786,Z7521,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1084,(R Z4886 u76 76),Z1084,Z1084⟩,⟨Z1914,Z5490,Z1914,Z1914⟩,⟨(R Z2770 u125 125),(R Z6842 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4033 u76 76),Z7718,(R u65 Z418 65)⟩,⟨(R Z1231 u84 84),(R Z4988 u14 14),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5625,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2939 57),(R Z6996 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z691,Z4362,Z691,Z691⟩,⟨Z1470,(R Z5112 u84 84),Z1470,Z1470⟩,⟨Z2325,Z5841,Z2325,Z2325⟩,⟨Z3318,Z7190,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3611,Z7405,(R u65 Z34 65)⟩,⟨Z919,(R Z4769 u76 76),Z919,Z919⟩,⟨Z1765,Z5292,Z1765,Z1765⟩,⟨(R Z2586 u52 52),Z6757,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3830,(R (R Z7576 u52 52) u116 116),(R u7 Z304 7)⟩,⟨Z1121,(R (R Z4912 u14 14) u84 84),Z1121,Z1121⟩,⟨(R u38 Z1950 38),Z5518,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u126 Z2809 126),Z6869,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4088 u14 14),(R Z7748 u28 28),(R u90 Z483 90)⟩,⟨(R u90 Z1317 90),(R Z5029 u14 14),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5673,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7047,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z722 7),Z4450,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,(R Z5158 u84 84),Z1554,Z1554⟩,⟨(R u126 (R u106 Z2380 106) 126),(R (R Z6093 u52 52) u116 116),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3357,Z7220,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3658,(R Z7447 u28 28),(R u65 Z67 65)⟩,⟨Z973,(R Z4810 u76 76),Z973,Z973⟩,⟨Z1799,Z5422,Z1799,Z1799⟩,⟨(R Z2634 u52 52),Z6785,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3868,(R (R Z7616 u52 52) u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z4932 u14 14),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5560,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2855,Z6905,Z2855,Z2855⟩⟩,⟨⟨Z545,(R Z4142 u84 84),(R (R Z7785 u52 52) u116 116),Z545⟩,⟨(R Z1366 u28 28),(R Z5048 u14 14),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2220 108),Z5694,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3058 121),Z7101,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z775,Z4610,Z775,Z775⟩,⟨(R u127 Z1597 127),(R Z5180 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2437 127),(R (R Z6343 u52 52) u116 116),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3425,(R Z7252 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z161,Z3754,(R Z7491 u28 28),Z161⟩,⟨Z1058,(R Z4842 u76 76),Z1058,Z1058⟩,⟨Z1848,Z5449,Z1848,Z1848⟩,⟨Z2719,Z6812,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z3975 u14 14) u76 76),(R (R Z7671 u52 52) u116 116),(R u71 Z362 71)⟩,⟨Z1197,(R Z4967 u14 14),Z1197,Z1197⟩,⟨Z2055,Z5581,Z2055,Z2055⟩,⟨(R (R Z2900 u52 52) u64 64),Z6947,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z626,Z4204,(R (R Z7846 u52 52) u116 116),Z626⟩,⟨Z1391,(R Z5071 u84 84),Z1391,Z1391⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5803,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u62 Z3191 62),Z7155,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z805 u76 76),Z4696,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5226,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R (R Z6563 u28 28) u52 52) u116 116),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3498,(R (R Z7285 u52 52) u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7364,(R u65 Z22 65)⟩,⟨Z868,(R (R Z4751 u76 76) u84 84),Z868,Z868⟩,⟨Z1712,Z5255,Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z6741,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z247,Z3801,(R (R Z7537 u52 52) u116 116),Z247⟩,⟨Z1092,(R Z4891 u76 76),Z1092,Z1092⟩,⟨(R Z1922 u102 102),Z5495,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 Z2777 62),(R Z6847 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4044 u76 76),(R (R Z7730 u52 52) u116 116),(R u65 Z428 65)⟩,⟨Z1235,(R Z4995 u14 14),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z5632,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2943 57),Z7010,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4392,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1485,(R Z5119 u84 84),Z1485,Z1485⟩,⟨Z2336,Z5854,Z2336,Z2336⟩,⟨Z3322,Z7195,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,Z7417,(R u1 Z38 1)⟩,⟨Z938,(R Z4776 u76 76),Z938,Z938⟩,⟨Z1771,Z5296,Z1771,Z1771⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z6762 u52 52) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3837,Z7582,(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),(R (R Z4916 u14 14) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),Z5525,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z6875,Z2825,Z2825⟩⟩,⟨⟨Z493,(R Z4096 u14 14),(R Z7753 u28 28),Z493⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5033 u14 14),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2189,Z5678,Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z7056,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4464,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1577 u63 63),(R Z5165 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6209,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3378,(R (R Z7225 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,Z7462,(R u65 Z71 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4820 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1815,Z5427,Z1815,Z1815⟩,⟨Z2652,Z6790,Z2652,Z2652⟩⟩,⟨⟨Z334,Z3876,Z7622,Z334⟩,⟨(R u71 Z1165 71),(R Z4952 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5564,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2860 127),Z6911,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z557,(R Z4166 u84 84),(R (R Z7810 u52 52) u116 116),Z557⟩,⟨Z1372,(R Z5054 u14 14),Z1372,Z1372⟩,⟨(R u108 Z2224 108),Z5700,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7122,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z779 u14 14),Z4624,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1609,(R Z5188 u84 84),Z1609,Z1609⟩,⟨(R u127 Z2441 127),Z6407,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3441,Z7262,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z165,Z3759,Z7496,Z165⟩,⟨Z1070,(R Z4846 u76 76),Z1070,Z1070⟩,⟨(R u108 Z1855 108),Z5473,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2743,Z6818,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z366 71),(R Z3989 u76 76),Z7677,(R u71 Z366 71)⟩,⟨Z1203,(R Z4973 u14 14),Z1203,Z1203⟩,⟨Z2073,Z5590,Z2073,Z2073⟩,⟨Z2908,(R (R Z6957 u52 52) u116 116),Z2908,Z2908⟩⟩,⟨⟨Z632,Z4240,Z632,Z632⟩,⟨(R u90 Z1424 90),(R Z5095 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5809,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u126 Z3207 126),(R (R Z7161 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z809 u76 76),Z4712,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1663 1),Z5230,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2487 108),(R (R Z6647 u52 52) u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3505,Z7304,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,Z7383,(R u65 Z26 65)⟩,⟨(R u90 Z895 90),(R (R Z4756 u76 76) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u106 Z1740 106),Z5281,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2550 121),(R (R Z6746 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z287,Z3821,Z7547,Z287⟩,⟨Z1105,(R Z4898 u76 76),Z1105,Z1105⟩,⟨(R u38 Z1931 38),Z5501,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6857,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨Z440,(R Z4062 u14 14),(R Z7735 u28 28),Z440⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4999 u14 14),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2128 121),Z5638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z7024,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,Z4408,Z705,Z705⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5129 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z5860,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,Z7202,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R (R Z7432 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z958,(R Z4781 u76 76),Z958,Z958⟩,⟨Z1779,Z5301,Z1779,Z1779⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6769 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3858,(R Z7590 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z4922 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5529,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2831,(R (R Z6883 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨Z514,(R Z4112 u14 14),(R (R (R Z7761 u28 28) u52 52) u116 116),Z514⟩,⟨Z1353,(R Z5038 u14 14),Z1353,Z1353⟩,⟨Z2209,Z5683,Z2209,Z2209⟩,⟨(R u57 Z3033 57),(R Z7072 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4484,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1582,(R Z5170 u84 84),Z1582,Z1582⟩,⟨Z2412,(R Z6255 u28 28),Z2412,Z2412⟩,⟨Z3386,Z7241,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,(R (R Z7472 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z4826 u76 76),Z1032,Z1032⟩,⟨Z1819,Z5435,Z1819,Z1819⟩,⟨Z2658,Z6798,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z338 7),Z3881,(R Z7633 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z4958 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u38 Z2033 38),Z5569,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2865 127),Z6919,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4176 u84 84),(R (R Z7821 u52 52) u116 116),(R (R Z572 u28 28) u44 44)⟩,⟨Z1376,(R Z5061 u84 84),Z1376,Z1376⟩,⟨Z2233,Z5789,Z2233,Z2233⟩,⟨(R u108 Z3107 108),(R Z7132 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z784 u14 14),Z4658,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5213,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2449,Z6471,Z2449,Z2449⟩,⟨Z3447,(R (R Z7270 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3764,Z7506,(R Z190 u84 84)⟩,⟨Z1075,(R Z4873 u76 76),Z1075,Z1075⟩,⟨(R Z1867 u116 116),Z5477,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2755,Z6826,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z370 71),(R Z3998 u76 76),(R Z7691 u28 28),(R u71 Z370 71)⟩,⟨Z1212,(R Z4977 u14 14),Z1212,Z1212⟩,⟨(R Z2077 u102 102),Z5594,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6980 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z646,Z4318,Z646,Z646⟩,⟨Z1447,(R Z5100 u84 84),Z1447,Z1447⟩,⟨Z2304,Z5818,Z2304,Z2304⟩,⟨(R u127 Z3256 127),Z7173,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4736 u14 14) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1675 1),Z5235,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2495,(R (R Z6703 u52 52) u116 116),Z2495,Z2495⟩,⟨Z3519,Z7309,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3528,Z7326,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4743 u14 14) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z5245,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6726,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,Z7515,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1080,(R Z4881 u76 76),Z1080,Z1080⟩,⟨(R u38 Z1879 38),Z5485,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2766 u125 125),(R Z6839 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4024 u76 76),Z7712,(R u1 Z398 1)⟩,⟨Z1228,(R Z4985 u14 14),Z1228,Z1228⟩,⟨(R Z2082 u102 102),Z5621,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2935 57),(R (R Z6990 u52 52) u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z679,Z4352,Z679,Z679⟩,⟨Z1461,(R Z5108 u84 84),Z1461,Z1461⟩,⟨Z2319,Z5838,Z2319,Z2319⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7185,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3608,Z7399,(R u65 Z31 65)⟩,⟨(R u90 Z910 90),(R (R Z4764 u76 76) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1754,Z5288,Z1754,Z1754⟩,⟨(R Z2582 u52 52),(R Z6754 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R Z297 u102 102),Z3827,(R (R Z7564 u52 52) u116 116),(R Z297 u102 102)⟩,⟨Z1114,(R (R Z4907 u14 14) u84 84),Z1114,Z1114⟩,⟨(R u38 Z1939 38),Z5513,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u126 Z2800 126),Z6864,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4074 u14 14),(R Z7745 u28 28),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u121 Z1279 121),(R Z5024 u14 14),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2169 106),Z5648,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2961 121),(R Z7043 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4438,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1509 62),(R Z5134 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6007,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3352,Z7215,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R Z7444 u28 28),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R Z4806 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1792,Z5310,Z1792,Z1792⟩,⟨Z2631,Z6776,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z327 71),Z3863,(R (R Z7610 u52 52) u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z4929 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),Z5556,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2852,Z6901,Z2852,Z2852⟩⟩,⟨⟨(R Z541 u76 76),(R Z4132 u84 84),(R (R Z7780 u52 52) u116 116),(R Z541 u76 76)⟩,⟨(R Z1363 u28 28),(R Z5044 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2216 108),Z5690,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7080 u52 52) u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z754,Z4502,Z754,Z754⟩,⟨(R u127 Z1592 127),(R Z5176 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2431,(R Z6311 u28 28),Z2431,Z2431⟩,⟨Z3415,(R Z7249 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,(R (R Z7481 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z4836 u76 76),Z1051,Z1051⟩,⟨(R (R Z1844 u44 44) u52 52),Z5446,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2663 u116 116),(R Z6808 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3927,Z7654,(R u7 Z343 7)⟩,⟨Z1189,(R Z4963 u14 14),Z1189,Z1189⟩,⟨(R u38 Z2042 38),Z5575,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2878,Z6939,Z2878,Z2878⟩⟩,⟨⟨(R Z621 u14 14),Z4193,Z7834,(R Z621 u14 14)⟩,⟨Z1388,(R Z5068 u84 84),Z1388,Z1388⟩,⟨(R u108 Z2273 108),Z5799,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u62 Z3181 62),(R (R Z7150 u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z799,Z4680,Z799,Z799⟩,⟨Z1640,Z5220,Z1640,Z1640⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6545 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3473,Z7280,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7338,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4747 u14 14) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z5252,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6737,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3787,(R Z7525 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1086,(R Z4887 u76 76),Z1086,Z1086⟩,⟨(R Z1919 u102 102),Z5491,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2771 u125 125),(R Z6843 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4034 u76 76),Z7720,(R u65 Z422 65)⟩,⟨Z1232,(R Z4989 u14 14),Z1232,Z1232⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5626,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2940 57),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z693,Z4364,Z693,Z693⟩,⟨Z1471,(R Z5113 u84 84),Z1471,Z1471⟩,⟨Z2330,Z5844,Z2330,Z2330⟩,⟨Z3319,(R Z7192 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3612,(R (R Z7409 u52 52) u116 116),Z35⟩,⟨Z922,(R Z4770 u76 76),Z922,Z922⟩,⟨Z1766,Z5293,Z1766,Z1766⟩,⟨Z2593,Z6758,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z305 7),Z3831,(R Z7578 u28 28),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),(R (R Z4913 u14 14) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1977,Z5519,Z1977,Z1977⟩,⟨(R u126 Z2813 126),Z6871,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4090 u14 14),(R Z7749 u28 28),(R u106 Z484 106)⟩,⟨(R u90 Z1322 90),(R Z5030 u14 14),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5674,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7048,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4454,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1559,(R Z5159 u84 84),Z1559,Z1559⟩,⟨(R u126 Z2384 126),Z6175,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,Z7221,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z976,(R Z4811 u76 76),Z976,Z976⟩,⟨Z1805,Z5423,Z1805,Z1805⟩,⟨(R Z2635 u52 52),Z6786,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3873,Z7618,(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z4933 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5561,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2856 127),Z6906,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z547,(R Z4154 u84 84),(R (R Z7789 u52 52) u116 116),Z547⟩,⟨Z1367,(R Z5049 u14 14),Z1367,Z1367⟩,⟨(R u108 Z2221 108),Z5695,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3059 121),(R (R Z7105 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z776,Z4612,Z776,Z776⟩,⟨(R u127 Z1598 127),(R Z5181 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2438,(R Z6363 u28 28),Z2438,Z2438⟩,⟨Z3427,(R Z7254 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z162,Z3756,Z7493,Z162⟩,⟨Z1062,(R Z4843 u76 76),Z1062,Z1062⟩,⟨(R u108 Z1849 108),Z5450,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2735,Z6813,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3976 u14 14) u76 76),Z7673,(R u71 Z363 71)⟩,⟨Z1199,(R Z4970 u14 14),Z1199,Z1199⟩,⟨Z2061,Z5582,Z2061,Z2061⟩,⟨(R Z2902 u64 64),Z6948,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z628,Z4206,(R (R Z7848 u52 52) u116 116),Z628⟩,⟨Z1392,(R Z5088 u84 84),Z1392,Z1392⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5804,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u62 Z3192 62),(R (R Z7156 u52 52) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z806 u76 76),Z4700,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5227,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u108 Z2481 108),Z6577,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3500,Z7295,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7367,(R u65 Z23 65)⟩,⟨Z877,(R (R Z4753 u76 76) u84 84),Z877,Z877⟩,⟨(R u38 Z1713 38),Z5256,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u121 Z2544 121),Z6742,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u38 Z263 38),Z3803,Z7540,(R u38 Z263 38)⟩,⟨Z1098,(R Z4892 u76 76),Z1098,Z1098⟩,⟨Z1923,Z5496,Z1923,Z1923⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6850,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4050 u14 14) u84 84),(R (R Z7732 u52 52) u116 116),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z4996 u14 14),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z5633,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2944 57),Z7016,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4394,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1487,(R Z5121 u84 84),Z1487,Z1487⟩,⟨Z2339,Z5855,Z2339,Z2339⟩,⟨Z3325,Z7196,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R (R Z7421 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z940,(R Z4777 u76 76),Z940,Z940⟩,⟨Z1773,Z5298,Z1773,Z1773⟩,⟨(R (R Z2608 u116 116) u122 122),Z6763,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3840,Z7583,(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),(R (R Z4917 u14 14) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),Z5526,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,(R (R Z6876 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨Z496,(R Z4100 u14 14),(R Z7754 u28 28),Z496⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5034 u14 14),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2204,Z5680,Z2204,Z2204⟩,⟨(R u57 Z3021 57),Z7062,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4478,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1578 u63 63),(R Z5166 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2401,Z6211,Z2401,Z2401⟩,⟨Z3382,Z7227,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R (R Z7466 u52 52) u116 116),Z87⟩,⟨Z1023,(R Z4821 u76 76),Z1023,Z1023⟩,⟨Z1816,Z5428,Z1816,Z1816⟩,⟨Z2655,(R (R Z6791 u52 52) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z335 7),Z3877,(R (R Z7625 u52 52) u116 116),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z4953 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z5566,Z2030,Z2030⟩,⟨(R u127 Z2862 127),Z6912,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4168 u84 84),(R (R Z7815 u52 52) u116 116),(R (R Z569 u28 28) u44 44)⟩,⟨Z1373,(R Z5058 u84 84),Z1373,Z1373⟩,⟨(R u108 Z2225 108),Z5702,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7125,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z780 u14 14),Z4642,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1614,(R Z5190 u84 84),Z1614,Z1614⟩,⟨(R u127 Z2443 127),(R (R Z6443 u52 52) u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3443,Z7265,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z166,Z3760,(R (R Z7499 u52 52) u116 116),Z166⟩,⟨Z1072,(R Z4847 u76 76),Z1072,Z1072⟩,⟨Z1857,Z5474,Z1857,Z1857⟩,⟨Z2744,Z6820,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z367 71),(R Z3990 u76 76),(R (R Z7680 u52 52) u116 116),(R u71 Z367 71)⟩,⟨Z1205,(R Z4974 u14 14),Z1205,Z1205⟩,⟨Z2074,Z5591,Z2074,Z2074⟩,⟨Z2914,Z6965,Z2914,Z2914⟩⟩,⟨⟨Z635,Z4244,Z635,Z635⟩,⟨Z1427,(R Z5096 u84 84),Z1427,Z1427⟩,⟨Z2295,Z5811,Z2295,Z2295⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7162,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z810 u76 76),Z4722,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1668 1),Z5231,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2489,Z6653,Z2489,Z2489⟩,⟨Z3512,(R (R Z7305 u52 52) u116 116),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,Z7385,(R u65 Z27 65)⟩,⟨Z897,(R (R Z4759 u76 76) u84 84),Z897,Z897⟩,⟨Z1741,Z5282,Z1741,Z1741⟩,⟨(R u121 Z2551 121),Z6748,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z290,Z3823,(R (R Z7550 u52 52) u116 116),Z290⟩,⟨Z1106,(R Z4899 u76 76),Z1106,Z1106⟩,⟨(R u38 Z1933 38),Z5503,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u62 Z2787 62),Z6858,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4064 u14 14),(R (R (R Z7739 u28 28) u52 52) u116 116),(R (R Z461 u14 14) u26 26)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5000 u14 14),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5640,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u57 Z2948 57),(R (R Z7025 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4412,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5130 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z5864,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,Z7203,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R Z7434 u28 28),(R u1 Z43 1)⟩,⟨Z961,(R Z4782 u76 76),Z961,Z961⟩,⟨Z1787,Z5304,Z1787,Z1787⟩,⟨Z2613,Z6770,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R Z7591 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z4923 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z5530,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2848,Z6893,Z2848,Z2848⟩⟩,⟨⟨Z515,(R Z4114 u14 14),(R (R (R Z7768 u28 28) u52 52) u116 116),Z515⟩,⟨Z1355,(R Z5039 u14 14),Z1355,Z1355⟩,⟨(R Z2210 u44 44),Z5684,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3034 57),Z7074,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4486,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1583 127),(R Z5172 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2423,Z6269,Z2423,Z2423⟩,⟨Z3388,Z7242,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,Z7474,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z4830 u76 76),Z1038,Z1038⟩,⟨Z1822,Z5437,Z1822,Z1822⟩,⟨Z2659,Z6800,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z339 7),(R Z3895 u76 76),Z7637,(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z4959 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,Z5570,Z2035,Z2035⟩,⟨(R u127 Z2866 127),Z6920,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z599,(R Z4178 u84 84),Z7824,Z599⟩,⟨Z1377,(R Z5064 u84 84),Z1377,Z1377⟩,⟨Z2241,Z5793,Z2241,Z2241⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z787,Z4662,Z787,Z787⟩,⟨(R (R Z1631 u28 28) u64 64),Z5214,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,(R Z6493 u28 28),Z2454,Z2454⟩,⟨Z3469,Z7272,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3775,(R (R Z7510 u52 52) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1076,(R Z4874 u76 76),Z1076,Z1076⟩,⟨Z1871,Z5478,Z1871,Z1871⟩,⟨Z2757,(R (R Z6827 u52 52) u116 116),Z2757,Z2757⟩⟩,⟨⟨Z386,(R Z4002 u76 76),(R (R (R Z7695 u28 28) u52 52) u116 116),Z386⟩,⟨Z1217,(R Z4979 u14 14),Z1217,Z1217⟩,⟨(R Z2078 u102 102),Z5595,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2928 u128 128),(R Z6982 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z647,Z4322,Z647,Z647⟩,⟨Z1449,(R Z5102 u84 84),Z1449,Z1449⟩,⟨Z2308,Z5819,Z2308,Z2308⟩,⟨(R u127 Z3257 127),Z7174,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4737 u14 14) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1680,Z5239,Z1680,Z1680⟩,⟨(R u108 Z2498 108),(R (R Z6711 u52 52) u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3521,Z7311,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38761 ok38761)
