import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s33541 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144030862041055243) (lf 7674755344256643710998) (lf 90117)) (node (lf 88859811120682653817520134) (lf 918828887084433452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13691871426) (lf 119854821228616) (lf 13691871426) (lf 13691871426)) (node (lf 925741) (lf 1103473179177041956) (lf 925741) (lf 925741))) (node (node (lf 1155085) (lf 8265060162915189489688) (lf 8191264204709729747014) (lf 1155085)) (node (lf 26941055131685) (lf 8855392017465150701620) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 119854821310554) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800663) (lf 1103489673596534846) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230218758660702340) (lf 1144019868938387484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 8855419040162426601526) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1103509461182251016) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7453115184498247565320) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 105564391424040) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 963882483328925772) (lf 15235375299) (lf 15235375299)) (node (lf 13134550210374361710628) (lf 1130488178931875862) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490133) (lf 8781623031379431981064) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 702645111464624152) (lf 909818389160312864) (lf 1597587)) (node (lf 3288670247) (lf 9371927868729675431980) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 131948912394312) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 1103500666968145956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385035) (lf 9371927857734559154200) (lf 8781695136252470034526) (lf 385035)) (node (lf 4228259887) (lf 98964100382772) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151126) (lf 1080987063925211232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16779215068) (lf 1103496271069052996) (lf 16779215068) (lf 16779215068))) (node (node (lf 118209782145171) (lf 9371927859933582409756) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405152774043533336) (lf 105565599105082) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 15101304989) (lf 1130496974353940492) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 8191029983444245594120) (lf 3309863) (lf 3309863))) (node (node (lf 1827007) (lf 918826689671823400) (lf 1827007) (lf 1827007)) (node (lf 116561924366468) (lf 1035945574925123670) (lf 116561924366468) (lf 116561924366468)) (node (lf 127008828350631) (lf 1130517865746268182) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375461) (lf 7674539165976971395084) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074084997) (lf 864790094702608408) (lf 8560054953404329705510) (lf 11074084997)) (node (lf 97318121824421) (lf 7896026217641687826484) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712209) (lf 1080976068808933452) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 1103496269055787046) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812111379) (lf 8264898035527627112476) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 954868686333313078) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 1144046255204139120) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 1130534361642156102) (lf 3285391) (lf 3285391))) (node (node (lf 5972893717) (lf 774711499716657192) (lf 5972893717) (lf 5972893717)) (node (lf 1432179320012849198) (lf 8486421110491804434490) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101321435) (lf 1130531059214909452) (lf 15101321435) (lf 15101321435)) (node (lf 3359035) (lf 1044909887320227848) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 1035920280117870632) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 12885885028) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 1130511268944838682) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424633) (lf 7674755338759085572108) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40134926016521) (lf 105563317633048) (lf 8560262121186212380714) (lf 40134926016521)) (node (lf 1400875) (lf 1144019870549000244) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 981902374564741206) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 1130522265135022122) (lf 2023651) (lf 2023651))) (node (node (lf 86321931657363) (lf 7527091322972686172188) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824099) (lf 100063611781174) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 1130496974085505032) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 1103509466550960216) (lf 3162383) (lf 3162383))) (node (node (lf 32437539397651) (lf 8264961092519480180776) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953567408) (lf 8855473085556978401338) (lf 12953567408) (lf 12953567408)) (node (lf 123710025179345) (lf 1103486372243030036) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293511) (lf 7453367386077380771848) (lf 3293511) (lf 3293511))) (node (node (lf 95119098552453) (lf 819749696892747820) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 1008922871206674504) (lf 57729796874249) (lf 57729796874249)) (node (lf 131957033582760) (lf 138001460477984) (lf 131957033582760) (lf 131957033582760)) (node (lf 981879282806915079) (lf 8560262109091584475156) (lf 981879282806915079) (lf 981879282806915079))))) (node (node (node (node (lf 286727) (lf 1144034160575987723) (lf 747682203089240090) (lf 286727)) (node (lf 127005875314855) (lf 918828888695078956) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 1080987063388209224) (lf 1679437) (lf 1679437)) (node (lf 13429734147099646853164) (lf 1103478676735262756) (lf 13429734147099646853164) (lf 13429734147099646853164))) (node (node (lf 81000834017446539126980612) (lf 7896161310237346398232) (lf 8560262136579375169606) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 963869283418030132) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 9371981937213971415130) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783959) (lf 1103496270666399806) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256632912558071889926) (lf 1080949679992668188) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1107986125593821334) (lf 1035927976699265078) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558295504352788506) (lf 1103463281961631756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375389) (lf 8781280757807751200776) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 918826688061177896) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 1080976073640771660) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 1130493676490096662) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 5682263784414951669772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 864783497632743448) (lf 1071947978161569824) (lf 872488965)) (node (lf 7046766631) (lf 94565114347564) (lf 7046766631) (lf 7046766631)) (node (lf 990904631520952460) (lf 1144046255204073544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139654084813030) (lf 1130531060825522212) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1140957193) (lf 83569998069784) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 98964100431924) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881991) (lf 131948912394340) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884563509310) (lf 1130525565414785092) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143619768341) (lf 85769021325340) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629402) (lf 1008911882130292794) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8265136760400524181660) (lf 1103489670241091596) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260715) (lf 6125012661583527231496) (lf 3260715) (lf 3260715))) (node (node (lf 10625756950164750401552) (lf 7896161319033439420456) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217785703672605851654) (lf 1144031965982212182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 1103509462121775126) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342701) (lf 765688905285763084) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13221601413) (lf 810731502924365848) (lf 7969876236634862157862) (lf 13221601413)) (node (lf 128104984289447) (lf 837768493851426868) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192781) (lf 8855401042256591503444) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124957360) (lf 1103509463195516966) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12013707411) (lf 6641602571436743295004) (lf 12013707411) (lf 12013707411)) (node (lf 131954281685164) (lf 105565330898998) (lf 131954281685164) (lf 131954281685164)) (node (lf 48934106603545) (lf 1130484879457419272) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 1130525565817438282) (lf 3514795) (lf 3514795))) (node (node (lf 5972893705) (lf 774711501998358568) (lf 5972893705) (lf 5972893705)) (node (lf 106115691405495) (lf 8265105217603160948794) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202699612375) (lf 1130485979774369812) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522875) (lf 6272640657369000624136) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 8855473075661373751336) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 131954281152618) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642341) (lf 1130522264061280282) (lf 66528037642341) (lf 66528037642341)) (node (lf 3187075) (lf 675621310113693716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605864921497911300) (lf 105563317796888) (lf 7674737355146901635140) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 98962757976116) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 9371954913417183887446) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 1130534359763107882) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283283) (lf 819740902141902876) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 9371864823832450269238) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426767385) (lf 1103489669972656136) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 1130531064717836382) (lf 3293455) (lf 3293455))) (node (node (lf 10404224881745549475850) (lf 864793394311282728) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1597507) (lf 112163071557704) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 1103490770289606676) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195211) (lf 7674737322161552801800) (lf 3195211) (lf 3195211))) (node (node (lf 774711505958748292) (lf 9371765739143089799212) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 50033081294923) (lf 116556286296136) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960547) (lf 134703730999328) (lf 7449960547) (lf 7449960547)) (node (lf 105565330522123) (lf 1044917583901622294) (lf 105565330522123) (lf 105565330522123))))) (node (node (node (node (lf 286739) (lf 131948912394251) (lf 7453232287984164061210) (lf 286739)) (node (lf 1035927981128999074) (lf 954857687056285740) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388872717) (lf 7114358856) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 1103489671851704356) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 94568470126724) (lf 8855392002071987912728) (lf 8781587038866296668234) (lf 94568470126724)) (node (lf 95119232770189) (lf 8855419039062914973748) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 9372026973210245202010) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 1130525565012131902) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044238889312262) (lf 9371864809538799108124) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8120623157) (lf 1035927976967716918) (lf 8120623157) (lf 8120623157)) (node (lf 9224371956933029675162) (lf 1103466580496564236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277089) (lf 7969660047360073564168) (lf 3277089) (lf 3277089))) (node (node (lf 120956816408716) (lf 1035920280117641256) (lf 120956816408716) (lf 120956816408716)) (node (lf 97926681079912863791333380) (lf 116561118265428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214755541699262988326) (lf 1130500273559961622) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539291) (lf 7231799293808627335180) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 8264898033328603856920) (lf 999906875724562464) (lf 1409392645)) (node (lf 57727649128485) (lf 1035922479409578028) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 1008918474770874444) (lf 6376005711) (lf 6376005711)) (node (lf 17047609574) (lf 1130500274633703462) (lf 17047609574) (lf 17047609574))) (node (node (lf 2214731785) (lf 1080947481506611224) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 837769591081353270) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1144046255204073572) (lf 119311441649815) (lf 119311441649815)) (node (lf 1148555360443547838) (lf 1130514570432561222) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214797335) (lf 1035913684256079900) (lf 2214797335) (lf 2214797335)) (node (lf 102816351084699) (lf 105565599498298) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 1103492968776024076) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 747672307484590088) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 963862686348263464) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 1080983770222166106) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266164902) (lf 137999044313114) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 1044912086343483404) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 8855256894083166552088) (lf 7969930279830390702118) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 963875885453852724) (lf 128104447385737) (lf 128104447385737)) (node (lf 101553901350691461298487312) (lf 1008922872817385556) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 679987) (lf 1130500274902138922) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 8043555121041219354652) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 105565331062838) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 1130488177992351752) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 1103500669920936016) (lf 3260681) (lf 3260681))) (node (node (lf 119307280490633) (lf 7896017203845363302440) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200686117047) (lf 8855419042361449857082) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 137998641659924) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7674593206973476683784) (lf 3350935) (lf 3350935))) (node (node (lf 55528894308389) (lf 1144006672785424424) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852101) (lf 1144046259633373296) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738601) (lf 1130534358689366042) (lf 66527500738601) (lf 66527500738601)) (node (lf 3383707) (lf 936830091722489876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92369178402948) (lf 963853888912949272) (lf 7969930296323065118788) (lf 92369178402948)) (node (lf 90068884532267569981440010) (lf 98964100153396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134419) (lf 1080981565830152278) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 1130512369932877872) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235077) (lf 8264979100320919928860) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098977826827436180) (lf 954863184614424630) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622493337) (lf 1103492968507588616) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227925) (lf 5460866824533992112136) (lf 3227925) (lf 3227925))) (node (node (lf 12550643867) (lf 105564391145512) (lf 12550643867) (lf 12550643867)) (node (lf 13356277955) (lf 123158187999304) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 1130517865612050452) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 7674755336560062316552) (lf 3178833) (lf 3178833))) (node (node (lf 1368103) (lf 837764095804915756) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1035945568885194824) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 134704670638112) (lf 61030076604459) (lf 61030076604459)) (node (lf 1008908577555300359) (lf 8560036930209727168534) (lf 1008908577555300359) (lf 1008908577555300359))))) (node (node (node (node (lf 1204357) (lf 6346382606463792283672) (lf 8781650062872800903194) (lf 1204357)) (node (lf 26940786663461) (lf 9371909854331165917228) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849541) (lf 126450951569480) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438324327) (lf 1103492970386636836) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139275) (lf 963853890255241240) (lf 8560289163674697580624) (lf 139275)) (node (lf 95119165653132) (lf 1008905280631341108) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232775720983) (lf 8855473106447699329120) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056411) (lf 1103490773510832196) (lf 2056411) (lf 2056411))) (node (node (lf 12282175639) (lf 963856090218020892) (lf 12282175639) (lf 12282175639)) (node (lf 3557105689) (lf 100063612059702) (lf 3557105689) (lf 3557105689)) (node (lf 14832853197) (lf 1103472078054785036) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 7305586267904576503816) (lf 3162407) (lf 3162407))) (node (node (lf 1564827) (lf 1144006672785145896) (lf 1564827) (lf 1564827)) (node (lf 954875284410613892) (lf 1144030866470584404) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777095) (lf 1130511268676403222) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408225) (lf 6125012663782550487052) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 756688308335345688) (lf 1044949469739221024) (lf 4630683653)) (node (lf 3288670217) (lf 1080958476622889004) (lf 3288670217) (lf 3288670217)) (node (lf 7449731147) (lf 1035940072535146572) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913457) (lf 1130511269750145062) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436088337) (lf 864783497901178908) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 837769593363054646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571222) (lf 1144040757646000230) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 1130525565549002822) (lf 3195139) (lf 3195139))) (node (node (lf 5972893719) (lf 1144000075715657756) (lf 5972893719) (lf 5972893719)) (node (lf 1126002723126591642) (lf 102261292859450) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12913153249393756520526) (lf 1103500665357533196) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178809) (lf 909801896485847048) (lf 3178809) (lf 3178809))) (node (node (lf 11476967587) (lf 8265123222106065813544) (lf 11476967587) (lf 11476967587)) (node (lf 15436792007) (lf 123158188195936) (lf 15436792007) (lf 15436792007)) (node (lf 66527500755045) (lf 1130496975293464602) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506547) (lf 7453250294686092181516) (lf 3506547) (lf 3506547)))) (node (node (node (lf 581639) (lf 954868684320047128) (lf 8560289140584953397286) (lf 581639)) (node (lf 8560081976655523119240) (lf 1035933479491911732) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15034097868) (lf 1080980466318524500) (lf 15034097868) (lf 15034097868)) (node (lf 2007267) (lf 1130512369530224682) (lf 2007267) (lf 2007267))) (node (node (lf 46731190509573) (lf 7527082315773431414812) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170899) (lf 100062269603894) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 1130493675550572552) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 1130531063778312272) (lf 3195149) (lf 3195149))) (node (node (lf 972861642219094152) (lf 864791195287994408) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325179) (lf 9371954898024021098554) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 1130494775867523092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162439) (lf 7969759126551875895304) (lf 3162439) (lf 3162439))) (node (node (lf 95119098552483) (lf 810742497637990444) (lf 95119098552483) (lf 95119098552483)) (node (lf 48933166948361) (lf 112157300195400) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 137999849668640) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539327) (lf 7969876226739257507860) (lf 3539327) (lf 3539327)))) (node (node (node (lf 106507) (lf 83569997840408) (lf 8560262135479863541828) (lf 106507)) (node (lf 12483657899) (lf 7896161325630509187124) (lf 12483657899) (lf 12483657899)) (node (lf 48933972369429) (lf 1008926170412744794) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 1103500667773452336) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283269) (lf 105563586068508) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309015) (lf 963870383869182006) (lf 4228309015) (lf 4228309015)) (node (lf 119311374647448) (lf 1103500665089097736) (lf 119311374647448) (lf 119311374647448)) (node (lf 3277079) (lf 6124949611188743929864) (lf 3277079) (lf 3277079))) (node (node (lf 14698373275) (lf 981890283158061096) (lf 14698373275) (lf 14698373275)) (node (lf 13624729795) (lf 131954281152584) (lf 13624729795) (lf 13624729795)) (node (lf 6778806341) (lf 1103509461987557396) (lf 6778806341) (lf 6778806341)) (node (lf 3375445) (lf 8560226073697495678984) (lf 3375445) (lf 3375445))) (node (node (lf 30239724199971) (lf 105564659810348) (lf 30239724199971) (lf 30239724199971)) (node (lf 99740291233317385855918090) (lf 1008926169741606984) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 876621) (lf 134705744511008) (lf 876621) (lf 876621)) (node (lf 12885770247) (lf 7674728322658879438870) (lf 12885770247) (lf 12885770247)))))) (node (node (node (node (node (lf 155653) (lf 1008923970718318603) (lf 7969930271034297679894) (lf 155653)) (node (lf 88859811120685952419553286) (lf 94564711465004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14631403723) (lf 1144034160575987784) (lf 14631403723) (lf 14631403723)) (node (lf 827469) (lf 1130494776941264932) (lf 827469) (lf 827469))) (node (node (lf 42334217805837) (lf 918817893981454360) (lf 8560199086184591867974) (lf 42334217805837)) (node (lf 26941055131661) (lf 954862085102796852) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522401300) (lf 1035947768177016922) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800631) (lf 1130511271360757822) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957683957892) (lf 918820090991411228) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855784546461073558) (lf 9371927874227233570870) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558297154224275530) (lf 1130531058946473992) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 7674476113383164837896) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 1080969474960392232) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 981896881838440524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 134700240994326) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 8560289124092278980616) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597603) (lf 702645111867277336) (lf 936839987327189024) (lf 1597603)) (node (lf 26940786663433) (lf 1008900881242652716) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769924) (lf 8053932104) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110620845065368920025317422) (lf 1103503965503078436) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647179) (lf 8855446045267516456984) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 1035926877456089140) (lf 7449485359) (lf 7449485359)) (node (lf 103367511405016791359471638) (lf 9372026976508780085344) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438225983) (lf 1130517868833275972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14429905047) (lf 1008892085149630492) (lf 14429905047) (lf 14429905047)) (node (lf 1405189058061565976) (lf 918839889582719034) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 14832804045) (lf 1130500272888872972) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 8559964864919107715080) (lf 3162411) (lf 3162411))) (node (node (lf 122058542629014) (lf 918826690074476584) (lf 122058542629014) (lf 122058542629014)) (node (lf 1630279) (lf 117660629942358) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 1103500666028621846) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391845) (lf 7969687071156861091852) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 810731500642664472) (lf 7305793449980110340134) (lf 13221568645)) (node (lf 92919941079177) (lf 819754094939258932) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 8265105231896812109908) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 1130517866820010022) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 756690506016423964) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607913) (lf 963875885588070454) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348821) (lf 1103458883646619656) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 1103496271471706186) (lf 3293443) (lf 3293443))) (node (node (lf 2214797321) (lf 7527046293573482151976) (lf 2214797321) (lf 2214797321)) (node (lf 1432213954964701230) (lf 918836585679126586) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 140202833862871) (lf 1103512759985618956) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391803) (lf 1071931485487104008) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 92366091092008) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 139650862661732) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 1130512368456482842) (lf 66527500755017) (lf 66527500755017)) (node (lf 3449251) (lf 8781559983183671934988) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926082057) (lf 1035933477612863512) (lf 8560289142783976652842) (lf 40134926082057)) (node (lf 32438747504683) (lf 954862082686779444) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107619411) (lf 9371927891819419615318) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1130525563669954602) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190675) (lf 8043600157037493141532) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 918834386253217846) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 1130500272620437512) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 1103512765085892696) (lf 3211535) (lf 3211535))) (node (node (lf 50029725442067) (lf 819747498272145448) (lf 50029725442067) (lf 50029725442067)) (node (lf 1581246) (lf 9371981919621785370682) (lf 1581246) (lf 1581246)) (node (lf 123709890961617) (lf 1130507970007253012) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342663) (lf 7674728314962298044424) (lf 3342663) (lf 3342663))) (node (node (lf 99517145063557) (lf 819749697295401004) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745161) (lf 116554944118856) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638249640) (lf 134703328296992) (lf 15638249640) (lf 15638249640)) (node (lf 1008905279020367883) (lf 747680004065984534) (lf 1008905279020367883) (lf 1008905279020367883))))) (node (node (node (node (lf 548871) (lf 123152416636939) (lf 936833390257373210) (lf 548871)) (node (lf 127005875298467) (lf 918828889097732140) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 123153356161096) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1130500274499485732) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136196747268) (lf 8265096191712208519192) (lf 8560289158177139441734) (lf 81000834017453136196747268)) (node (lf 3288703013) (lf 8855401024664405458996) (lf 3288703013) (lf 3288703013)) (node (lf 9003002018649834406084) (lf 1080983764853407834) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 1130517868430622782) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777027746147745798) (lf 85769960620060) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974220062870) (lf 100062672486454) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245001371) (lf 1130484879725854732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 5534689829625983565832) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230805) (lf 954855485617012776) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042054213) (lf 112163071918156) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1103473178237517846) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 6124985642184786214924) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 756688305114120216) (lf 891820483057057824) (lf 1409359877)) (node (lf 57727112241161) (lf 1080958476085919788) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989720716) (lf 954875279242330188) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16108085478) (lf 1103512761596231716) (lf 16108085478) (lf 16108085478))) (node (node (lf 2214731789) (lf 1080947480969642008) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 1144013269855191092) (lf 4228243495) (lf 4228243495)) (node (lf 135804653084887) (lf 8053932132) (lf 135804653084887) (lf 135804653084887)) (node (lf 140203773386943) (lf 1103509465208782916) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 13745439023113) (lf 1080949679992897564) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414162721943142426) (lf 1035933479894564922) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 1130511268005314572) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 6272586614173472079880) (lf 3309867) (lf 3309867))) (node (node (lf 1297089471455625232) (lf 954855486690852904) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217821732469624815622) (lf 1008926176184107098) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 1130531059885998102) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211631) (lf 882782497342226444) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11074183301) (lf 810731503863889944) (lf 7674737338654227218470) (lf 11074183301)) (node (lf 128104447402121) (lf 105565196451892) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192777) (lf 963886876543598676) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124760752) (lf 1130531060959739942) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161191059) (lf 864785696924467228) (lf 14161191059) (lf 14161191059)) (node (lf 131954281685160) (lf 1035933479626129462) (lf 131954281685160) (lf 131954281685160)) (node (lf 53332287348809) (lf 1103464381204840456) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 1103509465611436106) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 864790095776350248) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575611) (lf 8265123232001670463546) (lf 12953575611) (lf 12953575611)) (node (lf 14967070935) (lf 1103466581033435156) (lf 14967070935) (lf 14967070935)) (node (lf 3244351) (lf 7231871349203642138632) (lf 3244351) (lf 3244351))) (node (node (lf 55528088969251) (lf 1035920281325846568) (lf 55528088969251) (lf 55528088969251)) (node (lf 57730333745223) (lf 12885885034) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454227529) (lf 1130525562596212762) (lf 62129454227529) (lf 62129454227529)) (node (lf 3219847) (lf 6125012668180596998164) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605869319544422404) (lf 1144019868669952024) (lf 7969885260326791331908) (lf 79791760605869319544422404)) (node (lf 90067113590792198824411146) (lf 1035926877187407924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 117654858530902) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 1130507971886301232) (lf 2056371) (lf 2056371))) (node (node (lf 99516339658901) (lf 837755297430192156) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 8265096208204882935862) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 1130511267736879112) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326223) (lf 1130534363252768862) (lf 3326223) (lf 3326223))) (node (node (lf 10404368996933625331722) (lf 7896044225443127574568) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4765294659) (lf 116561118134344) (lf 4765294659) (lf 4765294659)) (node (lf 123709823844560) (lf 1130512368053829652) (lf 123709823844560) (lf 123709823844560)) (node (lf 3244363) (lf 7969885227341442498568) (lf 3244363) (lf 3244363))) (node (node (lf 810740302977712260) (lf 864793394579718188) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 50032947060803) (lf 981902372551442504) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960523) (lf 138002265882656) (lf 7449960523) (lf 7449960523)) (node (lf 1144014369366392843) (lf 6272640665065582018582) (lf 1144014369366392843) (lf 1144014369366392843))))) (node (node (node (node (lf 548883) (lf 8053932043) (lf 7674593216869081333786) (lf 548883)) (node (lf 126456052383911) (lf 8043744281021662281772) (lf 126456052383911) (lf 126456052383911)) (node (lf 114912724082885) (lf 131948912345160) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929839) (lf 1130511269615927332) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112160656171140) (lf 954846691940007960) (lf 8560289160376162697290) (lf 112160656171140)) (node (lf 97318390243469) (lf 981883682867068980) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 123152416669792) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121032793) (lf 1103509464806129726) (lf 8121032793) (lf 8121032793))) (node (node (lf 10256777044238822162438) (lf 954848889621086236) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3691323417) (lf 8855473083357955145782) (lf 3691323417) (lf 3691323417)) (node (lf 9224362949183415074970) (lf 1130488178260787212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326241) (lf 675614713043927048) (lf 3326241) (lf 3326241))) (node (node (lf 990878240020267148) (lf 92366090862632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 116561118314580) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118569510) (lf 1103486372377247766) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3162463) (lf 7453160222693544607756) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483134469) (lf 756688306993168408) (lf 1044942872669356064) (lf 2483134469)) (node (lf 2751766537) (lf 1080958476085968940) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 112157300392012) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 1103486373450989606) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 6346436651858344083484) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672361) (lf 7527109351664846848054) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 126451891126374) (lf 122609976533143) (lf 122609976533143)) (node (lf 1148555359906676926) (lf 1103496271203270726) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 48930482233367) (lf 9371981903129110954012) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126004372998078634) (lf 1144019870951653434) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825498701911) (lf 1130514566540247052) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 765686706262507528) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 8855401018067335692328) (lf 2885984291) (lf 2885984291)) (node (lf 14362927298) (lf 1144034165005467738) (lf 14362927298) (lf 14362927298)) (node (lf 9076870067985174806694) (lf 1103472078994309146) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 7231871351402665394188) (lf 3359091) (lf 3359091)))) (node (node (node (lf 73735) (lf 7896044216647034552344) (lf 8560226090190170095654) (lf 73735)) (node (lf 128104984289417) (lf 981890283963367476) (lf 128104984289417) (lf 128104984289417)) (node (lf 101553901350691461298454544) (lf 116555346903124) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1666396739890462770) (lf 1130507971483648042) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 29139004497941) (lf 774704904525938716) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 1144019870683217974) (lf 12282405043) (lf 12282405043)) (node (lf 48934106505241) (lf 134699301470216) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 1130522267685158992) (lf 3293449) (lf 3293449))) (node (node (lf 84122707067016) (lf 810740298614734888) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114341567) (lf 9371927876426256826426) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018385) (lf 1103472078591655956) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 7969741112153366380552) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 1080956277599633448) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 139650862661752) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139051561) (lf 134701180551200) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408255) (lf 972858889278324756) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10201669764) (lf 1008889885857742872) (lf 8191291225207982391364) (lf 10201669764)) (node (lf 102815948431523) (lf 918833286741590068) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 117655798104150) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 1130514568956166192) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136316053) (lf 837755299711893532) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152566636692) (lf 963870382527004726) (lf 134152566636692) (lf 134152566636692)) (node (lf 123159866687700) (lf 1130514566271811592) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162391) (lf 5534653800828964536328) (lf 3162391) (lf 3162391))) (node (node (lf 14698127515) (lf 918839888374759464) (lf 14698127515) (lf 14698127515)) (node (lf 13624713411) (lf 12885721160) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1103500665894404116) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 7969903241739952013320) (lf 3211601) (lf 3211601))) (node (node (lf 30239321546787) (lf 105564659580972) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979607107) (lf 117654858416200) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355938164155175485482) (lf 138003205521440) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 102261695397895) (lf 8781397859094644441110) (lf 102261695397895) (lf 102261695397895))))) (node (node (node (node (lf 1335429) (lf 6862891440528599253016) (lf 765703198936973344) (lf 1335429)) (node (lf 2751782949) (lf 8265123224305089069100) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 1080990361923141704) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833871) (lf 1130514568150859812) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 139271) (lf 963853891194765336) (lf 8781695128555888640080) (lf 139271)) (node (lf 96768634421388) (lf 1035926877187637300) (lf 96768634421388) (lf 96768634421388)) (node (lf 48934106488855) (lf 9371981940512506298464) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 1130512371275055172) (lf 2056379) (lf 2056379))) (node (node (lf 14429659287) (lf 8486484144393913319452) (lf 14429659287) (lf 14429659287)) (node (lf 8120606761) (lf 1144014369366818870) (lf 8120606761) (lf 8120606761)) (node (lf 14832853149) (lf 1130493675819008012) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 7453160220494521352200) (lf 3211559) (lf 3211559))) (node (node (lf 1826971) (lf 7822338313941447966760) (lf 1826971) (lf 1826971)) (node (lf 112163408068740) (lf 981902379396579414) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407277777063) (lf 1130512368188047382) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440993) (lf 6272586616372495335436) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 7895981166252251250712) (lf 1044953867785797664) (lf 4630814725)) (node (lf 7046832169) (lf 864791196093300788) (lf 7046832169) (lf 7046832169)) (node (lf 6375989319) (lf 9371981929517390020684) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 1103490771497566246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 756690504137375772) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 8855274924974350483510) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076770979996205891734) (lf 131949449314410) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 1103509465343000646) (lf 3219847) (lf 3219847))) (node (node (lf 18143619751945) (lf 1080949680529866780) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 102261695512634) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026382) (lf 1103503963892465676) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3227961) (lf 936823494652723208) (lf 3227961) (lf 3227961))) (node (node (lf 12013838499) (lf 981877084857778216) (lf 12013838499) (lf 12013838499)) (node (lf 126458200121538) (lf 126456722931812) (lf 126458200121538) (lf 126458200121538)) (node (lf 57731273498697) (lf 1130500273828397082) (lf 57731273498697) (lf 57731273498697)) (node (lf 3252619) (lf 7674611223571009454092) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 963875883574804504) (lf 8781695105466144456742) (lf 1122313)) (node (lf 1044928033423917192) (lf 105565196730420) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16107839692) (lf 116556286476372) (lf 16107839692) (lf 16107839692)) (node (lf 2007251) (lf 1130514568553513002) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 810733701544968220) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 1035927976699035702) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332377) (lf 1103473177297993736) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 1103512764549021776) (lf 3244301) (lf 3244301))) (node (node (lf 118757524684936) (lf 7822239234749645635624) (lf 118757524684936) (lf 118757524684936)) (node (lf 17114325175) (lf 102261695742010) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457315920) (lf 1130496974890811412) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211591) (lf 8560054936911655288840) (lf 3211591) (lf 3211591))) (node (node (lf 99517145063587) (lf 810742498040643628) (lf 99517145063587) (lf 99517145063587)) (node (lf 57729259970569) (lf 112158239719496) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 134701583253536) (lf 66527500509225) (lf 66527500509225)) (node (lf 85769020735499) (lf 7969930269934786052116) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 221195) (lf 1080947480969412632) (lf 8560289157077627813956) (lf 221195)) (node (lf 102266125508770) (lf 8265096207105371308084) (lf 102266125508770) (lf 102266125508770)) (node (lf 46734814781461) (lf 9371954915616207143002) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 1130525564072607792) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641530511650192507012) (lf 105563586117660) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691307031) (lf 8265123229802647207990) (lf 3691307031) (lf 3691307031)) (node (lf 123159866687640) (lf 1130522262853320712) (lf 123159866687640) (lf 123159866687640)) (node (lf 3293463) (lf 6272523563778688778248) (lf 3293463) (lf 3293463))) (node (node (lf 981886983818403986) (lf 1008911880922333224) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161600707) (lf 12885885000) (lf 14161600707) (lf 14161600707)) (node (lf 7047258181) (lf 1103512760522489876) (lf 7047258181) (lf 7047258181)) (node (lf 3391829) (lf 8781587002582412951560) (lf 3391829) (lf 3391829))) (node (node (lf 56628540203047) (lf 105564659859500) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 119853479051336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 876589) (lf 138004279394336) (lf 876589) (lf 876589)) (node (lf 131954281152519) (lf 7969876227838769135638) (lf 131954281152519) (lf 131954281152519)))))) (node (node (node (node (node (lf 286725) (lf 119853881704455) (lf 8560226081394077073430) (lf 286725)) (node (lf 88859811120685952352403462) (lf 94565114118188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860459299010) (lf 123152013983816) (lf 119860459299010) (lf 119860459299010)) (node (lf 827437) (lf 1103475378200330276) (lf 827437) (lf 827437))) (node (node (lf 80999653353768227677749252) (lf 8855355973274968883224) (lf 7969930297422576746566) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 8265105214304626065460) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330785941) (lf 8855473103149164445786) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798679) (lf 1130512370872401982) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230220957885309060) (lf 1008892084880998428) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220161190) (lf 1008906380142968886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297154224275482) (lf 1103512759717183496) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 7969624018563054534664) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 105564391538728) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 112163071754316) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 137998775877654) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359063) (lf 8781650052977196253192) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106663500726404) (lf 8855139800492854706200) (lf 999890383049900064) (lf 106663500726404)) (node (lf 57727649128487) (lf 1008900881645305900) (lf 57727649128487) (lf 57727649128487)) (node (lf 936861435992506508) (lf 139646433312840) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735783) (lf 1130525563267301412) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 647215) (lf 1008889887468552216) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 9371981916323250487348) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215052822) (lf 1080990361923141732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1720444884563640414) (lf 1103500669115629636) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 963870386017198226) (lf 1008892085552283676) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1405189057927249944) (lf 963875885856505914) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 14832803997) (lf 1103486371706159116) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 8781325793804024987656) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777241) (lf 8855355982071061905448) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 1080981571198910550) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1130522263792844822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457383) (lf 8191048000041778364428) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000375941) (lf 7822230218754297856024) (lf 7453367402570055188518) (lf 10000375941)) (node (lf 128104447402149) (lf 819754095341912116) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395977) (lf 963886875201421396) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 1103500667102363686) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 756690506419077148) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944616) (lf 981890284097585206) (lf 105564995944616) (lf 105564995944616)) (node (lf 48934106603593) (lf 1130480481410842632) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 1130517869235929162) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233353) (lf 8264916056523206393896) (lf 48930482233353) (lf 48930482233353)) (node (lf 1432213954964668462) (lf 9371864826031473524794) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15101321431) (lf 1130534357749841932) (lf 15101321431) (lf 15101321431)) (node (lf 3440955) (lf 6125057697579801018376) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 1080956277062664232) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 126456722964582) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500754985) (lf 1130514567479771162) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473785) (lf 8560226075896518934540) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79790579942186610048679940) (lf 105563317682200) (lf 8560262124484747264048) (lf 79790579942186610048679940)) (node (lf 58827026571307) (lf 963869282075738164) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430150867) (lf 1008923971389489238) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 1103509463463952426) (lf 2023603) (lf 2023603))) (node (node (lf 117108257235091) (lf 8486322014807327686684) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187605) (lf 8486421108292781178934) (lf 3557187605) (lf 3557187605)) (node (lf 53332287234073) (lf 1103486371437723656) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 1130534362850115672) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 8855256902879259574312) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953567408) (lf 1080966172667363386) (lf 12953567408) (lf 12953567408)) (node (lf 123709958095064) (lf 1103489670777962516) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457353) (lf 7969876220142187741192) (lf 3457353) (lf 3457353))) (node (node (lf 99517413499013) (lf 8855256905078282829868) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485861384) (lf 116555346772040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131957033582760) (lf 138001863180320) (lf 131957033582760) (lf 131957033582760)) (node (lf 98963160465419) (lf 972859988789952534) (lf 98963160465419) (lf 98963160465419))))) (node (node (node (node (lf 286731) (lf 7114358795) (lf 972862187813208090) (lf 286731)) (node (lf 100066833784994) (lf 8855355984270085161004) (lf 100066833784994) (lf 100066833784994)) (node (lf 44535388921869) (lf 1144037459110920264) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 1103486373316771876) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552835717) (lf 954846690597830680) (lf 8781695123058330501190) (lf 112711552835717)) (node (lf 97318390292645) (lf 963869284357554228) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 119854821359706) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 1103500668712976446) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044238889312274) (lf 918820093004709916) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 9076653868811560468630) (lf 1080963973644058678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1103464381473275916) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 5682263782215928414216) (lf 3211553) (lf 3211553))) (node (node (lf 121506572181645) (lf 963862685005971496) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 963886881375436884) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1130494776001740822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 7969660049559096819724) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 7822176175558769311768) (lf 936856480001851424) (lf 2483101701)) (node (lf 3288670245) (lf 94566053871660) (lf 3288670245) (lf 3288670245)) (node (lf 5436465227) (lf 8043744298613848326220) (lf 5436465227) (lf 5436465227)) (node (lf 17047617775) (lf 1130534359360454692) (lf 17047617775) (lf 17047617775))) (node (node (lf 3288473613) (lf 83570937593880) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 1080962874669400116) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881943) (lf 139646433312868) (lf 122610110881943) (lf 122610110881943)) (node (lf 1148555360443678942) (lf 1103512763743715396) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1677910037) (lf 85769960849436) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276715) (lf 105565599383610) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 1103490769752735756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 7969687068957837836296) (lf 3178801) (lf 3178801))) (node (node (lf 10625756950164750401552) (lf 954855488033030184) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217821735768226848774) (lf 119859653148762) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8781695141208057757862) (lf 1130534358420930582) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3285391) (lf 909804095509102604) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 819738701776470040) (lf 8560181054193896308774) (lf 13221666949)) (node (lf 97318121808009) (lf 918839889180065844) (lf 97318121808009) (lf 97318121808009)) (node (lf 101553310987325458780586000) (lf 1008922871475208276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367650955440) (lf 1103512761730449446) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7748434236364146507923) (lf 774704902646890524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 105565330948150) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1130485978969063432) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 1130531063375659082) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507029) (lf 810740296735686696) (lf 119307280507029) (lf 119307280507029)) (node (lf 140200686117051) (lf 8486484160886587736122) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587351) (lf 1130488178797658132) (lf 17114587351) (lf 17114587351)) (node (lf 3277119) (lf 7305658325498614562824) (lf 3277119) (lf 3277119))) (node (node (lf 29140078370853) (lf 1080956277062713384) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 139650862661738) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227497) (lf 1103509462390210586) (lf 62129454227497) (lf 62129454227497)) (node (lf 3416479) (lf 7969687075554907602964) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014209030) (lf 918817891968155672) (lf 8560181070686570725444) (lf 79791760605869320014209030)) (node (lf 90068884478223274941366282) (lf 98963160629300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 1080981565830103126) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 1103489672657010736) (lf 1859795) (lf 1859795))) (node (node (lf 117108525703317) (lf 7527109337371195686940) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152566751396) (lf 954863183272247350) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311441764505) (lf 1103490769484300296) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178773) (lf 1103512766159634536) (lf 3178773) (lf 3178773))) (node (node (lf 10404369013426366930954) (lf 8264979106917989695528) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 5033730115) (lf 117660629778504) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 1130514567077117972) (lf 6913040483) (lf 6913040483)) (node (lf 3260747) (lf 8560181037701221892104) (lf 3260747) (lf 3260747))) (node (node (lf 810742502000967812) (lf 837764093523214380) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829040083011) (lf 1008923970718318664) (lf 58829040083011) (lf 58829040083011)) (node (lf 7449960491) (lf 134704133701664) (lf 7449960491) (lf 7449960491)) (node (lf 105565598990343) (lf 7453232285785140805654) (lf 105565598990343) (lf 105565598990343))))) (node (node (node (node (lf 548899) (lf 139646433312779) (lf 8560172040397571784730) (lf 548899)) (node (lf 126456052375714) (lf 8265105209906579554348) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301387) (lf 8053882952) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826572574823) (lf 1103490771363348516) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112161729912964) (lf 8043744270026546003992) (lf 8191327260602071187536) (lf 112161729912964)) (node (lf 96768634470564) (lf 1008905279289163828) (lf 96768634470564) (lf 96768634470564)) (node (lf 1761367) (lf 1080987063388242016) (lf 1761367) (lf 1761367)) (node (lf 1693419988264484952) (lf 1130531062570352702) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10268893331) (lf 954848890023739420) (lf 10268893331) (lf 10268893331)) (node (lf 8120623145) (lf 9371981917422762115126) (lf 8120623145) (lf 8120623145)) (node (lf 15101305051) (lf 134699569905676) (lf 15101305051) (lf 15101305051)) (node (lf 3178789) (lf 6124994647185017716744) (lf 3178789) (lf 3178789))) (node (node (lf 120956816359564) (lf 1080956277062434856) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289221) (lf 1080980471687282772) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 1130507970141470742) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277151) (lf 7674521151578461880332) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 756688307395821592) (lf 1044943972181000224) (lf 4630618117)) (node (lf 7046766629) (lf 94566053920812) (lf 7046766629) (lf 7046766629)) (node (lf 5302214727) (lf 1080976068271964236) (lf 5302214727) (lf 5302214727)) (node (lf 7584211049) (lf 1130507971215212582) (lf 7584211049) (lf 7584211049))) (node (node (lf 5435957257) (lf 6641584557038233780252) (lf 5435957257) (lf 5435957257)) (node (lf 11215841098488869093392) (lf 8043618185729653817398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571270) (lf 1144040757645885542) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 1130517868967493702) (lf 3162371) (lf 3162371))) (node (node (lf 1677910025) (lf 1080949679992946716) (lf 1677910025) (lf 1677910025)) (node (lf 1126004372998078618) (lf 918836583665827898) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451415) (lf 1103496267310956556) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391797) (lf 882780298318970888) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 963862687287787560) (lf 2886000675) (lf 2886000675)) (node (lf 15436669122) (lf 123158188032096) (lf 15436669122) (lf 15436669122)) (node (lf 1908841) (lf 1130493676758532122) (lf 1908841) (lf 1908841)) (node (lf 3391859) (lf 7674593209172499939340) (lf 3391859) (lf 3391859)))) (node (node (node (lf 188423) (lf 105563317403672) (lf 8191327237512327004198) (lf 188423)) (node (lf 792726454291169416) (lf 1008911881727639604) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353741) (lf 1080980466318475348) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 1103489672254357546) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 774704904928591900) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550840499) (lf 954863182198407222) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882073) (lf 137997836353544) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 1130525566220091472) (lf 3326217) (lf 3326217))) (node (node (lf 972861642219094152) (lf 8855247895680004816936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325111) (lf 1008908577824047162) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018337) (lf 1130493676355878932) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178821) (lf 8560036922513145774088) (lf 3178821) (lf 3178821))) (node (node (lf 88253503491431971867082756) (lf 9372026945722454507560) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 981896874993221704) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 137999715434528) (lf 66528037642313) (lf 66528037642313)) (node (lf 3441023) (lf 999880487445200916) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11275411588) (lf 83569595187224) (lf 8560226106682844512324) (lf 11275411588)) (node (lf 102266125508770) (lf 918833287144243252) (lf 102266125508770) (lf 102266125508770)) (node (lf 8043744303020015894674) (lf 1144031961552863318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007253) (lf 1103496269726875696) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626117) (lf 963875883843239964) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 963870382929657910) (lf 1499191) (lf 1499191)) (node (lf 1008925627905638552) (lf 1103496267042521096) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211543) (lf 5682227753418909384712) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 954868685393788968) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 126456722931784) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1103503964429336596) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 8560199052099731406856) (lf 3244369) (lf 3244369))) (node (node (lf 30239724216359) (lf 963875884916981804) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 117655797940296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925803) (lf 134705073340448) (lf 925803) (lf 925803)) (node (lf 12885721095) (lf 7305793441184017317910) (lf 12885721095) (lf 12885721095))))) (node (node (node (node (lf 1597573) (lf 864776900562878488) (lf 882796790993436704) (lf 1597573)) (node (lf 22542605918217) (lf 981879283478380588) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 126451891093576) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324303) (lf 1103496268921569316) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385041) (lf 9371909843336049639448) (lf 8560289168072744091736) (lf 385041)) (node (lf 3288719403) (lf 98963160858676) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 1080987063388291168) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056413) (lf 1103492972534120516) (lf 2056413) (lf 2056413))) (node (node (lf 118209782161559) (lf 981870487788011548) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120606745) (lf 1080963974181027894) (lf 8120606745) (lf 8120606745)) (node (lf 15101305045) (lf 1103473177566429196) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 7674521149379438624776) (lf 3227943) (lf 3227943))) (node (node (lf 1564823) (lf 7896125290236420390952) (lf 1564823) (lf 1564823)) (node (lf 116561454579844) (lf 1008923977160851542) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805324288199) (lf 1130514567211335702) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490145) (lf 7231817308207136849932) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 774702705905336344) (lf 8560036937906308562980) (lf 9463472261)) (node (lf 57727649128457) (lf 7527091336166825705524) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 1080976068272013388) (lf 7449731143) (lf 7449731143)) (node (lf 62129454063665) (lf 1130512369261789222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 7895963154052764991516) (lf 1204243) (lf 1204243)) (node (lf 106114751766697) (lf 9371783759039157452854) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061472918) (lf 1144046255204073578) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 1130531063107223622) (lf 3227907) (lf 3227907))) (node (node (lf 2214797333) (lf 6715389554328785485864) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705591) (lf 1080966172667084858) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382577635406) (lf 1130525561656688652) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3277113) (lf 972852292208558088) (lf 3277113) (lf 3277113))) (node (node (lf 15235063971) (lf 1008898682622050344) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 12885770340) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 1130507970409906202) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375481) (lf 7674728317161321299980) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13745036271621) (lf 981890282084319256) (lf 8560172049193664806954) (lf 13745036271621)) (node (lf 1044931881915957384) (lf 1080969475765698612) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16107962577) (lf 1080980466855444564) (lf 16107962577) (lf 16107962577)) (node (lf 2007219) (lf 1103496269324222506) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122309) (lf 6863008536317934354460) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 100062672257078) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 1130494775062216712) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 1130534362313244752) (lf 3260685) (lf 3260685))) (node (node (lf 118757524668552) (lf 7896026211044618059816) (lf 118757524668552) (lf 118757524668552)) (node (lf 1144019871287689398) (lf 102262635266106) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1585320401457315872) (lf 1103478675661520916) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227975) (lf 8781415865796572561416) (lf 3227975) (lf 3227975))) (node (node (lf 99517413499043) (lf 810742498980167724) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333810761) (lf 1144026463994478664) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404841) (lf 138000118136864) (lf 132506789404841) (lf 132506789404841)) (node (lf 1144000075715018763) (lf 8191291198819703324692) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 352267) (lf 83570937364504) (lf 8781695121958818873412) (lf 352267)) (node (lf 12483649698) (lf 954862083760619572) (lf 12483649698) (lf 12483649698)) (node (lf 48933972254741) (lf 119853881786458) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 1130531061630828592) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822122132367603810436) (lf 1080969474155085852) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307581975) (lf 8486484158687564480566) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866671256) (lf 1103503963624030216) (lf 123159866671256) (lf 123159866671256)) (node (lf 3326231) (lf 7231754255613330292744) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 105564391374888) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 139650862661704) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 1130534358286712852) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 8191327221019652587528) (lf 3424597) (lf 3424597))) (node (node (lf 88858040197222780681601030) (lf 105564659974188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410282221763) (lf 119853881704520) (lf 120410282221763) (lf 120410282221763)) (node (lf 925797) (lf 134706147213344) (lf 925797) (lf 925797)) (node (lf 139650862661643) (lf 8560172038198548529174) (lf 139650862661643) (lf 139650862661643)))))) (node (node (node (node (node (lf 548869) (lf 119853881704459) (lf 8560262110191096102934) (lf 548869)) (node (lf 100616656707747) (lf 94566053642284) (lf 100616656707747) (lf 100616656707747)) (node (lf 14631395522) (lf 123152416637000) (lf 14631395522) (lf 14631395522)) (node (lf 630829) (lf 1130496975964553252) (lf 630829) (lf 630829))) (node (node (lf 81000833945388945089052676) (lf 918817894920978456) (lf 8560226107782356140102) (lf 81000833945388945089052676)) (node (lf 3020251173) (lf 963869283015376948) (lf 3020251173) (lf 3020251173)) (node (lf 119311307415701) (lf 1035947769116541018) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 1130514569895690302) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 85768618442780) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 9371954895824997842998) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558297154224209946) (lf 1130534357481406472) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 8559919828922833928200) (lf 3293467) (lf 3293467))) (node (node (lf 1279038238836817932) (lf 1144019869743693864) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 112163071803468) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 1103472078725873686) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 8781695088973470040072) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 702645112806801432) (lf 1044926379994693664) (lf 1089541)) (node (lf 2751782921) (lf 1008900882584829996) (lf 2751782921) (lf 2751782921)) (node (lf 990906280989769868) (lf 131949449314376) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654084813030) (lf 1103509463061299236) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 9961593105863934033926) (lf 9371954879332323426328) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4228243499) (lf 1080962874132480052) (lf 4228243499) (lf 4228243499)) (node (lf 119311441748167) (lf 126451891093604) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640382) (lf 1103503967650562116) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1253401) (lf 1008892086491807772) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 981890284366020666) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1130507969470382092) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 693629111553441800) (lf 3244331) (lf 3244331))) (node (node (lf 1297054836503805968) (lf 918826691014000680) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 98530627489893313900199942) (lf 117660630057046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 1130525562327777302) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457387) (lf 747674506507845644) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 810731502521712664) (lf 7674728331454972461094) (lf 11074117765)) (node (lf 97318121824393) (lf 8855256909476329340980) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843418185) (lf 963886875604074580) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124957392) (lf 1130525563401519142) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10403094675) (lf 756690507358601244) (lf 10403094675) (lf 10403094675)) (node (lf 131953275011240) (lf 1008911881861857334) (lf 131953275011240) (lf 131953275011240)) (node (lf 66526426882133) (lf 1103463281693196296) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 1130522267282505802) (lf 3350935) (lf 3350935))) (node (node (lf 5972959257) (lf 774711501595705384) (lf 5972959257) (lf 5972959257)) (node (lf 11732696719070832541742) (lf 8043744288718243676218) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 17114603743) (lf 1103464382010146836) (lf 17114603743) (lf 17114603743)) (node (lf 3506491) (lf 8560027915313891016712) (lf 3506491) (lf 3506491))) (node (node (lf 15235113123) (lf 92367030616104) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 1080990367291932774) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273269289) (lf 1130517866014703642) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506553) (lf 8781587004781436207116) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760533807327459983364) (lf 1080969473886650392) (lf 8560226103384309628990) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 1008905279020531764) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 1008923972329013334) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 1130531061228175402) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626131) (lf 819740901202378780) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557072917) (lf 918834386655871030) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769369) (lf 1130507969201946632) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 1103509466953613406) (lf 3260687) (lf 3260687))) (node (node (lf 50031738707987) (lf 9371765736944066543656) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581232) (lf 1144016568390074426) (lf 1581232) (lf 1581232)) (node (lf 123709958095056) (lf 1130511268542185492) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162443) (lf 8560172030501967134728) (lf 3162443) (lf 3162443))) (node (node (lf 810742502202319010) (lf 819749698234925100) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1663051) (lf 1080980466318344264) (lf 1663051) (lf 1663051)) (node (lf 16108036264) (lf 138001997414432) (lf 16108036264) (lf 16108036264)) (node (lf 1144013269854748683) (lf 999881586956828694) (lf 1144013269854748683) (lf 1144013269854748683))))) (node (node (node (node (lf 548875) (lf 131948912345099) (lf 7231871359099246788634) (lf 548875)) (node (lf 126455112851618) (lf 954857686116761644) (lf 126455112851618) (lf 126455112851618)) (node (lf 42336231399437) (lf 126450683117640) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 1130507971080994852) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552966797) (lf 954846691000483864) (lf 8191291228506517274698) (lf 112711552966797)) (node (lf 97318390292621) (lf 981883681927544884) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 1144034160576118874) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 1130522266477199422) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546404981246148614) (lf 918820093944234012) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421737) (lf 100063612010550) (lf 3691421737) (lf 3691421737)) (node (lf 9224371956933029675210) (lf 1130485979237498892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244321) (lf 666607513789169672) (lf 3244321) (lf 3244321))) (node (node (lf 120956816408724) (lf 92365688209448) (lf 120956816408724) (lf 120956816408724)) (node (lf 97926090784102505085681668) (lf 1008922877649223764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1130496975025029142) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490139) (lf 5682272791614206427148) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 7895963151853741735960) (lf 972885277557686304) (lf 4630585349)) (node (lf 26940786647049) (lf 1144008871808630828) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 963882478497087564) (lf 5436465223) (lf 5436465223)) (node (lf 139654084813030) (lf 1130496976098770982) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 5435957261) (lf 83570937643032) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 864793395250806838) (lf 7449600047) (lf 7449600047)) (node (lf 135804250415303) (lf 131949449314404) (lf 135804250415303) (lf 135804250415303)) (node (lf 1148555360443678910) (lf 1130534361507938372) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 18143619768329) (lf 1035913683316555804) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 1080969476168351802) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 1130512367516958732) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 8781343808202534502408) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 8265105207707556298792) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 119859653197914) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 134700509429786) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309935) (lf 972854491231813644) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 819738702179123224) (lf 8560199068592405823526) (lf 13221798021)) (node (lf 128104984289445) (lf 954868686199095348) (lf 128104984289445) (lf 128104984289445)) (node (lf 101553901283135817486237712) (lf 1008922871877861460) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506722107568) (lf 1130534359494672422) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1220629) (lf 7895981168451274506268) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 1080969475899916342) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 1103466580228128776) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 1130534361910591562) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507017) (lf 7822230227550390878248) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575607) (lf 981886980462428218) (lf 12953575607) (lf 12953575607)) (node (lf 1144037465621479638) (lf 134700106776596) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3309887) (lf 7453232278088559411208) (lf 3309887) (lf 3309887))) (node (node (lf 55528357437477) (lf 92367030665256) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259986953) (lf 131954281218160) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 1130531060154433562) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359103) (lf 747678904554356756) (lf 3359103) (lf 3359103)))) (node (node (node (lf 92919001325701) (lf 954846689523990552) (lf 8560199085085080240196) (lf 92919001325701)) (node (lf 90068884532267570048622602) (lf 1080962874132201524) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134467) (lf 117655798054998) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 1130511270421233712) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190661) (lf 8043618171436002656284) (lf 99516071190661) (lf 99516071190661)) (node (lf 134152566751380) (lf 8855392018564662329398) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709622509721) (lf 1130512367248523272) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195157) (lf 1130534363923857512) (lf 3195157) (lf 3195157))) (node (node (lf 10404369013426299748362) (lf 837761896781660200) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5033746499) (lf 119859653066824) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 1103496267847827476) (lf 7181475939) (lf 7181475939)) (node (lf 3293515) (lf 8781541966586139164680) (lf 3293515) (lf 3293515))) (node (node (lf 810742502202318980) (lf 8043618180232095678508) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 58829979623499) (lf 117654455763016) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181262891) (lf 138002668584992) (lf 7181262891) (lf 7181262891)) (node (lf 105565598990347) (lf 7674593214670058078230) (lf 105565598990347) (lf 105565598990347))))) (node (node (node (node (lf 77978150488493595035746308) (lf 6198808653873847435288) (lf 8560226083593100328986) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 963864885371519020) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 139646433263688) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574799) (lf 1130512369127571492) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112161730035853) (lf 8265105198911463276568) (lf 8560262142076933308496) (lf 112161730035853)) (node (lf 96768634470540) (lf 1008905279691817012) (lf 96768634470540) (lf 96768634470540)) (node (lf 52232775721031) (lf 123153356193888) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089211) (lf 1130534361105285182) (lf 2089211) (lf 2089211))) (node (node (lf 100615582834835) (lf 954848890963263516) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120623129) (lf 1080963973644107830) (lf 8120623129) (lf 8120623129)) (node (lf 14832853205) (lf 137998104789004) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 7231799291609604079624) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 92367030386728) (lf 1269911) (lf 1269911)) (node (lf 116561924366530) (lf 116561118429268) (lf 116561924366530) (lf 116561924366530)) (node (lf 135805726957799) (lf 1103489670912180246) (lf 135805726957799) (lf 135805726957799)) (node (lf 3318163) (lf 693631310576697356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 8855193843688383250456) (lf 1044946171204288544) (lf 2483200005)) (node (lf 57727112224777) (lf 1144008871808679980) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 112158239916108) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913489) (lf 1103489671985922086) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288604689) (lf 6715371533333206204444) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 8486340043499488362550) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191327264458147414166) (lf 1080990362460094566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 1103500669249847366) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346057) (lf 85769960898588) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126004372998013082) (lf 981886979388538938) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825364451407) (lf 1130517865075179532) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522869) (lf 891787497707929608) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 9371909852132142661672) (lf 11208532131) (lf 11208532131)) (node (lf 126458200121538) (lf 123158188081248) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129454243941) (lf 1130494776270176282) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424627) (lf 7231889365801174908940) (lf 3424627) (lf 3424627)))) (node (node (node (lf 319495) (lf 918839887301017624) (lf 8560262118987189125158) (lf 319495)) (node (lf 1044931881915957412) (lf 105565196681268) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131956429430988) (lf 116556286427220) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056437) (lf 1130511270018580522) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 6715425576528734748700) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 1008906378532159542) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 1103472077786349576) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 1103509466014089296) (lf 3178765) (lf 3178765))) (node (node (lf 118757524684948) (lf 810740299956912168) (lf 118757524684948) (lf 118757524684948)) (node (lf 140200551866551) (lf 1008908578226700346) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 1103473178103300116) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 8781397851398063046664) (lf 3227973) (lf 3227973))) (node (node (lf 88255274378863047984037892) (lf 7527082324569524437036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 112156897542216) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642281) (lf 134701314785312) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506559) (lf 8191093040436098662420) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11275534473) (lf 1035911484024619032) (lf 8191327254005001420868) (lf 11275534473)) (node (lf 11544125602) (lf 8855355988668131672116) (lf 11544125602) (lf 11544125602)) (node (lf 1744981) (lf 1080981566367072342) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 1130517867491098672) (lf 2007221) (lf 2007221))) (node (node (lf 117110136348821) (lf 981890282352754716) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309031) (lf 8855401025763917086774) (lf 4228309031) (lf 4228309031)) (node (lf 1008925627905638552) (lf 1130517864806744072) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227927) (lf 630578716770140168) (lf 3227927) (lf 3227927))) (node (node (lf 14698111123) (lf 963875884648546344) (lf 14698111123) (lf 14698111123)) (node (lf 15235326147) (lf 12885770312) (lf 15235326147) (lf 15235326147)) (node (lf 7047258211) (lf 1130525562193559572) (lf 7047258211) (lf 7047258211)) (node (lf 3342673) (lf 7969930263337716285448) (lf 3342673) (lf 3342673))) (node (node (lf 56628540153895) (lf 981890283426496556) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 1144031961552699464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 876645) (lf 138003608223776) (lf 876645) (lf 876645)) (node (lf 12885721099) (lf 7453367393773962166294) (lf 12885721099) (lf 12885721099))))) (node (node (node (node (lf 1335443) (lf 8264843990133075312664) (lf 891803990382395424) (lf 1335443)) (node (lf 57727112241189) (lf 981879283881033772) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301381) (lf 1144040757645852744) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438324271) (lf 1130517866685792292) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647185) (lf 8265123213309972791320) (lf 8781695132953935151192) (lf 647185)) (node (lf 3288719399) (lf 1080962874132430900) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 123153356243040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007261) (lf 1130514570298343492) (lf 2007261) (lf 2007261))) (node (node (lf 12282159251) (lf 981870488727535644) (lf 12282159251) (lf 12282159251)) (node (lf 8120508441) (lf 9372026953419035902006) (lf 8120508441) (lf 8120508441)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 7969669054559328321544) (lf 3260711) (lf 3260711))) (node (node (lf 1826967) (lf 8043699242826365239336) (lf 1826967) (lf 1826967)) (node (lf 954875284410613892) (lf 117660629893206) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608413863) (lf 1103496267982045206) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 7305604284502109274124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 774702706844860440) (lf 8560262117887677497380) (lf 10000343173)) (node (lf 7046766601) (lf 7822239241346715402292) (lf 7046766601) (lf 7046766601)) (node (lf 7449862223) (lf 112158239965260) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074449) (lf 1130514568285077542) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 8043537106642709839900) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 918839889314283574) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798001593970114710) (lf 139646433427562) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3252619) (lf 1103512763877933126) (lf 3252619) (lf 3252619))) (node (node (lf 1677893641) (lf 864785697729773608) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705583) (lf 102262635036730) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862875) (lf 1103509461450686476) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309881) (lf 999873890375434248) (lf 3309881) (lf 3309881))) (node (node (lf 11476983971) (lf 1008898683561574440) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 131954281152612) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 1103489671180615706) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408249) (lf 8560172032700990390284) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134925950981) (lf 1008911879848591384) (lf 8560181056392919564330) (lf 40134925950981)) (node (lf 1044931881915941000) (lf 105565196845108) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5839167571) (lf 981902373625217110) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 1130517867088445482) (lf 2056439) (lf 2056439))) (node (node (lf 83417800140907063963435012) (lf 864791194482688028) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 1080963973643829302) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 1103475376321282056) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 1103503968992739416) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 8043600163634562908200) (lf 1269787) (lf 1269787)) (node (lf 12953567408) (lf 1035930175990972474) (lf 12953567408) (lf 12953567408)) (node (lf 123710025212121) (lf 1130500273425743892) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260743) (lf 7305793433487435923464) (lf 3260743) (lf 3260743))) (node (node (lf 99517413531813) (lf 864791195556429868) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852041) (lf 963886874261880904) (lf 48933703852041) (lf 48933703852041)) (node (lf 16108036326) (lf 138000520839200) (lf 16108036326) (lf 16108036326)) (node (lf 105564659351559) (lf 8191327227616722354196) (lf 105564659351559) (lf 105564659351559)))) (node (node (node (lf 614411) (lf 1143997876692123672) (lf 7674755370644922777670) (lf 614411)) (node (lf 1417261) (lf 954862084163272756) (lf 1417261) (lf 1417261)) (node (lf 1531272257522516036) (lf 1080983764853358682) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147447) (lf 1130534360165761072) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957885309074) (lf 105563586232348) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642841255) (lf 981884781439172662) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 1130525561388253192) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 7305541231908302716936) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 1035933478686605352) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 954875284074168396) (lf 14161633475) (lf 14161633475)) (node (lf 6778560549) (lf 1103466581167652886) (lf 6778560549) (lf 6778560549)) (node (lf 3473749) (lf 8560262102494514708488) (lf 3473749) (lf 3473749))) (node (node (lf 88859811084653856798556166) (lf 1144019870012129324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119860459299010) (lf 1080983764853276744) (lf 119860459299010) (lf 119860459299010)) (node (lf 925773) (lf 138004682096672) (lf 925773) (lf 925773)) (node (lf 116555346771979) (lf 7674737329858134196246) (lf 116555346771979) (lf 116555346771979)))))))
set_option maxRecDepth 524288 in
private def p33541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc6d885011bed4556116823319c5384e7098cd90786385a8a7c36706b91c5634d876c8d831a6c360914f221a1c548a9c2950edb06fc13e4715a21a1db4360869b0d321a5c1478e6922a61c541ae82bd034206641068eeb1ba2008c2038ecf0a0217bc4dd4715a2a644346ff914f1c5a0bd41808dad00aa04c48aa81090de61adc3658715048e341c01680b100c91c56360827f0eda453c716828f1cd206cc886915305ea0c046d680551bfe04c48aa81090de61adc38a915b0dea1aec35c807d22b23b7401d915d005a01d4683515d8d32005c1b484051d9e0db41cd8eaea2b7009c02281d505ce35f201dc1b300fa108420b8eaf1d9e00ec1b68016a2b30bd488683011b5a01546ff813122aa042437b86bf0dca454c360876d051e39a403e869d0d36110405c81a11dd6159c88b8557014e26f4134896ca2af160c1d75155818606646e85153a29e38b43b68217046644e4683510da29e38b4727821b2219443e86b82b4a21b393c8868e7f221e1b043b6828f1cd20a9403e8057034206747758dad222e029c37286bf0e3a0bec892510f8d821db48868e7f1bfe1a6c34b80b11a0e00f40ce910f06ba0af403a510d9c9e1b0413f81991ba201ec8869153016e37fa886d1172219454e14f915180ae448a8a7c76d0d8209fc14882931cd239fc03e829d034206747758dad1bfe445c02a80b7229e393c1109122a29f1db436082911cd201f41498e7f053a06847759117033a36b402a8dff016e029c37286bf0dee1b8435b872d03323744061827f036e0ad410b820d229b0bd409881088fc31f8438c5149848601d289ac7c90e311db66a286c1228e37fc05580790d3a452473482990eda06840ce81991dd636b46e88191030244d4093812f0252453289ac0c300aa445c34b9135014e0a947278241041a0bd408486f30dea1adc35d870b0e0206a40b581690a6209a449c514d9afa341c02590e08edb35143608dff033237440c091491cd20a640db8e4f054a015c01180ab00f21a640d0819d080e3bac6d68ecf222e030c280876ca2971f2c38051499a8a1b048a38dff015601e413f869b0d320a3413e8e2d004600cc0cc8dd10302021436b86b70dfe06840ce84071dd636b476780c30a0205aa8a3c69b052e451614d9143837209f28a0c7c90eb144fe2178059014e1b8437286b70d7e1dc43ae844d0a5a0e9a3b6c16b014e1c043e586e28d831b048968e6900fa37fc0d0819d03323bac6d68dd1222e04c488d80c3227e02ac05880b91a8a341c76e803d012a102420b84211d9e3abc280836d02d60fd438287ad0ed944fe061805500fa1a6c34c8697226a029c131826516ce05a45a786ff0a621adc38581a8a26b030c02a9134a27b01f414e80b7034e029c89dd11d0e1544e601e8074a26f030c05391358dc21b8c37286b70d761afc38587010dee06a40b5852d021544ce0fe91318df244be3d6871e9433042403288cf8de61f863e486ca8d831b044678a188d831a643f0912d1cd219a432f81a1033a06647758dad1ba2030c3608ecf21ba3b0425f849d14251ece3e887b294331a6434b86690cbe06840ce81991dd636b46e885011d9e437476084bf093a2862896c69b04f144ae05c8edca253105c2014a158d8a1c82467c69d0d3219a432f81a1033a06647758dd11bfe14d4298850122363b3c86e8403097e233c50a8191082e159a893c72103df029c36286e883cf079c00d81eea24b06d40fe5123856a4486053911f8e5a44763e486e093df1a6405d82b50e5a1adc37080a7085a10bc88a46c19ba237fc88d911700f61a7434d86990a02287c4f7826911a205ac0c8818f0e021c1402280950d761b0420486e30eda0fd4053836d01723abc2108edca23705f40bf81811afa351488cc0450121445e34c843b086e445676090dd1d9d444e0db820ca15742ac34a5111808601d2887c66b0cbe0c22886c1a11dd5442e34b8630a1db189435741c389c6112c2ea90ec838307040e186728d931b243e351098cea1a82883c2c306cd441608e8308a20719ec2e18694a20319e435447358f9a1cd287fc67721fd1a1634283a5093d43fe16982eea1fb432c01250fb8efa1202341c6830d5143e633a846509da1494076848ca1ef118424047b78f6e194a3bec7c30ef91e263c487d10e1143d6177804b03d11d1e3c7879f0e8d43ce3e88788a1e31e243e887bca1df1de43c2c7d10f0943b634a879b8ab61f043e1879aa1d71314874c45f08fd439e00c8021073106ee0dd81b90671439619c90e3837209da870c24d00e1437e1bc83fea1bb0de420350db8cee0bb286cd0d91eee0f1c7b550d9a1a63de41e58f68a1af1c643e4872c86731a6c19c50d58d2e1a82869c3dd078a3db2868c75f219f1eb437c50cd85aa0bb2865c1bb037a19ca25bc68d076a12da864c51f084d431e21684508f271f243c950c5818a03f2861c51f085543061268074a17f094403a50bd81c6077401244bd897a198c25b50bb99e6140467f50b786e642da85cc371076942de20983fea16b149c35050b38f7e1e8e3e687a2a16319a432d90af8a3e1a82856c199060d42ae3de90a98fa21f3a235c46908d60092853c6110c26029a852c1bf04292b1e56384cd09a22dc2563cb6d09c62e72561d0a5062a2b0c2668ac6a14b25dc266897aa1472e9c5dc84cb16f530c6223844b1861) (ReplayFast.packedGroup 6 0x33728f5c2211c7d478e1108db6a17742ec66849f7a29e0ac432f86970cd206740d0863106ce45e42d2859b097e1a6434b89ff127e27dc4fa853504763ba28a7c2b10d2e1a6c8a791e323d319ac32f91e7833a0c228f2c6670cbe1a5c318862d0bba16ba8f1c2b123c3460c1b391dd8d2e1a6c1ae82092215475602a91df053a44848ea8eb919fe477477451df80aa33847338e5923bb04bc1e7806ca3ab10ec21b8cef23aa3ac28e0c43b086e47028edd1db23ba342c0bf8d12a3bb06140c08d4ca3b735446d881831a2d476605b8d16a3af35540948d88a35f042406180bf1a99188602b86e70e3e029c31082048e471f243914289851246bc69051d58d3243748d98d9b005204bc03251d38d32396c86e8e58a3a31a6420191b30812473e0148086a39b06d42c58204a3971eec38e51c98432088c66c428985120a0c70351c78e1e47163dd86cea36f01ec8db51c3a37a015434c8697021612540d585510a9e391c24e852d0a6638f464790dd0be238fa8e0ce3f21ba38f28dfc055014e45ac08951bd818646da3a0c7d10e8146ee2c3858b1d7946e61b9842aa36f06646db51b585f62c428d9c69921ba100c69784171d6946c605b80b319a92f1e34b8bc5178e18545e651af8502346a8d6c69716362c5c30a8b10a35738fc2c58eb0a3531f2c36c5121a2420ada8d3c6991b6e37142c590dd1b851ece05b8dd88f43194c3d987a0a34b011c04851a3a32e466a8d0c07d00ae06d48c4826d0e361f2c3925167a2ce1c728cfc181014e021c8cec6e10f921b5a8cdc03d0121466634d869716c6183c5af51978d3a064c039814b031d064e34e803d007e064a363c439087a3ac235fc0a70d8e1baa35bc0a70dc21b9435b86bf0d961d748aed15d00d1465605383a90dca464e3dd875ca323399c3498e60a31f1c843cb8760a31b015c02c8e3ca31706bc13e5189836a07fa8c1c19d230544a634c9128a30f049c0395183801245e634d86970cd6197c184914ea2e70dbc8b6c49d075d1aee2c583a885471a6421c843d1ce64374738409b8be20dbc28083fa80131b0415186bb0136451c896869b0d2e0d9c1ae82f5060206840cc916d0d3a0644154807d042e460c1419173087e01f414180ad0011458e86e8eb88547026c8a3912d05461b0235dc09b228e44b436086bb05470a8c69048cb818606646dc42a39ca202b403c82a30d361a5c1b38ddd06ba0c040d081991b1e398c8b18db88d771b0404d91470d3a1a6c34b807d055245e41b3835d05ea0c040d081990322460c1419173087e02b414186bb1b0a232c6c051739bee372c465c18111951aee02a82a900fa029c37286bf0dee45cc08486bb0186372a8b9c127025a04c46a8917522e51aee02a86990212044400880c3093a1aec8c2cdc321ba37128c1cd171a1e34f468980b700aa04c421f9169818645a28c0c055016608e409a80a70dc21b9435b86bf0d961bdc8bfc0650006042285fc041217d1b1636280a6a2fb010403a517b810a0ad436c87cb0e5d45e6360809b22db45b46915175807e01c28b6c2a900fa1a6c34b83671bbe0d740558301034206646c88e7b1b76458e098843f030244da8afc69b157627941338b168137026c02387150d821a6c34b81a1033a06641b3835d05ea457c8b18243048a0824324916d1b2236ac31c8bc6a2db45b421f836722b201548ba8ddf1b763944671813101860aa40589168a2ef45ac053517580aa45641519173026245c45e3827f0c720244733817d227945ce02a8db119aa030c059813522d345a4053516f8f761bda5e3c697178d45b61b386971cf63ba431c8bc797a22f2430c8bc6a2c7457c38a9159036e011c334865f041e458c151916d0b3e12fc0f4827f22de01548b98df71d7210f48b85173887e0154151915922e237746f3849d0bda26c28b8c0b7224545be6c28da7016e10fc004516d86ce19244c1c6971302261c3078982a2d71bdc8b3c7bb0dc9457e1b38715036e011c10b820f22c6459c2cf80750cd2197c25f869b0d32457c02a823919aa33446778ce119fe10f424e8131164a2e6c0b2913ca2d31b9c8678108a2cf085c03a9165847208ec6815163a2b2377c6dd8e511b2239ec1548055018604c421f81090dee1afc37280a7016201d467146c58dd20ae43628732a2c308e4668515f847233328aec007075100261518699056a448c396800900aa016435b8d8f1b361c8c86e826d22b717c46ce515980f601f46dc515580aa0b9c096832102121ce48a6c7c90de5026e38a82950d8206840ce8199229a01f415491590136085c89c9154a2b3382c6c48db51baa389405b843f1cde04c489b4e6f82fa05fc04880451aa9026e3608715229a0aa403e8199033a068414a86990136377c6dd8d911cf610fc88e8ce3007a0254048817d026244dc05c8e77082e10847398e6f0be214044dd8c7d049615f473e513780aa44da88ec055005a02c409787df80ca029c88e86ca81371b0438a914d036606640d082950502026c1b387de81371a6404d80b701761aec6f791291bd51f7e154807d0d2e456439686b70dc21c8c13687df13fe1874053515985520ad28a6c199033a068434d86971ca236e46c78e631bba0a8c03d80c300aa10fc05b80a70dca1afc37b8367229a0d72382c7ad0e091aee154807d0d3210e42f88a1f04da1c9435d86e3014e)) (q (ReplayFast.packedGroup 6 0x2a264d88aa914b61a5c5558699151e2a24260867906c629b419d85db21564402544c5310a6a2a5c2778a888d7f1afc3bb4915a3ba034c06b8914a3bb223c06d8822a307033c8c189b123ba0c6418d88aea3bb26c410b8849027e01dc66851838cae19ac177472b8e56005c3cb86c29be7065c34b819b0c5a369c3518dac828b006401e8137832a05ea099c1331b0a05146664133826e04cc66a4da59b4a37cc0978cfa996b0cec1b1449989320cec1b18a3095eb190c31646c98d921e0224cd183196a26c410b86570cd6197c33491dd148a0bb4177804b0332444c8f18db71b76089c66890e102a2052c0d08dc9097236046e5849915e9477665a89b116330c6c58c5183996a47fc6de4cb58d2e1a6c8ee835d1b7a26c432b86990cd61a6c1898cb510ca460c17751dda3ba26c41b18217033206746c082fb222636da8eec6570cd60bb465a518381c603ac0bd4cb593620c541878aa88f171f343c547c18f861f02524c6e9014d285e6de81971b2926c650b89b1033236c24d8ca1704c629244d888349493292450b8263024e04f40a18cb5032e35348ba8cd0996b06646c047878f0e1e7c3eb4a4984c6292409888348ef71f343bd4a49942e26c634c826313761a5c4e8869d033206846e585310a6a26f44d884ef0ac9285e1318363130127c6167832884c71a6434d8263107a27c450b8197149239ac6ca80551bc2066c7488cb51ca609f438a80231c6a101c14f8e8700fe10dc8b84cb5816e1a5c03e829d196a3a5c31686310c66160c89091a1087638d42d28e84996b10fc65a514f880e3a1a65ac29d00fa45c258dc27d1ca529260cb8a490cd6197c1834a318d3628c250bc9f1107a098c58d8a171b6d2c6e38a8b1b041232d41b089fa996b0a5412283611b9e2ef49008bc4963736f4524c69b06c228c658d8b2c942f20f44f881f106c21a6c59689f11b7a19ac32f8305163527c641e8199229e36ea41ec26313e206641318a4913e21a6434b869b1b6228c41ae82bd058606740d08a1f225a28cc6c08dcb1b7204c429a8531230620f450b8a25048e13bc0ad4a3184c629244f88cb5057a0b0c8968a331b7228c48c1c6971b6e0a948d085830c2a18a48864cb584c627c4335865f033a0c240d08dcb033a36046d88241048e477438a8db519a21b046dc9159087e0aa488e4a4993e219ac32f86970d3628dc15f82bd197a0d740cc819d061209241048dcf196a16dc65649f193e229246de9183057a2c6c15f866b0cbe479c1048304a3cf1a5c3148bc71ba1460e5248dbd13e219ac32f8697146e0cf44fd89e3058628cc1828a31849208246e78a310b6e28a258dc697159a0cf45e64a49832e0d8c52482bf13f52926335865f060e27c434b8acd17922f3419e8d9505f638d41248e95179617245de49f18d3627c415e8b2c850f18b42d54263a30606648c1828704c629240ce91e69493195c335869b048236d41768b1b1491479e6c0866b0cbe1a6c6db830905f62ae28c1c2630d362d6e1b18b2c9637074c5ad428784c60a1c551c69b06c22cb2377c4550c950a1e8c1866b0cbe1a5c34d836706ba47748f342639546066413186970dde2c6c551866b0cbe479c32b866b0d2e478412091fb1b69098e13f912d1b720a1c13151f78d0214cc354426384fe2a8c8968db904c645643778db5033a360434c866b0cbe06846e58db1026247dc57f8309041209048859182a3ef015429a853702221be43d686e70e3e029c89280b11b6e090c6684aa38dde2a8c6de81971b2a015413f912d1ca6098c8fe8e35224a1c843cb86fb0d3219ac32f830d15fe47dc0cd8e911bc214d40988110a3fb065c335865f060e47f41b08acca3fb195c33582411c1e0bb452281d316151bbe55191fd240a480c37752058332065c17d8d94a3eb3a1c21c8e968ddf065c0cc8d9500aa09fc34d8e35240a383c12181b70482339c13d8e6b23e604d472980b30506019469386cd23e21f2c6b186ef017e47d41888bcaa40b065c0cc8d9504fe195c335869b03920bb413c8de11ca604c414082851cd6349c12391f102a6358c1738848a40706641b151fd954609fc6de912d1b7245640ce82631b020bec6de82f50d2e1a6c6d881a11b9606746c0835d1b6e0d9c1618241048e18b46da8cd10d8247e621f911c954709fc34d8aa323f2457c13f869b032e09e417c8d8ea3f32a8c19d866b0cbe47e40cb91fca3ff065c335865f23fb0c1c8ff51f984fe1a6c8afc2791b712a8e19d91f923fa2a8c13f866b0cbe457c1b08acd060a2ef41048245178a373c900c5b91795457e335865f0482093c1828dcf159a2c64161915f0b922c2a551c6570cd6197c6da82811b760bb48ff8305041209246e79201153a2a8c2dc8aa8a403074c1b18bbca3ff0d8c56651fb85da47ea8fed1f90d2e0cf45e691fd06760d8412082f71b6d47f633586971b6a436c8fdcaab03a632b28fcc33b0d2e47e419e8363179947e619d819704fe19ac32f8307159a0d84161860122bd47de335865f0d2e0c1c58d51f58d321a6c8f88d6301be05f40bd8019012147c634c869b23e147ce34c869b005200ac6938d6323e3031c0c4817aa3df0b4419e83288fa3108404a47918e921d4c3c885048f9f1f443e79100845b453c116894923db17dc4a349f79b7217c46e2422d856227dc004914f044208b411c8e0322fa) (ReplayFast.packedGroup 6 0x80c006921092bf10fc88b47eb83ea2c1c15580a1032e0664335865f03e20c340af8a6d00a61a5c4af916d2466259c3f589e9057e18b458f8dff0c1a429c8b3d167040527a634b869b157a44b44f482671bb948ce0508197033219ac32f81f1061a066c34e86970d4614c46ff862d0c8648c46f7856707c22b5a4afc7110df207d458380a1032e0664335865f03e20c3434c86971606257c3518ac503e60b0c3168dfe960f02840cb81990cd6197c0f8830d0336014c34c86970d3647cc6f08e91016204bc03286cb0d9e1b443e487bb0f5a1bcc387916d0212044458180bd0a662c1a918cdfb0c8237fa8dccdeb21ba379a8b6c7110df2014c34c869b025e042408880bd0a5a2c1e0bd817d035107d610b92310596087411591b90142065c0cc866b0cbe07c4186819b00a61a5c34d8aaf15a607d419f916d24462c1c7128e290d4619047165231842e087411591b90142065c0cc866b0cbe07c4186819b00a61a5c34d81f5055645b49118b071c0e3894896920b04fa0b0468d81af0c5a01e43a78e2d245f1a8c1a24b0783361a7434b91fd1cc6399c91786410c8a39a472f85670d46155c583522fa3fa1a5c163862d052639a4690843f0d4601e405383450dce48b63d6874ca44737748fe8dd4a37302c405480b51baa37ec68b8def05261914163516d855602840af8a6d0336014c34b92190f5a1be4388874d068a07cc6fb8dfb0d4648246ff41f380a61a6434d812f03e507d6050815f14da066c0cc80530d321a6c6f08e0f016204bc8fe8e5324321eb437c871103e704240d380bd244502860af8a6d0336066402986990d2e07cc17e80a11bc23a44111821d045607d40fb80b1025e39ac7078e9523fa394c03e91b90c5a3a5c21f85f1014e3a1c37290dd080e1eec74283690eba45b28dcc6410c8a3a5c745843f0aae44ee053913b03551fbe20191b9080d07ce0af8a6d0332065c02986970d3636146ca80b1055607cc1b2921d044637cc3f7833d0ff937ce0cb81991b2a066c6d392250d2e1a6c05391230dc209fc3e4912d0e5a363c15d82670c6637cc59941f3832e066c6d39225033236541558d850162057c53680530d321a5c34d9229014e1b843e486d72436343c01481f313623524063817b02fa021c042840904fe100c8968d9d1b1e10342f8922b9b422bd46d641f3832e486c68780290336369c91281991b2a0aac6c280b100a648a405386e30f961ae437087c90e161b2c36b815f14da1a6434d806503e60fb40bd817d034d0fb60cb8d850d32008405e80c7080e005c6a48d9d07da0614043521b832e066c6d39225033236541558d850162014c91480a70dc21f2438586cb23e23524015813b00ca08746c4921b151148a603e80791b1e489e9058d0ea44b1a6421b843b1b3a43746cd40a18332014c34c869b05fa47cc6f080b1025e019436586cd0f921f2c37086f30db2487c050829f054a39ac729912d241609f413f8d27003e0214911c17d02f5487e0cc8de1025e02c40cd8e9100a61a6490f8d63017e042c24e8e8521ba3a1c03f9221886e029a90fc1991bc202c40cd8e9100a61a6434d91f1018e349c0bd807902fa029c21b843108764744743521d9cd60bf46c8521b82fa065c0d38d84a4330a940da807d0d2e1b9c38f80a7040a160c30d8631222e3baa90bc0c300fa0c9c17e816922c245bc38152158c8218a2909c69b1c16450c728474f8d2e1d2c3a787bb0f2e1c7437482052423029c2c1843f0c62445a907d20f1ba147f60dc91fca41f0c9c734520d880e39ca3abc7bb0ead1d8e37583ad0ea21d8a905c69b051e09e2904c6410c5946768ce80a6a40f1f2c37180a6a40b02c46ec5201818202fc6db81971b1946be34c869b235e042405e817aa3ff39441938e6aa3fb1a6c146827a936304ac4d84da5a38e069a099c1331b4947ee333865f0d2e0a1a8f3c32702d1478e02980a923c5355605880a91bbe37545448d169a1700a40158d551a162a246af51e3810a019c8eed1c50db545860618108a2030c9c13541378d3a1a6434d80190096011c09b50ad8dd21b7c0538431086e10ec8e88dea8e871f343a14d4d80a602c40d38109151f45bc3874a6d8476065c24c866b0cbe42b24d8c13b1b0908ee4d88a8f1b76458411d8a6d1a9a26c410b917484772a3c6dd8a6d1a9a12644d891dd23ce33440a8814b23c60d9c6c0823b1b9e44045d151e793622a3c11c8dbaa3bb36ec8b0811d1b7619ac32f866902a2478c18384bb0012442e2d2910a951f29b46a689b1042e2a3c555c03f00e92a3e24c8cd1151e0d3c5554dc98eba0ea2555c363151f2a3c5bb4aa98cd6197c1824a8f951e12644d8821700c62aa40ce82cb042e19ac32f8309046608fc6da8dcf036e19141078dc70b3e0f246e14aa994da353424c866b0cbe21940a68306951f26c410b8dc9151e2aa41654a8f9556373c6e480531362085c8ee8a8f23ce052403351e78d9e1eec3ba89b1042e0b2c31986450c82371c6e8843308a615646d84a8f816a2a3c16551dd805200b468991a59b6a460e14982c4a203372424a849b1b86167c1dc4aab847e26c2554c3e307be373c547c6451b8d29b64d88a6d06362a3c1b38bca951f033c4d88a6d06360b9c6da869d031e24dc8ed8a8985264692536c0cf0cd6195c17791830d3a19a45548a89091a372453f84dd14d9))) (q (q (ReplayFast.packedGroup 6 0x39ac0d48533068d48fe153829d1cd509960be92390142057c536819b0332065c029869d0cbe1a5c34d866904ca214c8b680a7054e0aa41348de11d2e18c431686430b4a159c74584bf1d0a155c24e8b48a2db04dc0508199032e014c34c866b0cbe1a5c37086e50dce1f243dd87ad0e161bdc0848111017e48f48b681a90a660c1c581523d9a2e47c46a8485382be29b434b80b1016a37bc68b912910a637aa132c17d02be29b40cc805301521b6413f8265014e1b843e486cb00ca085c91dc36305891b660549239026e02840cc8053010a1b6c36c87bb0f961bdc3718111014e125424e82a705523a1474b85a5077148e638a81370142066c0cc80531d2237dc73180b100fa0a9c91c80a703e71b8437287c90f761c2c37b81f2a4731c540cd8e6300fa02846fb812f0d321a5c34d92371d9243742038eb900420dcc217843d02f63aa476a8eeb02fa00bc1e191290c5a34f432191e3050639ea09bc0a10336066409b82f91d2148de34b843508723ae477585a50c6148d62f88ec8826f0284006819900a61a6434d8137240a38d46ec812f22ae487c8e08e2f225a09f413f801f004606e40bd84071c0605f471f807f24521f2c36c80851a3e482c71882a1045e448a914c70d034d4706006921f22ae02846ec812f033238d4902815f14da014c34b807d054e029c37086e50f921eec365875d238238fc2f88e4f0c6218b42c191731c7a1664725806500ce08f41f08e310c86390a90fc0290056347c8f88d58a3ab014c01783db00cd470600691570142014c34c90dd080e38f41b48373093a0e9c1e18e38a2af1a648e0413781421a6434b869b0e2a04dc0518437087e10c421d911723a618c431685a507da3ac475e8de71d6a100c20391b3025e104c321802100523a6c738817b07b60a0c0be91e2826f1c54050819900a6455c3ac875d0ebe1f243dd87ad0dae1b2c37286f9026e00b48ea8de11ca6487c058812f0552019474b823707da3a52908c2af1cd1475617c80a090a717c457a8dfe826f02840cc813705f2383a09bc19901421c5490d91570ebe1eb437c875d0f761b943ac87c90d961b5c17a815f14da066c0cb805b0d2e06dc1068215042e09041228137107601fc2f892330c5a1694319864f08820be46f0921f1cd602c413291d4826f02840af8a6d0336065c02d86990cce197c34b869b0cd243742018407097e16a420480210c5a05ec327813702fa44a424e8d2f00f202a48e7483b85f23a1a09bc64f026e065c34e86990d36100c203912908aa008414b817b03da065407584fb0266226c429883b04ce46428abc2f501420664029921105f2455a709c05300b61a6470d90dd080e385c1b48373093a384c1d351578d323a1c86e84071d0a008c1b4849d22ae0852908c7150142057c5368199242217c490dc2f91ca5484617a80a10332014c908921b2452160c8b992330b4a0be4742523385f23a5a914c697042a18c40db8e2ca43701fc38a80a103321a5c914863100fe1c54029858322e616947428de724363962914ce971bfe39a490dc2a7223948460298217041a084c0db858322e626c47608e2d0b3e08dc77749b18b4a0fb470b82371d790286006815f14da066c0cc819700a636346c28d951b4e1c5405892251b1e01f415380a70dc21b943e487bb0d961d744d882f5242236742f88dad01424572908c0530d3243742038d9b00460da41b982151b32160c856c3c3075126c60cb819b1b4e48940cc8d95001a363438a8d8f054e3614058805300fa029c37387ad0e9a1b943dd875d0dc21f2436590ad22ba26c28bfc583041d457602986970c6216941f685831b3636ac1e7915ca15b065c0cd8da7244a06646ca800d1b1a1c546c782a71b0a02c4029807d014e1b9c3d6874d22fe364411e90aca2ff085c0cb819b1b4e48940cc8d95001a363438a8d8f054e3614058805300fa029c37387ad0e9a1b843e487710d2e45fc6c481b7041e48bc6d6859b0c5a16946d586330c86366c6d083cf2317155c229517f832e066c6d39225033236540068d8d0e2a363c1538d850162014c03e80a70dce1eb43a68237215b36ac1f689b1a45e36b21f6c6970b3618c2050c217032e00346c687151b1e057c5368699222608341098d89004608dc2038dab1b3a166c2f88dac801b057c536819b0332065c02986990cd6197c34b869b03e20c34050800d1b0a36546d380b1055648944d892292436029c68786e10dc61b9401487c90f961eec36b86b90e3a2c1c10e8d8923fa363c0da83ed040a05ec2c1817d0c6202146d682670d462af2583c69b224a07f48c58d8e9363065c0cc800d1b2a0aac6c280b1014219ac32f81f1061a057c536805306ca364411187e91be5003602d800d1362286605891b11bbd26c600680a102be29b40cd80531362088c10e8ddf242648643d686f90e2207ca4d8c0a10336065c02986990d362c1c15581f5136204bc6a88df723e2031c68b817b00f205f44b387210f2e42b24b3c69b224a07f48c58ddc83eb014c4f487970e4207f4008800514310036050819b00a61a6c0fa8b070556259c0068df7025e27a43cb8721224a07f458fd18b1cc527a602986d30df645fa4b3c1f5160e0aac0508053016202a468b91f1241635446ee812b017e44943f5d131021100360fa8b070556028402986970fd61eb4373871f03fa) (ReplayFast.packedGroup 6 0x11348b0806312cd09960508dd8826f1a6434b869b158a2ecc19e8b2681430034029869d0d321a5c34d80b1025e02840d081371b6e46dc723915704ca46f417a835d128a393c4b682bd238238bc13e920b23fa008c68f81911c06101c0c082331c7e140445f51c1a36e0aa405386e10dca1f243dd870b0dee470a4b6d1570d3609e471782a9226e05f40bf81811ab2446468f49459c8e1a7434b869b0c5a190416086430586392c13c8e430ace08fc7178557128a25b413389bca37b099405081370342391c8ab91bd236e00346db812f0162014c34b91611a9a1bcc37c81810f921eb468f870b0dce482c0d580a71c5e155c1548e4315ea393a132c0a1020e45e2100c27f223104de17d812f016200343108137040236ec6da91fd1b720a9411381f4826f188409780b100a601ec06191611a9a1bcc37c81810f921eb436586e70e3e2c0409b82649603014c10e8803805a019209bc12f016204dc68d91fd044e348415281f4826f089c09b40a1825e02c400680531006470431080a11b7a39ac06191611a9a1bcc0be81810f92126c69386cb00ce2a240168e0e8143200c8e08621025e02c4029869b055607d410b821d04562c0413c91cb018645846a686f702fa06043dd80a10e960d941a083271a422a2470351cb801a1a6c13c915900a629b46dd8dcf1b720b1c0da86450c82371c6e884330be2029c8d386e523960812580d1c1025e200c05882ab03ea087431081070cd6197c186800d0d3a1a643338697160229b46dd8db523fa0a4c6dc819101420b043168dd113ee17c486e91a70b662c543078b12960304bc05882ab03ea087402986990d2e01ec06191611a9a1be437b817d0f5a1eec05086e70e960d9416080a7068218b419381650db22bfc3088b00a383200c083800d034604bc05880531b6e38d406191612382353437b8d1f02fa05fc3dd8d590e9644648f98e2f054e4816193834090070bec40151f384fe014c90582911c62380c150822f005a0ad403291cfa38a1cc28e0c00d1b6e01ec09780b100a61a6c0c081a722da1c4419387ad1c5e1b7413c827f005202128b6c0c300f628640b446b5801a36f4061807b025e02c4029869900ce1b2c3e486b50de6005c0858369092a101c743836f07663a1258dc69b035e06d458d449b820e00340d186990d2e45b4745849b1d060f0c1ec8e851d1e12a42b0854ea2db0f241ef916d1d0a12a4747449b801a36f4061807b020e068c09780b100a6126c08586f30f921b5c38591c10352154422c84090842473c69351c182fe06046b18d27008a4696210809289371a6434b84950a9e1584747849b18d23a128b6c3c907aa3a147418c6986e20eca50cc6990d2e1c0c38087bb0f961bdc386810b13e706a44f4c4950aa2153a401c2f91c691fbe016823300c90d1e0148802814304bc058800d0d3a1a640508621068e36ec53682011b6a47f46dc82a503ea085c11582cb1b9e19143208dd10fde27da100c12f016200340298697043a06c40fa89e9055a1e5c6e8872104010d1e31080a1025e02c4029807b22c21bcc37c87c90f5a1b2c373871f068e348c1328029043a0192310c12f0162088c14f81f4868f014c09791610df21eb438f86f30f921b2c36b80a101621a5c1a3862103ea01941568005005a1b64100c20110a7160c31846218162014c10b821d04560b14165827f10a6188415686d90c82399c8fe8e2890a701ec34d81af000a09f4690880383020212310c6e700f6029c38f86990d2e1a6c10285830c621b6430d8621191e2d9c0b289388db339a48fe8e2c868f014c09791610df21eb4394871f0dce01ec0588697036a0a9405381f5040a085c2c182c50c6209fc136826b2432186c19381a11d2d028609780b100a6028403d91610de61be43e487ad0d961b9c38f8729026e085c111821d0456099490582c50596460c13f8e071c5206d4152864104da029c102861b1c59099634b9213036a0a9405382050546160c0f9c6311cfd04de09780b100a61a5c0fa8065053e0a941568005005a484c100920b0b0618c473440a1825e02c400680a103ea0a7c1528dbb241636e2050c00d042e088c10e91a51b75003634c869b03360034050813703e6391c6ec91c11c5e44b413e827f003e008c0bd840702fa38fc03f812f243e48140d38d4d0e2248043d68d590dba47c40428d1e83e702840cd8199032e1a6434b8715247209940f98437087e10c421d911723a618c431683ed0b4a3af475a8eb10c86100c8d9912908260d9414b8e711d360a0c1ed89f284cb1a7434c865f0cd201f403c807f1bba348472d91d321ba44a424e84bf0ace397c2ab880283e748e438a80a1033606640cb805304ca394c6ee80b1068e07cc05343478e2a377434e865f0d2e1a6c33482af054239a472886310c5a190c2d285671cbe12fc72c8557093a31a419f8b4883e7028438a8ddd016204dc0f94265814204d41a38137014206640298265000647cc08482a722ed09961a39239026e02840cc80530d321a6c132817b003e008405e840702121bcc37c87c90f5a1b2c373875f00ca029c10b82a70552083c7438e970b0616948b98e84868f016c05891b10152214c6ef426580b6099450c819904ca48fc0be9239026e02840af8a6d00a6029c37086e50dce45b43e487bb0f5a1b6438586f70e9a0a0c13381111bbe)) (q (ReplayFast.packedGroup 6 0x1b943dd875d00be17b437187cb0ed207d40ce86670cbe0e8c2d986bb1c7e14041b78b078bd60fea35dc43f00a601ec05386e50f761c7437087c90dae1a6c2c5861b04fa09e490591fd035e09fc0ff821d068e346a30dc6990d2e394c72d86a30a0232222f6c0530d321a6c1f3840700460da41b9827d1cae38bc35d91d280bf10fc3a5805300f6029c37287bb0e3a1d7437187cb0ed21c9437087c90dae07d40ce86990bda4374201840708120da430d8373088244a45838dc900be34bc0c091d09b9301ec71c8d1f005e0604043405f80f6014c2c591890752017c1e1919f1a552c1e0298dd91bce379435dc58b2159186e34c81f5033a10fc029807b014e1b8c3e587250ed217b4203836921ba1b943dd875d0c3637646f78de707921aea30dc1f50d32067421f805300f6029c37187cb0e4a1da437387ad0e9a17b4201840921ba1b843e487710c3626e635183270685186e7458e850aae0f2422645ed80f610fc2f68e3516363a1c28085f10c3517b634b869b0d460c9c2f68b6684cb1a6434d82651bc1267e2f88b4e8e9707d40ce80a1001a1a6434d80b1016602a405a8db11bc237dc6ff8ddf1a2e37bc90591291bba09966f583270be214045a741f58142017400680530d3636046c68da700f607d491282651b1e09f401181b91b1208743a58dad055a267c36f80b30152489c6c8499f8b06162c1da8d9a8e9701740068d810142369c34c869b04ca363c13e8023080e36742808d8d0372362410e8279244a07d403d80530d3a1a5c318862d0b061d2c36f829f1b22190c15f8d851b42159c2ab89b88dbf449c0ff426580ba02846d392251b1a07d40068d8100f6014c34b82a504ca36b4318862d0b061b7c0ff87210f2e1ba4053874b816602d46c886431b411b7e111822b1b220ad46d5426580ba363415280a11b4e48940fa800d1b0201ec02982651b3a14042f88d850162029c37187cb0e4a1da430dc26d0c0e0fe2132c1f500a61a6486e84071b360da41b9858b1b320f0c1d487610f2e1c8411381fe81430174006866b0cbe1a5c34d81a1033e0c346ca8d811b1a0284111821d045636446c48dab23fa363c19382b51b5a09940fb8abd0c322ae2132c05d033e363405082231b2208ac6d582b5001a36040d08d95043a36248fe8d8f064e07d403d82ab1b0a02c402986970d361b7c132861b16c51b7e6d686990cce197c34d827116be1c942d987cb21ba1b8c6ce8439014d186e0cf805d1b1a02841118d91045636ac15a8dad001a36040d08d95043a36248fe8d8f064e01ec1558d850162014c34c869b04ca17c4307861d16c23674053864521ba101c3728da11b360da43dd83c91b910ad634b920884cb1a64333865f1b5a16cc2f890dd1b3904ce21680a6814301740cf8d8d03ea00346c0807b034236541558d85016219ac32f830d00a61a6434b80a103fe160c13286311b2236b42c58d9b21ba367421c80a70dc21b8c3e487cb0dae1c940998d8f064e17c4138426583ea00346c0807b1b0a02c46ca805305620d9451887cd1b5a186c4a241f58d3606bc0da827d1b1d0286029805d033e06846ca800d1b0236346c280b1014201ec155866b0cbe0c3434b87210e321e5c3e486e90e5a07d490e8365057628c431990a70c5a36b20fac19f00ba3614058800d1b0201ec6c681a11b2a0aac02987210f2e1ba4053871d0f761d2c39386df0d32199c32f86970266363c0da8327068609c430e8dad0c6218b432086430b5e368486e842d1b3904ce006819f1b0201ec6c280b10d3609e4905827f068e343a050c07b05561a6434b869b160e1c8438c871d0f2e1f243dd86e90e5a1d2c0538341064e363c13e8279004609fc20382b51b3a364421c842d24550176029866b0cbe041c050826500ba0cec15582fd061a089c4cf81f5015244bc09989671a2e1c7490587bb1bba46de3a59204a25f0cec083800d034507d617e8227055604d40fa50d78d3210e421e91b882670bf44cf833b06ca04dc0998acc9aab09fc13c41138d2e18c431685830c66044c101499f801a36c202ec05d014237824a2c2ad00a602cc05386e10dca1f243dd872d0e3a0aec0ff86330c1a160c5e347cd853e1a5c318862d0b0618cc0ff8113a1ae0aea02ec0a10e5237dc132800d0d2e36c4113811300ba0a7c15282ad1bbe37746ff912d058218b202ec00d1b620bec02e47b584fa3772394c1a11bc11c1e3e687b50ca5044e06182650142014c34e86990d2e1a6c1ae82f50e5237ac280805d053e0a941568ddf1bba37fc896920b0c5a345c32182bf1bde109c206899e80bb014c06187291bd6140421b807b00b6259c39087970dd21b0c37d8707014e4584089816b2362017424a849d02fa379c6aa81b107660da400b47298d321a6c86e84071bce008c24e827d0226377437c82a5225e4492099c07b05fa0aac083805300b6251409991610df21eb438f872912ce085c111821d1bbe488c16281b5064e25b613f826a928b030c03d80530d321a5c4a28de712da37bc2b0854f092a044c37c87ad0e3e259c10b82230456377c6fd8645059525b602986990d2e02d41e4842f014e46fc37086e5092a1f243dd854f0ee21c742a8896708a6085c11186330596377a4a2c07b00a61a6434b90dd095237ac2a783f107de15442b08def016a029c37086e50f921eec3b886f70e3a) (q (ReplayFast.packedGroup 6 0x10c421f843708761d2c88b91d30c620fb42d2864f1d623af489490b72366064414b8e9b03020a0c1ed88cc83eb18cc006805d0e2a456402981f5001214f411c8ea8963f195c33581b721ea079a0fac00d00ba1c548ac805307da017c0fa8ea90a7b48fc1508e5283eb19a402e86970c62169432f852b033a12fc1f6805f0e2a1a6c8f0836706ba0bd40fa829d1b1e396424e897683eb003402e871522b2014c05386e10dca1f243dd86cb0eba46048ae40a18e2a399c14e8ea880bf016c8b2405d801a014c34e86970d3602840fa819d00be18b4319853d00ba36dc6ec8e351c8e455c03d80b1014e1b843e4872d163e0d9471882bb0d8a08f413f8e4b04f218fc71785671c860c9c2ab8b28963f01746ec80b1001a36dc03d853d00a602847239157014e1b843e487710d2e017c3168633056a190c7258e430447155c1f0845280bb14f434b805f0c62160c050800d00a61a6c02e8dcb1bee01ec0588223163e38e473d87cd035e06d46e44e398d2e18b431886990cce197c15a86430b5e3b5486e842d1d91088e02e805f0142088c1158e7b056a3ba258fc0a70dca1eec38e869b0dbe462458f4dc984fa398a02ec53d0d2e017c3188583001a014c34c869b1b9201746d880b10e961ed413e8023035e101c36f807f1b891ed68ac8db9036a1b7a3a5c699086e10ec8c2405d9b9214f434b805f0c62160c31680530d3201ec02e86bb0e321b7c21b843b23711c6605980b51bbe190c6f746bb8d3606bc0da87b480bb01ec6e4805d0a7a1a5c02f86310b0618b402986990cce197c34d80b10d7616d42d783a321ba1c640d78011000a06d413e91d3086e140405386e10dc61b9437387c90f961eec3d686cb0e021c743ca806502de05ac101833d034a14ea38cc6330dbe07fc21884370e323b143e486430e5a0aec73946bb816201ec6e4853d0d2e017c31885830c5a014c35d81b10dbe10c471c82b50c863b6235dc0b100f6372402e853d0d2e017c31686330142014c35d8e390e963aa6053911f057538e634b86310d3610dc21d8e390f9a06bc0da827d23a538e673e85991ce1372602e869700be18b430580a1001a088c10e822b1182251435d8e7d016218fc3a584311ced1d2e006805f128a01ec30586970c5a230429e80530d7e1d2a4a2cdbb056a373a460d2311bbd1d2e34b805f0c5a18cc31880a10d7639f42cc863f1ce239dc2ab83c908a51aee34b862d0c621a7434c86670cbe1a6c15a86430b5e38a42b38ed921ba47f42ab8ecd1cce14041938b4a80bb14f434b805f0c62160c0fa819d014201740298a171bc22c6c748807b01621aec36f8223045639ac15a8e948d771a6421b843b1d0e4374742453d8d2e017c31681f5033a028402e800d0d3a1a6c35d82ab053e0a9450b8de11d22394c7358279056a482c32182bf1d2a064469385671d1608ac29e46bb8d2e017c31681f5033a0284006869d0d3636dc6ec8e351c8e0a9c1508e2f1c6209e415a920b23fa190c15f8e4b0322347c70185671c8608dc29ec1810aae230202fc1f5033a017c1a3c347055a0abc71a43479c9e0aac74b405f8e9607d40ce80a1001a014c34d805f1c9e37446ff8e971dd6445c03d80a70dc21f2436583471cd209f40dc8e2d02862c021a3c00d1ba201ec0299117014e1b8c3e587250e021a6419381b504d609fc88d816902da004c00185011d9e437420184071d8210241b9919f1d5e35141e19129227e3b7202fc74b03ea0674050800d0d32017c7238e911b960d1c73183270a7a10e421e85eda2c63b2229ec3471cc606d40068dcb00f6014c34c80a70dc61b943e587bb0e4a1d7413885f11d9243742038eb906d20dcc2c583bba15a3aa21a3c00d1b9601ec02986990d3609f401181af0372101c7128ec9043a10e436f85830b160ed475c405f8e9607d40ce80530d321a5c21f834706ca017c35d807b014e1b943dd875d0bda0eec71a8e3f0d4614f21ddc9450776088c10e9212928b06741b286990d2e1a6c0d78b1b04fa1a8c72d853d8a022eca1ddc43f00a601ec05386e70f5a1e5437087c90e5a06741b286df0b1625142c1843f0d363a1c7428e531cd6140413e8279004609fc1dd82b7092a185429e49458d4601ec21f86990d2e2ecc4a287fd8a0239ca35dc1f5033a0d9421f800d0d2e1a6c6db8dbd1b7636e4351822304fa1ff40d7894480bf07d40ce834706ca10fc006807d00be36dc6dd81b5044625121a3c43f0e9600340298699068e29b46db86bb22b236e44fb80a70be2437420386e5234e370c1b483730f7637043ae90ac8d770034029869b04fa482c8fe8023035e344c6da8079043a1b7c2c1858b076a370a1a3c43f0e9607d40ce80530d3601ec05386e10dca1b9c3e487bb0f5a1b2c3ae871d0f2a017c2f683471bb237846f58ddd24461a8c280827d043a2c0429e801f12ce049c24a82f502490d1e21f874b00a601ec05386e50f761d7402f85ed0dce1eb43ca86e10f921b2c36b81f5033a003434d86bb1b92449c3518e390a02396c13c920b04fe0d1c699512780f61a6c7298279241609fc1a38d269c731d2c333865f0a7a14ec24a85510aae38e472c8e5f0772117432285aa9c73003434e86990d2e482c8fe8191124206940c08b011a35372634e86990d2e38d471f8e2f0d46140490581911a3e060449046bb887e1d2c029807b014e) (ReplayFast.packedGroup 6 0x8fc308405f8d321dd43bb87bb0ea21d7437583a9014e0da41b782a7080e396a00ac0090d2e18b432186310b0601741f683a3001a1c548ac869d0cbe1a6c334801514da36f46dc8dcf1b8e06740d083cf1b62159c25f8d811b9608fc2ab849d0c2209a45a4401580121a5c31686430c62160c02e83ed0c160ac400a8e951db206740d083c9118236ac02f8ee8802b00540f982a31bc10eee09a810a85470f3c029819d1b0a04d411f80c3093a01b4467810a83e71ca46fb4015879e002434b862d0c8618cc318858300a61a640f9852b03420adc745812f018600541d487590ebe1f243d687710df2114c4f4810a802b001c00a86b483e70f3c34b86310b06014c0f98143047e01b436587c90eb20ea41b782b283e70f3c00486970c5a190c31986310b06014c151819d03e6017e061805e85471a64745855708a61dd43dd875d07520da41b7914e83e7002434b862d0c8618cc0298da10aae050c11f845300da47143ba405f80a604bc151400980ba0034029869700be36ec0f98e6b033a06840048ddf1b2239ec31883ed221604bc06185831cfa39c41e7843b0547127408590d1075907ce02e871500be39440068dbb0d3a1a5c34d832703e60a8c73f862d07da442c3278e7d1ce20f3c21a8e732252377c0c88d23030223aa0f9c05d0e2a017c72882a7001a36ec193915900a61a6405386e30f961c04392876903e639c486e8e73053a442c73f85f1068709bc30383f6853b0a9c1938013002a05bc1f9827083e7003402e871522b2017c72882a700a6029c37287bb0eba1a6414e8e7d079e07cc1d4836906de48320f9c6970b0616140f9429d8dce1eb43a686e50f761bdc006805f1b76017402983ed1cfe377c14e8e7b033e364409780c305f2042214ec7151ca20a9c4dc423d8d460d0a02fc29d05421a5c1dd862d00ba0fb432786310b4a160c02f800d0e2a456434d8db11bba37ec6f38327047a0f3c30884351bd644a414b8d17050627b2308c0530d6d0a761dd805d0d2e18c42d2858307da017c006871522b2014c3948ddd1bc237ec6f38df7053a06741e7843b1b0a029c24e87628777017c02e80091bc2017438a80090a7a017c006915900a61a5c34d8dff21ae029c3728db11bba0d943dd832716662cb43ae85f121ae014c34c86191bd643742038de706d20dcc1d483c31bc90ace02986991d9243742038eb906d20dcc1dd4239a1ba3b220fac05d0e2a394c006915900a61a6401681b3002e09b41b485f1229d017e02f805d0d2e18b4004836503ea0acc38a853d001a456402986990d36185c3088dd11cd2483c4668b27165a0a5c11c912313de0fc476e91291d9d1846006805d0e2a456402986108c2f003402e871522b2014c74b86118c2208e489146118d2e184430b8bcc85671a5c316805d0e2a0acc3638e971ca618e44c182811d2a091470746c785661a5c316805d0e2a003434d86c7165a2604518920f04122f1a363c2b304fe1a5c316805d0e2a003402986990d361b1c5938b3312d2183c6e88e6922360a041418e2d1a8a0914777863d02863b7489e912907e23b3a363c2b30d2e18b4006805d0e2a4564029920f04ce429c31c89830dc2399c12287c91c0e1b2c117c143100507d602e869700be18b400483650e2a003434c869b03ea2f445d88b2f1792099c7348db91ca61a8c0b38165067a398c0cf8d8f025e35320fac05d0e2a1a5c02f862d001214f41b2800d00a6456434b869b0d8a2f445978bc90c3a483c74b405f801a017438a915900a618cc0fa805f0012192c32483650a7a08bc13f8295052e06dc1229129041e167c36282b98d8e3b0421a8ece845f050c11742b79d22067c6ca422f8c66003402e871522b2014c34e822f056e0ae40cf80810052064439782830e6236f46ca849b0302478a398c6970d3623344fd86c513fe18746e8472f8d3a00340408191033e017438a80530d2e36e47298d8f0302030c8b68d4d067a2402117c053005a08bc39780648573017438a800d00a60adc0cf82b91b12383c6da8d1b1cde381c193916c85730174335865f036e0914183820c856f38941228b1e80bf050c02f40a18dc2029a02fc05d07da016c8b2805f056e0a0c13f805d07da193c34b86310b4a18cc006871522b2014c39882b91d7a02846a0843522523b32398c2b7053a18cc397c6cf0f761cc415d42b980a601b48ea8065079e3a6c01387d11a5d0ade02e86970c6216941f681f50c661c5402d8e631cce06840cf823d0a7a363c15d91cf23bd017e02e83ed0c9e1a5c31885a503ea18cc006871522b2014c49f82972252017c7318e671cb2396c0d0823d086a14f4890405f80ba0fb43278715127e0a5c89486970c6216940fa8633001a4564029829d00be068415b8dc31b8a10d4362405f80ba1a5c31885a507da003438a915900a6017c75c8ec9086a448215bc29d00ba0fb43278715127e0a5c89486970c6216940fa8633001a456402986990d360d9415b83270d8a0ae45938b2d0e621cbc1f887bb0f963b3475886cf0e4a08f41e7826b000a01a249fc05d07da1a5c31881f50c661c54006869b045a0d9429e82b713d627fc19e89df041224fc11e8dcf119a399a15bc05d0d2e18c42d283ed00a63a4474a8e85033e08f41e78d95056e04bc399806d0f2e1b4a466c32713d507d602e8715001a1a7434c869703ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c3e587250e021a7419388eb02d2004c00880c304d609fc49083cd07923b4c6d08ea3033e159c10080c11ae10806243814d09f9047e0028069001a017438a91590546014c00a86b5014e1b843e487710e161a6472f8ddd07921cbc73185010aae396c226840908050016006805d0e2a45641518053002a1ad405386e30f961c94380817d000a047c8ed81cb064e23ac0b78011018209ac6b3827f009202420e5cddd02fe356a08fc00502fa01a4006805d0e2a45641518053002a1ad405386e50f761d7437187cb0e4a1c0400481cb064e047c0b7861700260044117826b04fe024449083c91a6d072e0be8069001a017438a91590546014c00a86b5014e1b843e487710d96002472f8ddd079206046908a89008a024c7038409005a11340d28066800b05f4034800d00ba1c548ac82a300a6005435a80a70dca1eec3ae86e30f961c9400482b102ca047c30b81cb000a00b46858e071a36080413541cb80d2003402e871522b20a8c02980150d6a029c37087c90d961a740e585510ace067c4c1893f1bde36146a883c90256019a49fc17f127e35224c1c0690d3a072c2b3819f0aa2017438a800d22b2005435a82a300a6029c37187cb0e4a059400486e50f761d7408f861702fa1b843e48771045e25b449f8def1a2e0f240498409089924fe006805d0e2a45641518053002a1ad405386e10f921c2c09781aa8397017438a800d22b2005435a82a300a6029c37187cb0e4a059400486e50f761d74034811f0c2e058c0be86f70d321a5c0e5819f0a9e125449f89831b0a3544095810a930705fc3988d48927f003402e871522b225b43988d171bba24fc6ea496d9b1e343c6c4893fa232200e0d9896c8e63014c097810a8c2f06046ee8dd503660a1413541cb80120054151800d00ba1c548ac80530d6a029c37287bb0eba01a40b2811f02c605f437187cb0e4a1ae419d869d0cae1a6433481a3039605fc0c08803018a08bc3988617127e122c1c98407004a109c0d79119002e09fc1b7826b1cb524fe06286570cd60bb408148038d2e1a6c6b88d7d1aee155c3518b588e63195c33580c5029a08bc17680fa8c2f1a6420180931a66140469e422f80ba1c5400a86b5054600348ac804d008a23ac69541cb80ba1c5400a86b506760a8c00691590d3237fc6ee8df711d609946f28373080d047e0be805d06760034029869d0cd6197c0db82411512083c10691db0b06012c183819f0246047c08c856709f600941b483a9079a0f247694069801a017438a91590546014c00a86b5014e1b8c3e587690dc21f2438586170fa208bc7348e5b06de377439880690e5e398c2808b0680d30dbc37187cb0ed21ae437087c90eaa1b2c1518009001a017438a915900a605f40bf8a891ab6381c022802d234a024c72b840907860fd41c8806902c6072c00b422f802a185c3e8800d00ba1c548ac82a300a61ad405386e30f961c943808327045e09ac13f893f00260dbc0b48deb02fa05fc0c08d6d223234ca117c0150c2e1f44193800d00ba1c548ac82a300a61ad405386e70f5a1d3437087c90d9600240d780051006085c11783cf00d1200e38a86b51006083249fc0150c2e1f44193800d00ba1c548ac82a300a61ad405386e70f5a1d3437087c90d960e8c00486670cbe24841e7822f058e230432285a8845f014c10b8241049238a41178dfa9243003402e871522b20a8c02980150d6a029c37387ad0e9a1b943dd875d0dc61f2c38086e10f921b2c00483a90b06230410b824100d2000c014802d02d237547378d1a91d7014c05386e70f5a1d3437287bb0eba1b843e486cb005e0f0c1b583a900d2160c10b88c18426200e17a83408fa3017438a800d0ec729b44fb8dd087f717c41fd472f80ba1c54397473180ba1c546ee800d1b721a74690819103021adc731872f833e363c363c12f034d1ade34c86970d46140449046b5854e484230bc2a3002a003402e871522b2014c34c8403080e104c89484090c2e39a472b82af0c22029a30bc2a3001a017438a915900a60a9c05386111b8234ac014919f1bc9184637287bb0eba1b843e486cb06d2008c029802f078601a41d4821722fd0a8e00a83a300ba1c540068053087a10ec21782b91ba239a43608eeb1dba44a474b819f1a8a0c9c6ff8dad0302017e097916c802b002402e8715001a014c34e86990d2e1a6c31683ed0c86005421d8435085e3b5472f8dc71db23b140d0819f079e100c2038def1d1636841b98327025e3a8c215916d167205f42be8a891c3d005600486970c5a190c31986310b0601741f6800d0e2a45640298699002a0a8c7338ed9054e0f24053805f0dca113c3dd84090eba100c1d4836f1d990a8e00a86970c62160c006805d0e2a014c34c83cf054618441d4836906de101c6f54611a2b21d743dd86e5014e0ace1538ddc8547014c02e8715001a456434b86310b0600541e7805f0c5a18cc34c82a30c22114c2a882b30eba1d7c3dd87ad0dca1be405382a71b72398c0cf854f1b1e125409780c302150ace02986990d2e0eb41d4849506de153c159461185460f3c00a80090d2e18b432186310b06003402e871522b2014c76a8e5f1b8e067c19382a71b421844097823722da387c0be8181151234da151c05300ba1c5400691590d2e18c42c18015079e017c004862d0c8618cc8c58e5f054e) (ReplayFast.packedGroup 6 0x20e6cd8e591d0a030c8f3403b83ea067c0b28083014a080401d8163a1ae37fa01dc05d0e2a001411180a502c605940be8009001a4564029817f030200ec2198439236636746b68d331d622a2488c8e1b04fe00b40d9826b0e4e1eec35e86f7002e1cc41f4c36904df12541d9403b830202940b181650d36058488d8d45085a0fc41f4827f05263b745a1826f1c5a00ec39383ed8f761af2111d1d3087239a2100c17d000a0024006805d0e2a456402986970c6218b41f6910b0c863af46f38d9b1cb23ad41f08181025e1844697872715121eec4d88222810707d40cf81a100ba1c541008083012f1ad44f5408383ea06840cf820102ca05f40028009001a017438a915900a61a6405386e10dc61b943e487cb0f761c2c38087250ed21bdc11e861121ba1b1c6ff87291bd60a742f883f704de1024041827f012e345a363c16302ca05f40cf8009001a017438a91590d321a5c0bf81810d8e04bc39884950a9e15440d546c79a92343c544896c8c2305f46f3817f030235ac6978a892232200c70b423d801a017438a915900a6029c37287bb0dee37746c7812f24364582100c17d000a0024006805d0e2a456434b86312216379c6cd8e591d0a06041538d2f151226c488e8e1683eb0014004800d00ba1c548ac8053002a08e40fa81a307761b0415480a70dc21f243858201047a369c3638df6847b080402e8715000a005400681f503460eec36082a9001208e48ac86990a02184486e8deb047a3672308c005001a017438a91591bce366c11ec12f226d0806006805d0e2a456400480050472014c00a81f503460eec36082a9014e1b8c3e587250d3205f40b28201047a3ae2100c16502fa003402e871522b20024002823900a600540fa81a307761b0415480a70dca1eec37b875d0dc61f2c39286990a02184486e8deb1b3a05fc0c08d6d1a662a2488c827f04011846280816302ca1a7434b869b1bce366c7588731030246cc29685350882159c5ac43bb80120174002823900a61a5c31683ed2216026c3218de71b363af43ba8eb5025e08fc3dd83e104471b3c03641f580ba002400282390e2a0054006915900a61a640ce8069064e0a9c05382230dc21b8c3e487cb0ee21c04392809b02d2004413881f51d723bac86e923483eb003402e871522b2014c05386e70f5a1d3400281f484731a64151895f1d7248dc11c42a38d2e18b488586431d7210c475a422382fa017438a8005002a067403482a7064e00348ac80530d32029c37086e30dce1f243e587ad0ee21c943a6809b04463ae4775823d9bee43740bf81811d9235dc69e85f1223209fc137422380d20a9c19381f58a0208f40b0c6992229026e002800900ba1a5c31683ed221618cc3218eb91bce3af41118eb480d31a647428e9121ba14047434015a3a614047314005801a017438a915900a6005415180051ba236e403482a9014d0016002801500ba1c5434c869b02c207d45a7809b0342394c74b893f0be23a1a04dc69902c21a6c0fa8b4f0d2e2d4c04d82a3002a0e8c004800d00ba1c548ac80530cce197c0d188eb0d82029c30c860f13e62d345a889210b52030c3228b37079236820fac1610136001402981f507760684394805f1b290eee04d82a3002a003402e871522b2014c0d186c10776029c15489b90186363a1ddc1f50776030c30841f581360a8c00a816303ea06844dc87ee82c3058404d800505460054006805d0e2a456402989ef13e6029c4f688eb87461a6432f86970cd212fc0d188eb0d8127ce04d80050012003402e871522b2014c37086e30f921f2c365870b0e0205ac00180c31b2a36140d08da7028606a403385510aae0f3c6d0845d0c8a36aa4f7c161013600141518015001a017438a915900a6059c1dd80a7137227b60d089eb9ca60aa474b49b980ba1c5400680530d32068c36082a91bba363c731849d0a021cc472d86f9080e1eb41b483730ebe0e9c1e18e568777001434c86970dc21b943e487bb0e161bdc1dd852b0342260e39482b7025e27cc39843bb8dca1eec37b86e10f921c2c04d800507761b1c308c09b0546017434c8da70a023674203861106e6366204dc00505460054006805d0e2a45640298107033a0adc7298e970552029c37187cb0ed224fc04d8e86927f003402e871522b20a8c0298005002a3a5c72982a9014e1a64203861106e63a0a0b0c16502c224860fa81a1002a07d4360819d0746017438a86990cbe1a5c33484bf0fde23ae1548d8f1cc6127462f861f18c51fbe0fa819d001201740be80050546003438a915900a6029c37086e50f921eec36586f7077606042268731093a34f45448e250c2f08cc88e444d80a6343c0a18a890fde36221ddc05303e6361424e83ba83eb05f400282a3002a0024006805d0e2a45640298e531d2e3784154817f0302029c6b18d270dc62a2488c87cb1c1e09fc35c872503e900161518015001a017438a915900a61ad4053800500d108be34e86990122025c00e8049080e108a100c00d00ba1c548ac826b04de06cc7168e250be2384a08fc241060e444a034c2a3002a017400686990fa2101c30883731b810016034800d00ba1c548ac82a300a6005435a80a70dce1eb43ca86e10f921c2c00282011cd2397c6ee811f0e5e398c35185570a7508060028069001a017438a91590546014c00a86b5014e)) (q (ReplayFast.packedGroup 6 0x29434c86670cbe16cc742858b1905232e5548361026d200e351858b19110eee34b83ba8ffb1a6434b8c911916186464247ef8d321a5c34d83270d462d4a3e8c6990d363ae47318eeb21ba0c9c4cf8ec88e5f2a3c0d543fb86de0fea395cc790a66317a19fc6990d2e1a6c5a98b4b0a662d1a134c4410d3a155c2b3826885670acc6f042698d321a5c34d8b4b18f631e4134833f1ca51c668b380a68e070a9489246f38d2e2bd2375c2c104f11ade0c086b68d9f1f2c3b445ed8d3210c421685ec8d8f38bc9058d1e8d6b349c9058e528c3f029c8b5810a8c2f3a2c2b08e8e8c2718cc34b869b16ce185429d46119392273430c89d48a771a6c8cc8b6089371a74040840d084e1a5c34d8b43168a18645a0444d85fa0fe62f88ab887d739a49058d448687199c32f86970685059e38087250ed2059a1ddc3bb0c590fa619d8aa282cf0c9c153807b02cd0eee318859b0c9d0d0e31686310c8216ba145c45313d20e9a004c28b1d62396421680091d690a2e1d18435085e396c0048ec484cb0a841558e30847b18645b242398b0a2d7a111ce471dd6199c32f869b1d7216cc100c58b16bd072e157869b224209fc13d81b90516389208fc60d184902ce30786152332059449740a58d823a5a04ec0290111026e76786670cbe1a5c34d85b323562d8a041cec50d3a1a5c34d85671bd6155c5ac406185ee38fa02fcd33052e003614188cc8013199c32f86970e2a18b4318863f0b5d001634b800d000a02cc05480b5001236ec6898dc722522bd43e8405d9cc6348472f85012252396a01dc6431a4639ec89487fc8013001405a80a9016602c402e87150d32377c6ee8d171bde44a46f580091bfe17c401d833b03e614045fe8061137609246fd8c8d0b9e31f201dc005016202a468b80b51bde44a46f5805d0e2a37740048dff0be21a6434d8de100760c9c1b68b4f1bca0fac2108b428077001405880a91a2e02d46f791291bd6017438a8ddd001237fc2f880b31bbe027400691590cd6197c6f08265064e37dc0cf8d85018600ec08f8dd48077014c01681b30e5609c2004c00501621a5c38c862c800b01740068699000a00246e190dd22161f42004c03b000a003402e871522b2014c34c86970d36026c0d0819f0d6a072c004808321ba029410087010f961b8c05386cf23ea0c9c5a98b4f00be18746ff420182d605b406183271b29029602e800503421ad4006871522b2014c11180a5014d00260e5809b033e068401d8005001a017438a915900a61a6434b869b0402002411c90dd0d9e47d4061832716a62d3c0b7861d0e0637fc3dd812f0dee48cc8b042399d82379c15c8433030246ca004c17d0402072c02e80050136068435a819f00760024006871522b2014c34c80a70dc21b8c3e487cb0d961c043928769077608e486e823d018605bc1938de11d0e126c09783fb000e019a11ecd951b3a0a741fd42399d0a0c9c308420183960174002809b03421ad40cf8715044608f20e5c05d000a026c0d086b5033e1c548858e5901063a141938200813700ec002800d00ba1c548ac809b06861ad40ce86c1055237746c788cb025e072c0b587010f9648a20e5c05d0e2a0d0c04d80050d6a1b041548ddd033a363c097800923a608e401d800d22b2014c34c86970d3605f40e581811a422a2402291191c0e024c01682330812019436587c90de61d9c8b083f905ea184c30f835d058232421a1c09b00ba002400282390076003438a915900a61a6405386e30f961c043b48343033a1b041f4816b0026030c6cd8d8f21ba11321f4c00d00ba1c548ac8053014e1b8c3e587690076002434c853b0d8e43741f48013018611361fd8d9c87d31a6436390dd001214ec006805d0e2a456402980a70dca1eec37b86e30f961da401d844d1b0a37ac09a83fb07d2042a226c69921ba05f4006805d0e2a456402980a70dca1eec37b86e30f961da437087c90d9600ec0048181089a1cc424a86eb07f634cc54486171c351bae1b483b28d8f05f40028009001a017438a91591bce366c0c08d2f1512185c70b453b82fa003402e871522b237746c781811a422a2430b8e0686871b8c3e587690e4a1c048ac8699068605b40b580130a760c9c7428e9721ba0fec743453b8dce1eb43ca86e30f961da472991d31bba398c73483f50d46102429d85510aae116472f43438d3205f41a183bb0d8e3a146f090dd02fe06047438d631a4e17c402283f90812024a363c6990d2e1a6c193861116a62d3c86e86a324690eee6ff8e9722360c9c13f816f002209aa1a1c6990d2e394c7318e690d460d8c5d9409b80ba00240028239001a1c548ac805301360eec3bb819d0ea21ad40fac6eb014d059e2f8829d0685058e6d385011b390586775850102c100ee002805d0d3207d40d0819f00761ad40b386c70106437488591f5064e1b3c02f81628d9f36b421c8d9c80bf014c02f4083833e0684002800d00ba1c548ac80531bce366c04180c3025e2862363c7151cb2442c11146b58d6a0a9c1548e8522163a5a35ac7151ca6396488586b482cf00ec0fa819f03420014006805d0e2a45640298699014e1b8c3e587010e4a020c86e910b014a059c0b48011018609c48ad8dac82cf07d401d80a50dca1eec37b86e10f921c2c0d0852b0d321a5c0b383271305029637087c90e16017438a872f1bb9) (ReplayFast.packedGroup 6 0xade002869d1a0e42ec67f8cd50fde338490581910d6e33120f9c5010fde27ca00ac09b00f619ac32f86970de60ad4318862d0b0618cc00a8e3f1d9a015c15581f3061a367417e822f036a081438e87bb236d08be34d8e5b124209e410f82c1057e25620f9cec50746067c6f589eb1d9217b405386e10f921dc48c583d307ba3a7c763837109620eca00ac6970c5a0ad4379869d0cd6197c34d8015061a08bc8fe920b04f2109c16082bf032207cc5a082fd1b0a36ac6878d890302087c45c41f3826e07cc0b288de845f19ac32f8015061a1a5c31885830c5a1bcc04d807b000a24fc1118239064e0adc6c68cdd1c86376402a80c3007a10b405c80a70dc61f2c380816902fa08bc15f8074856f0bdc0da80570d2e18c42c186f30d3a1a6434d81f315722ad4102842307e21c8438e837100921e5c3dd86e90e4e029c13589cd04fe08bc03983b321f20e7211cc07b000a338472f8ddd1c5e363c01e842d0172015c17e8b450e31088e34e869b084e064411c832703e60adc17e8e431bb2088c68f42b78d3636146d082231a1d08e672f8ddd1c5e34846c7840d03020bf447040158d2e18b4379869b033e00548fe920b04f209f415f801b00ea01ec0028cdd198a33fc67b8cd5139a336402b82ab086e10345ac4015833e1bcc04d83a300f624fc5548015056e391c0da8238856f14041b181368473015c0cf86970c62160c15a86f31c7237dc76a89ed1dd1005634e85670d321a5c34d8e5f1bba0054731855715f631ec19e8b4a8447060420688ec84031a742b380050d321a6c85d8cff19ee33542ab8b4a83e71a6434d8ab9156a0fbc559409b80f646341a182b9068e026c7438e35014a3a1458d836f0b1608046ca80c3044617c472986b523fa383c01980170d721f2c371875b014e45cc05581f2844708046ca866b0cbe0c3471a8343014a3a142c586670b6646d2100ce3506860294742858b0cbe199c2d9869d0d32041c15b8de10a0223ac2f88e530d6a482c0c081911235026e32f83430cce16cc33586970d36080471f8ecf2356126c1a18ecf2356197c33385b30d3a1a6434b819f1d921a8c04d8c89064e059472d893324160642100c22306860d1c32f86670b660ae48c6807b0d3a19ac34d83eb061a1b64100826123fa482c13c827d032209fc0d782390c3638f46c68dd90d8e380c1b780c3030200cc055801707da021230dc00505fa33346cd8d851b12343c4f7858b015636ac10f86de8473001430d82391c7a33742c289ef1c9508e630d823913de46ea30dc6990d362adc57e816511c908e60028cef198a33542c5818111c9080632f86670b661a6c226861b13de080471e8e2f1c960c9c2f882388db3197c33385b3000a1a7434c869b1a0e393c6d68ec113de0bf47778589156e2bf490781652416064447243eb8446197c1a186670b6619ac0cf880313de0c141b181370a02391c17b8aa28447197c1a186670b6619ac34b869b044638fc76791ab07d6126e1868d9d05fa2adc5888b15064e183c72d8acb0dd62c4a1f5cec50d3a1a5c0cf8deb0ace3b242ab86a31935088e1a183470cbe199c2d982b9231a01ec3358223061a0fac040920b0936186c10086c71c8627fc6ec420185fa08041938d8e8c371a6c4c183f9864e0fe2226c00519c20c9c226449b8cbe199c2d982b900f61a6c7278dad1dba3b046ff920f05fa030c05c8ab7237e0e9455843eb8cbe199c2d982b9231a1a7434b842703220fac30d8e431a3e3764206849b0302238419e89108c371a742138b5115d22b921f5c69b1c9e36b476e8d4507d60bf420683271565088e1a183470572463403d866b0cbe067c40182230c3647f41828363026e14047128ed51bee482c5af8d3c8c37186c73143eb80f63b741f586d91bfe2d7e20680af16b300cc8cf4b5380362cda58fc6670cbe2c7a5a8c69d084e1a5c17e8da11a1e366c206849b0b160cf461d4ae58d322b9457e4ae98d2e162c75a8d2f081a2b9c30c8ae895cb2c441f78ae49547140477591bb1545200e32f86670b66001434c869719ba341c67790bb100633fa5a7c49d18590fb61f686da969b46740444b47800a339c1d1869900d201d401f803d0326476c48e4b45842e01d25a1c2f7168128665a187d10fde28625a1c50102c60bf47234b4185f23632100c69b05fa366c6d6899f04012cde1298074889b001434d8cdd199a113468341fd9c0e06c40fe4b1f80ea094c2d54b078d321a5c731801515eb1a8c58149839cd2199c32f8e590b66260c551c5eb162129b66e28db90bde08ea4fbc1811a8927ce775869d13ed088e19386970d3627cc2f88b670d46088a4f9c65f0cce16cc34e8ec11dd614044f989ef13ef159c4fb8edc8c27184c5b24a1985ee393a4ffc0b9240e059a4fbc6990d360c9c3f78b4b0aae37fa4f9c6990d360c9c3f78b4d1c9e162477749ef84a619142f049ed845202e436f49eb9d8a02e46f549d59d1602e46f049cd800a335405c8cf68c3739a4333865f1cb216cc4c1861a927f24fc15382a51c6924fe49f8e5293930f1c8c54629a3f618a24dcc43522163a124cfc99f1b5926c67398e510be239fa29ed23f0a7a39424b6c65f0cce0e8c2d98e63130625b24cfc5f11b1d260e734858b1c5d25b634b8e691c5e363c35182fd162924fe1558e2e925f450436549219cb647f470d48eb9c6a))) (q (q (ReplayFast.packedGroup 6 0x15c03d8ed50c762d140e546c7856e3baa211c0050d321a5c68390bb19fe09c63518bb283df0d9434e819103de09ae15b8df683df07bc15b8d3d03e706042f588fa83df1a6477586d91a89043634d914504f1026e002869b1a0e3384034c5f1064e2cb202ec015001a0d94034805d0dd61b1c132809b03e6391a006c00d0d3609f40dc81af002a043471f8e731c3637ac02b8219016e1f32086c015001a1a6c13c827d037206bc00d827f0d2e18c431681ef033e043413587ef04ae01d2135c00519ba46c48e4822380ae1f32086c583035e008c00d8265000a199c32f8ce31c62364490e87ef00ae030c10285af0e420ecc3cb8073092a1bec093810c83df0d94011801b04ca01ec333865f0346088c0f787ef0b5e0ecc08d807283df001467f843703dd088e011801b000a199c32f8ce31cf61fbc28085af026e048c1d941ef800a33748d891c922a1003600a800d1c7e396c0da80571ce6001467986970c5a18c41b28deb016e017c3e68239044a3b32006c6970c5a18cc3188583002a099403d866b0cbe1a6c1b28803033e0c3409b800d04460c9c211803d00e601d40938217119609ac3d98d8d05760154596873307e207ba135c32700f6015c0da91890e421c743cb87bb0dd21c9c138826b07e209fc053919b016e05f490b8d84919709947188d91243a015c8c4913122c1108e002869b19ba333417e8aae847300f43f74223833e1a5c31885830c5a099411c863f1195003600a83650cd6197c34b86310c5a200c0cf830d026e160c132807b0d3a1a6c14b8191044618fc4658327084623740068d1e91bb015c0da88dd2312081411282fd1b5523760da80570e421c743cb87bb0dd21c9c138826b07e20a0c8ec80a6884719ac32f830d0d3638c46ef921d0846348a465c2651ca238bc6ee8d8f1cce015c05b82fd044a044a3e8c297000a33843e88ce2900700541b286c70dd600f43f7864f00bb017422647ef8bba01d2034c01506ca38bc02e806882db1a6434d8b270d2e2ccc0028cf30d3a3b2429a8531164a2ca40b6856480bf396c739869b00bd1f46002869b001a33121f6c6e7014d017602b801506ca099403d869b0dd601741938729119614046fb80b7165a0fc405386e70f5a1d341f64729856e39ea02ec0810882017446546eb8d3a1a6c14b81910dd60c9c39487d10a02003469e47d18d321a6c59347298d321a6c6ef8d231cf6060428088ee8dd71a646908ddd1cc61b660c0850111ed1b1e00286990d36338485d86b7864e2c9a226c2b71c8d0fb617b9204856f1404465416d89de01ca04dc05700f601a419381b501361b8c3e587010e4a09ac13f919b234605f40b681690186058a04dc09b1cee37bc76a80b72441026e21680a7017602e46ef40698d3a159c34c8ddd1cc6397c28085571755005634d80151b7a37146db807f00ae0aac03487631ba247f4905827904fa10e46da8d1304fe006c019809b169a02ac6d8409b800a3344204840d1b8e01d415f845a80d336dc15580571b8a01fc15886970d361bcc31889451b8e160c216806923fa482c13e8db51a2606bc10f844c80d337143798dc7085a1a5c3188583056225146db8069017236c2034c2ab00ae08a43da4015800a199c32f869b0136005467382b700d20fb4729444d815e1b7a034c015056e029471a8e87000a339c04d83a30cd6199c32f85f1089a0c346ca80690e521adc01e8b370b563a542c391b48d6f1a7469381910302186e17d88e68bdb3a2c743869d1a4e109c0c8840d0937060448640699b2a1a6403482fb15fd11360528e35000a339c1d186990cce197c0cf8069168e094c2d58e950b0e320a15bc015000a339c34b869b0c5a0adc13c827d057e0fae00d8074856f005474386f31d1610b434b86310b060ad474a8e351636015c03d893f13aa08a436f4161a2223a0a00ac09b000a19ac333865f0d3600541a3816119e638fc15b830d1b3a0bf41f58e5b07db09f401183ec87d738fc02b8ecf00f6199c32f86970d360c9c0da8abd15721874307861915762adc10285ab0e4219143cb89eb14910ade00a81611d9e1a740cf8aa91bd63b2435182b7064e396c9058d3303220604030836311bd0ade34b869b00c22af20b0c015068e026c34e866b0cce197c34d8161061a0adc8fe920b04fa064401183ed00f6001434c8cdd199a341c66a8cd9198a015c17e84390066060405588e7233e0fbc47142b7856e19ac32f8161061a005404d869d0cae199c34d8669089a0fac01e8b37218201cc2d58127076a42e41dc82ed06c60084254848b02ae040c0be849b064e17b42f88b2c8bdb393c6d68057242d126e7338e071cae39848c8857d07ae30521f5c66b0cbe0c3434e869b03220fac193849b0be22d6a24dc69b1c9e37fc6a28dad05fa108e0c088dc87d739a47178d211b1e377417e81810bd6239a15bc66b0cbe0584186801501360e8c333869b056e09f401183eb07db2d4c2d583b487d7001434c869719ba333468390bb19fe0bf457a42b7856e0c9c50c83ec856f39a47178d8f05fa2c1a0b0c01501360e8c34d819f056e465c1f5801b007a09f40b043eb8cce197c03980750236094c2d583b882c31a6434d83eb064e05843e887ef11de27dc6ff41618d3614040b08df71a7a17c40c088f287db1a6434d8ab9156a17c40b043eb9cd234846ee86b71cc5) (ReplayFast.packedGroup 6 0x27e104811900e1026e00680150775025e38a80050d321a5c34d8ce10fa20c9c04d910b165a2c9c1dd862d19de0fbc31f8b231a06108459083c119d5005600680050cce197c00a8161012e339c1238239012e3a1c00687151ca6058405285f1000a339c1238de1227217b204bc161002a003400286670cbe027c67982470472005404f816f000a33cc00681611d9e1c5472d809722b206cc76289eb0c8e10cc11280a682df01540cf8d9c813f058400a800d0cce197c0b7824703ee09a404f823984e206cc322823c82cf12ec2a7409f813e091c38a8097036618cc14585f102ce1f2c3d586230b0608e2145d12b1bfd09a612387151bba02ac89c8d2083ef003400a816102de091c0fb8271048e09a432281b284e31a7403a801d007a010c1d984290a8a1162134c6670cbe08f62d4823987d6083a0fbc00d0e2a456400a816102de025c0fb83270366191c1128239166e167c00e83b484731a6c15c80a700b21fcc2f88ec0844b1b9c3d6874d064e091c90288c105ea1fbc00d820c83ef091c38a80971cd2397c21c81f71cb206cc3238b530403167c10741f7848e1a6434b805906de029c37086e50f921eec3b8875d036618cc1458715077a08920d9c24706c60b2a0b7c0051a0e001438a8ce106c601a20b0c00d000a1a5c379910b0c5a18c431986410b0605bc6738e8713723a2c4ea8e851d2a091c02c836f078e0ea43ac87c90ee2113c205816082df003434b80150c62160c31686410c66442c379871522b21a640b78e5b1d8a27ac7588ecd054e016421783c7014e1b8437287c90f761dc43ae845313d20eb20b7c00d0d2e005431885830c5a1904319910b0de6182c38a91590106091c0fb8363058a09fc11c82a7047a05bc1008def1bce48c4057836f078e345c1d491830eb637543e581b30e4a4402100c6f3048e44e4100423da216015402c819f1b3505be0fb816e847307dc38a8ddd1cbe399c72c80b9078e01641b783a90eb21f243b8844f081608968888e56843308046f780af1a2d080605c80ab1a6d07de21a842d1d6905be1538247014e1b9c3d6874d240a0bd4089c3eb0419020e0028ce1139a33dc6778d03054e10b402c836f078e465200ac00d0e2a45640028699002a339c7438e531bc23a4412384370a02020c05280970be220145a38e8507f61da43e586e3014e02ac89c8d2681073a4421b800519ce091c6f087150de6442c74589d51d0a09a42ab805906de029c37186e70f961eb43b4879507ea14e4205849d092e3a0c6ca8e8f0086053c0384015801a1c5434b869b002a3b2472d832701063b3c35183631665020e0028cf3048e3b246f5869d0d32197c34d86690de6442c2b38ec50106155c5a58535169212d425f814f00e200fc01e819323b623c200ac00d0e2a00541b1811302de398a089c501022605be193842282271a6434b82711cd10056006871522b21a6434d86f3002a442c08981f70402091c1b182c5059609fc3198641044a05bc05c8ddd043237da112c6990d363b5472f82198a021ada0b7c0a70dca1eec3ae86e30f961c9438086e10f921dc434d816f1cc63ba475c8327053a0f1c59883a90b8a25a20b7c50102de377472c89c91ccd05be1939101002205ba100c2a70566398c72f850104d107de21a82a282271a742b3869b00b2396475c8eb51bce0c9c2ab87f0802b00146708327040100360068db700ae371403f80151b7a09946dd823b0d360d946d880b702261d8c6e88439014e1b843e4872d0432448c15d827f0c1a09ec0d786de822702dc6de8db700ae08ec0fb83f1026e086417a811283ef01fc11e80b700ae029c37387ad0e9a1b843e4872d0d360aec362827f22be08946e7800519a208ec34d826705060d045978d1303ee08e4595426b8b061ed210cc00519a208641128db5217e373a111c04300e500360068e35002a39ac14f805700f6378405b8223014a47d405386e10f921c2c396826b04420aec319863b1d1611742a88617028e06aa135cde100f639ac05b8e3500ae0a7c8fa80a70dc21f2439680a506ca3a1c0028ce70d323a4428083f9217e09ac70781b10dbe0aec3068bae87f3029473586670cbe19242d58e950c721ff2111ce6b1bc238d41108b1b016e088a135c00519ce085c10c80750082383a11ec6970c6618b2034c69b00d107be34d81ef067a08f429d41ef962618648d6405d8c1a3222006c00d002a099403d866b0cbe1a5c34d836500ba38fc7398ecf1bd6015c05b826b1d92067c1868d9d14620bf45578ad3064e18743078e5b1aaa1b1202ec01506ca0034335865f0d3601740cf830d07f209e40868291089a07bc6ff444d84fe19ac32f830d026e099403d844d016e28c41f885eb1c9e38b402b86c78432448a226c66b0cbe0c340f78e7e87f319ac32f830d06ca099434d81cb089a37646ee8dff1b0a0bf41fc444d826e01ec05b8a3107e2267c02a80a70dce1eb43a685eb1c9e39a417e920483971a6c4d891ff1659017600a805d03961ca2211c6990d362c9c5968501056f17c4775426b800a33cc6f58ecf00f61a6434b869b12be1a8c0538bb316661b840b287c912021c2c0c99187034d07be2f58a30839700541b2800d03de108c135844d007a1b1c03d80b700ae099421c80a70dc21f24396870b056e072c0398075024e085c0d582bb0aa218cc22e41cb8872)) (q (ReplayFast.packedGroup 6 0x332405f8129033633fc21b80a70dc21b943e487bb0e161bdc0d5810902160bd42968136810700146708ce323e2331414b82830bde27ea00ac0bf02520422008c00902be00140088083042e20f4123801519cd020e0048005010608946734083802200240cb815f0cd6197c1838499041a0fac00ac0110e2a00146798ce1002a17c46834069856e398a030c037002d005603f87150d2e442c379801510a6020a01dc69b04f900460048197012e057c335865f061a1264002803b142e339c7438e351bc201fc0088217049a094c7078e9505f606c40308261225a1ad415f80ab02da0d1c05291f50b0e1b7a030c07f1c6a24fc72991250be21c8405287970de61ba474589d5026500460028ce7028a378471a815f142e065c335865f061a1a7434c869b0cd201c4008920b04fa007c0bd819b032a3a441b181511d1e159425c82fb158615545824011800a339c0a28071024e01fc0af8a171c6a065c04b866b0cbe0c3424c893f1ca617c405286f31d16275421680a70dca1eec37b871d05f60044084403b8012057c0cb866b0cbe0c3424c869d0d32199c34d809500d20d1c0a2822f04a60d8c2d5803b225a482c13e82bf003e06bc0bd819b032a018403981510aca1172030c0970d3a109c10c809b1c7e3b3c0308d331d9207bc03c874f0689026e04d81368077195c00481970cd6197c1868095045e094c33380690b5609341768363042e0d1c01d8167043e064c0938157039638fc7678e1b1ada3b34173858714b1072e0cb809702be126434e86570cd2267c0e582f903e611540fb819508421244279849502221be43d6871f224a07f210fc65f0cce16ac0a2815f0932065c34e8669033601cc0a884b90aca0ee410f82390be23b341188ec684733bbc77282318d26428a0b3c6670cbe025412985ab0cd6195c12682ed042e057c24c869702ce064c09382311c7e3b3c70d8d6d1d9a07bc1738587154908c60b3819702be126434e899f03960be40f981f7032a023c16441f7832e025c34c869b02f646bc0cd80210df20ed43d6821f0e3e44920c9c14500e5059e8f88299059100ee1b183470012057c0cb866b0cbe0c3424c8193053247c401d8e1b1b3a01846b680bf22a900ee03f899f007607dc0b385f1026237fa117c009032e19ac32f830d012a089603a8145807e1a7434c869b0289087e4b68e5883df183c0f741cb826e267c1f781cb157d07de04b807f133e00ec10f85f11afa0a2c05f81f6843f38bc6ee8e691cbe381c73382fd0172161c10f871883ef025c03f899f0076029c37287bb0dee04240e5c2fd1c5e17c472740698012065c335865f061a02543798069042e0934129816d057e44b40c9c3630012057c0cb866b0cbe0c3424c869b127e064c72d806102dd064e09b8197012e057c24c869d00fe0fc41f7816703260be455f842723e200f40f991250e421e5c8c381ca83e70be46ac8e03240245520e5c6e90df6029c08480bf1aa202e46b841938d36363417b816f955e099c4ef416d8d2e18a20b3c0971c5e37746c78e5f1c0e399c17e80b903621b7c56885b9159101a63798009032e19ac32f830d02be126434e869700d209849058427056a18b41b1813702ce026e1f7809b05f22afa0b3ce3f00c208bc76640698012065c335865f061a02540b3836300d20b120b3c009032e19ac32f830d012a027e02090c08137363417b8abe812f015402b8d8c8023015c34b801110a6081204ac15f0932065c00286990d2e33746798cd5199a015c155807f05fa003468384390be2338489691fd241609fc66c8cc5015600cc5a683ef03362c0c3518cfe801b01fc02b80050d361bcc67b89cd085a029c37287bb0e3a003410281af036a09f4670400d8d2e214a004c00d0e2a00245364069a2720a6202fc24700e9005634b859b24290026006871522b2001400a800919ce3a1c7358e5300be02942f8806900ea00fc020803d03260a5414491db11a901a605287151ca639ac0028ce70496090c3248e951c1e0a5431c82811465017e7358de1016e001467387150a7a1a5c88589b91d0a01641b780a70dca1eec3ae83bb0c5a18c4319863f0b063a541d483c11d06010c03a82171d51002600a8365001a1c5400286970d3600246798e5b00be0c9c01e8b33165a05b40348ecf0c1e18645978b2b0fde1922034c03d0e2a1a5c88583bb0c5a025403a82430529002600a8365001a1c5434d80970012026c193809f00ea090c14a81cb00d238b414088cc82c306dc0f4409b86ca1c5429e91591ca239a46ee8439016e026c01e8075042e092c3248e670c721fec754409b9bba1a740c881f31a4100ee21684391db90026006801506ca025c38a853d22b21a5c885809b0c5a18c4319863f00760024193809f00ea085c1048243026e0a540b3816f012a05840d98ddf015a345a0d9c0b70156348a04ac09500e505be1f883e882cf1a6c3f640958d3a1a6432f86970cd2466c04a818f232e11540a8816682c3029c37087c90dae05846ef8e0b1a4606040198285010905861449120813f1a7434c869b007e00f40c9804323b610a447788f307de23b2004ce511bba002472c8e67016e016405386e10f921cb415d8217046245f4703403b8d2e18b4319863122160d9438a853d22b21bac040803d0346027c09b8501007637dc75c9237016e0164362827f2345) (q (ReplayFast.packedGroup 6 0xa9e3d887a685471ec43d2429d8f621d92132c75104c90a2e3a8877685131e5c3d742858f2e1cfa140c7ad0e7909c63d6871084c71f2c131426b8f961c5a134c7b90ca509963d48608802f1af400b42638d72005a02ec0b100a6017211ec34d04f908ee02b87028473030c084c055021108c601e8070845f1a5c87642258cee0bc2111c6970d65087e34b86ae84331a6c19a41fd8d2e1ab20fbc6970d6107ce33a848c83df1a6428841cb8d32144a0d9c6990a1d06be33a8492832719d4247416f8cea122a0b6c675092105a633b82ee82cf19dc17941638d360cda0a2c69b066500361f3800c826f19dc866413386f20eca002c00519f504a60028cf6821b001467940b3800a33ba053c00519d502960028ce2813700146704097800a3352041c005198901a60028d0280c300f4039405d9b4a019201dc07b018205fc0b44033951e069a006c0090332002403f869d0d2e1a6c086835d033a068400691fd241644b401d819104fe0b0400d862d0d8200cc58f805d016608ea02ec009021a1a5c34d835d001a44b4160862d0076006c03f819d034247f4905827f00662c7c360869900c20172019c00500663332030c0090d2e1a6c086835d001a44b401d801b057a068400280752175003600486970d3604340ce835d0d32199c32f800d00c201a457f8c8f0106025c16182530c5a322c2d580a70d81025e004819d0d322bfc89c8083800a333417d8cdc80d3003411d80090d3604340ce809703421a740b185011bee391c7318131054a0bec427916115721be40b287ad11ce1c7c0c780eb224a2c645224061801a08ec00486970d3604340d0819d06ba1a7434c865f0cd2064403080a500d2323c48e91db026e45d40a884b90aca1caa034c009034206740b185011c8e04dc30d4061800a42ec030400d80121a5c34d810d034206741ae800d010600f404d80690ec618b416180748137002408686970d360674006835d0d32199c32f809b001206740069139010501a604b807f0d2e0fc42808df71c8e398c03482a5036a1bcc15a86311daa3ba42c189ec8107002434b819d012e068415880831b6e36c46e58db90ec6344c152874b128a18c4055822904d5020e34e80090322043434b869b033a00341ae86990cce197c094808301370b0c129862d0135020e086869d0012064409486970d36067400681a106ba1a6404185f1221a1bcc3168567058204cc477826711a104ce32f866923b604dc8ba813302a212e2041c0831bb904de6fb81811a7904ce34c8697067e099c5108a1b0a66284a094c0090342067434e83ef02c614046fb8e4700d234f417d86f30302109c470400d800a333466e82fb001904368f4800881671a6434b810d02521a5c0b28939016624d2094c69b0c25029634c86670cbe1a5c10b82c3049a094c0b685ab0d820294280810d991e1ff4053c615190502967238e631a7a389477482a5050a161c8d0409b8b561b0402ec7fd0c1e017204ac04121c1020e34c8e2f1a42060445f82290436399c85f8e0680c3001466a823b0d3a1a640c88cc503022472019c00519a2335485d8cd9198a030c0198181015602140b586d700231f2437f400d800a337467082a50be200346834009800a19ac32f869b0012057c0cb801106c20c1c24c806119e6367441d8aaf01061c5472d826713be0a5c14a803d2291020e0308deb00c2004473991eb1c7e0d84335865f0012065c18386971b3a20ec7438ad30d362abc3f48055054204dc0af8499016e020c72d912d04fe45c429b819b1d91020e8928267221d018603f800902be19ac32f8197060e12640088361010604a410b8061142e37847358055012a38d438a82430a7a394c70785f1050202944dc9170812b057c50b805500fe126434c869b05f60a7c5628aaf07e245c413f8267225a394a030c129042e0024008808300fe057c335865f032e0c1c24c8361026e0fc41f780610e2a090c29e8295012a029c04d8dd51bba0be414089de8137015429e815f0cd6197c0cb830709320d840c991f10135029e34d8e5105f205ba04dc05505f2029a04ac07f032e02540a240618012057c335865f032e0c1c24c801106c204dc1f88129042e020c03f869b012e2d0c132809b00c20724128819b0266059c08681af2286029a0d7cdd91aa2259c05f812d0fd5029e34d80b72246029c55786e504ce1eec6ad86f700290436335865f0012065c183801106c21a7433491f1021a10a41118151043e12e463491e482cf17bc9094133832e36146c880b71be504a600480110106089400440838cd6197c0cb830706c200146738ce3199a04cc15082f90106256438a822119b901861b28197012e19ac32f830d026601fc10b815f04c6099409b83f107e60fbc0a281291bbe37646ea82fd0d76259c39087970dd21b0c05380ad247a02fc030412984ca065c04b819323e2059c05b80a722461b8413f87c9225a466c385817d0251064e0d9810d03260a2489141939a46382c728828500662d32094c1a70252475c1408d5a82cf025c7188d5f1c1648740d89133002905160cb8d851b22362405b912304fe0a048968d8e826701fc10b815f04c6065c002866b0cbe339c6718ccd054201541b291b1010644b438a827f061a448c1f88136812b1c5402c87f91b36442c4cf408380fe065c0028ce32362333466a80550106) (ReplayFast.packedGroup 6 0x263a2ecc5d90baa271a472c38d071626222dbc5b70b96172460e45bf982a16fc60748e3a19e0442469c14f00c100ce09880c3030202ac01948c9807e03140a580fc916702bc21983ac8bd715d401241d38cf242ac35241cf828602c40324033806617aa0e6c1d3039a23240e888d2839b07340e788da83a722cc46181d31169237e0e0820e91bb132426784d518a1158e291816c88ff118423f41f98ac61a8206fc1850156037a050c18502fe3e8a00bc03100f202fc04380ab0db61b5c8b78017014207e408448d5893a042a468c8d107aa0f6c84348d1a0d20f8483648cd8a32109a043c185010d098e03e81b504c5021e05580868ffb149437546bf9e6a3cec1de8f368c430f1c3fe42fd85fa1882228c6bf08a11b2636486949197232c83583e320d9232e1ec83db211123061e183cf079a41e245fc3cd07920f3c84b41c78d22071a429ccf9079633b241ec00d021920ee7b8840f1e05201681583c92059200e40183df07c24222401d08507c6421a3fec3c11ec51fee3368661097516c633b90b48b5b16c433085ac8ff319e435247f3811e10aa3f8c7f11e1e3bc40c08f0c8fe31fc477b81831e4d1fc60c2817f1de91fb6204839e8fd7117c34247e98a3214423eac5230a210cce1b583328fa304e478947cf82623c2a3e6cf13025a3c3a3e5c143027e04d47e447c98a2e1a823e1c61705311eee1298076800f1b443af83c905e2001c03347b9837e1d6415f82768edf09f416d821883ff06c415681fe8ed71d5c3b5462383820832144c2f30c460a243b747b788de1ed61c086728f67032400d82d701f51ec60df82768f5f17e42fb8c348a8f151c0fb40d581aa1ebc41080d712251ebe06980db1119035642388db01aa29f23d6c69b0d411eae312868703f91ea633d86948f4f14842b347a588da06cc38884be8f3f19e434a45038a62140a3cec08f052d1e5e33890da8f2b1e14250422f8d0e08ba3c7c78f1f2a102c7c8478f881a103c7fc478384d20ac423f47818a4e109a3bbc60b0d4d1dc628e84eb0dd51da68778480856f0adc3c146d380520192142c2850da51d9e04f83668ecb00a403391dd01391d8e36484808ebb060c7d74759837e083a3a9c3db046e15f44c74751a3aa233c084474f836e0904107474d9356266c1c4898a838f0474232816f217212ea0e2c1c5038e19ca30fc0c30c3d1d2e808840f201d075610e81b103a91d2607781668e7f1cfc2a9855920611cfe83b8557205d1cf60dc82748e770084396846b01f901c602080708e6f173c2e48c1a8b7f16fc2e185b918251c163e787bc8dbb170c84f90570b164222304c60905e1124e2498fc708723f0231dc3df07aa3fea249c42d09250aee38286dd010d002e21c85f1055202bc20680870dae0aec179800b0c75187e02a861e8e67013c012472d8ae61a3c339472ba2ee0442394c34905b60512393c527011e0652392c45f09861202390c45f098647dc240877d0fa91c7e07581688e3b03cc0b447198a3a1a8238bc51d02dd041623681ee81ff041400c80fe8e2b119c0b7471186f20ed2386c5650e1706841b143a1809a0e6a1cbc397003a0e82381c0490733106c1b983988e03145c23381f28dff1a6435046f985aa089237bc2d502d11bce08e8691097d1bc616986e88ddb1a4418346eb88ca07ca374c691023a0c1a373c52b03dd1b96348811d09da12e2283c5310a0d1b8e03d807f0dc318fc36fc4610db343ec3c646c58a3605cc0f746c383be1262360c4d90902033c0ca46bd8caa1a8235dc0f704491ae606d81868d6f19d486a46b585820d9a359c2c106c91ac619587410e111abe16a81448d5b0b043254657859e0caa329c2bd06c118fe23085088c7701fc21c80a0834f14640e540df834e037c04246398806101c1b990c28c5300c402a80ab0c36005430ed14d0dad186e0c280848c2f19dc0f546138a420652199c02f07860ccc304c92f00cd17be2f78f3901523eb22f7c0b101563c022f6c689043d17ae17c81088a7b079c0f482d702d114ee05780350822022229bc65d0d41144e2898431087641fa289d08f085e4202288c6770d41143e2919108896f1494350437b86fa0dec339449985a6436a01bc0c1006d124e2198fc28913122435044918a421a82247c0fd020a032486d40dfa3521c3201bc03705ce037a246c3750739122e00c807288a700a40c0805c87e70fcc11d444d8ab206a2211c37107310fee011839a87f3432c0f443f7a29a1bb21fac409089d0fce38f828106410fc60bf802b00b90fae1b8839c86ef04fc032437586ee0dd433943e980ca233c11c430b808201ca181c3030cca0c2a1ddd18f06650ebe03c917a875b01e45a643ab896e12e21d4c0ef21790e9e218918a868f01648e6434580f2478a1a0c5b521b10cfe56390a2813b01e404e433787be434a032c05300c901ae029806a80cf014c033406d80a601b2044c0790111022e03c808a84db01f4136416b80f605aa19ac05907550cce02c83a8810b01e404242f380fe0fda178c059074d0bbe02c83ae85db01641d6420580ae08120ffc05703fd080e02b820282170154085410f80aa043a088c0550221021e03c808685971f0c3db40178f76005a164c7bb0e750b163dd86f081431f2405042bb8f921d9a15cc7530e910ade3a98736856b1e7c3ce42b38f3e1e3a158c79f0f01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17dc4f941d182ee101c010801d02060dcc1c0837f047a1a6c86e83e7081209fc0af8331065e065c150828f051a0afc2a98969015a105432286430d4201d432a84bf0b5213cc3dc82aa815b10ac34f867303a2286c0e88021003a040c5228555015a27da0e8c021003a040c5c986bd179a23ec5db8bbd175e260429880db03a23f5a35ec68b17962b342cbc31513010bf645a831511ad0a860bb8197065e0cc411e82730d3609fc17e803985361e24203801d03d6085c2a9840700420074081837307020dfc86e8597082a1af401c40ad81b617dc3708bac807319cc25f84f3067e37c469c8ea51ae63a3473c8039030a0a84056459788561a7c325864f0ce6165c128863102a61a2427d833f11e6216440e874110bd1e2611e89688aa7115431c42fd82ee101c0108197065e0074081837306fe08f434d90dd082e10744b3856705fa1e22283c5f7176a23e45e18b910a0e2eb217ec567151e192c32786a10c6219543f7859b097e0bf4279855314891e2600e89248a0f141c35cc7890d712496547864b0c9e1a8431886550fde166c25f82fd09e6154c4928c4e951f1af40fb49678c96193c2b386a10caa07dc25f863109e61fbc2cd82fd0aa6259a11ec2730d360b04203837f07022a3c54a869f082a192c32786b3065a08f433985970c612a5634d86a10696197410c4a8f865e0d920bbc51902ee023c0b9c173032117ce2b886190be51576299855c8bd317a43524a6d871643aa0bbc1770dfd292615887c70f3d200e4018c208dff14640f7865b0dfd285e2fb8a16939b131461149238bee17d4636472197862ed447c80db0e422e7a476cb93179a2edc47d80db0e422e8a0bbc177061b29b40bc892b12461a6428c81970eda28c40cc8a490c5a1a8432e8655061a23b42fb86c7139a2a5406d89e8939b17d465848ed91da29fc5478a9501b6273254acd751ac21a8c6bd4a8f96ca2c5c62c833d01b6358253fccad0bfa32f2536c51914620eba524c51913de28c622a856682ef05dc0cc8a310d662edc522c5f7176928c64f68a21992617f464e4925924a324c6038c6501b60e2c2628fd88e570154395481f81ae036c40f4a1b8bee26ac18d8c569433135c26c890a942f17d465749ff89ae136460a49f791fe0c6c45c496d86362602476c9290bfa24d23a0c0db11d905de0bb851907fa1a64204817912561d0420989ff0d7a1c260cc892b1246065c4b6845d0eda1a6435089f7076613cc8a2827f057e01d4155c2ab02aa1c22509cb910bee2e4a4ffc17912561d0420981770a320ff434c84090d7a005a4f9cbc10a1b0c44564401788ba24ac4918199032e1434359896913e61db434c86a113ee0ecc2798ea51ae634e475b8e451dbe368c6f880d700b20dac21d801693ef1a6435086590eda1e948a286450c8616aa4f9c4c1075624524f7c22303ee1a1c31549eb8d8e17f449442ab9a12351c02a82aa9257006c13e4923818e040a48ac4d709b2130c5fa474182ee146421583fd07391c2648a85f701a91b1e2fa86578bee24aa20dcdf91dce155c76b42ab9aea35846b28d571ad2331c01a82ab087602a41d641778a320204148828f0836105c04681770d8d061e4b389eb030e248c35c87090bee1d0432b8b5493db17d42fb8c948d8f1a6413f86a102f2259c36389eb989a17dc62746c782be09840c386c701b6248e2fb89228d8f066413e801f037e040c6ab8d4f1aa635d46b78d611aba015c15580b908621b1a0c3c925030e2d5a4b3ca950bee2a5a0bbc28f0a1a1a640bb819703321a841b08b9313d2156632a81f70c96193c318859b0fde166425f84f305fa154e4b385530ab237d24f4c5f50bee31524eacc59139b17f4629496d94fa17dc53f48ed9fa63f6c2ab8fde82ef0a3c0bb810311d91ac647d8b2d030f036c16786b1030d23b628686990d4223b44b6899e93932f2c4dcc3111599267e4cf89b18bea17dc5df499f977a26262fe8bc8930732ec2fe8caa85fb367c7208ded1d1239d417e8cf492db06641b048ed833219540fb864f0c9618c42cc8197097e1554279873f92ce3b422aac4c10aaa154c2ac873f08fa3f522aac8ed20e61554816496994b617dc52b49679be2155c76f495f89ae136453849459bc6155c75348ed88fa3f742aa8fd0875f0ebc465ca9d0bea2a7a1d7c5fd0bee2a9a144c439051102b605683ae894719f42514007816a001a0e3c4ed038d1cde22088ec86ef00ac1bb426380ae098a310c3cf0c41186e46088ca83ab00b40ea43f18b721cda018c0310c3504ee09d83f0874f02e41d3434785520d1a1a2c0290689021e01880868fe7149c3f9401580aa005204ec0a9013924fe027839a9267011c0f6417582ea24be0f7867106712486332814492370b6c1824913803e00640f54911836e0842486c66f0b5d2406338830891ef0b5410c47af8482444a3b4c04b0205128e22f84a3098e1da23aec75d0f5e17fc2fe8c328f5f1d74654860318791d762fa87ae8947131c22f84a2814302843ae900c91e71f2c78f812d1e2123c628e81f282731f2c09c81411e1523be4558885071a22422ecc5cb0bb117062e585c10baa329a476c3c911a1047e401811f183d200e30a860f18310d06401834091d7292c18e8854866f200c7bc83371efd22fe5348be301b6241a401c8bf1005239e34884b30611175e2ec8c150bae) (ReplayFast.packedGroup 6 0x181451b47e38bee17ec51747dd8072100a3edc5f717811ed629986a48b1b1f14151858c8ea70b0c1b046b989c6298a29bc68f061100e629b80390e421d4c35c877799561b8e3028a348d731ddc37186050d711b8e3bb85190c0a1b8c4fd45f38be60ba23bcc691023a12e23bbc77706222c2a3bbc5190dc62ef23a9c0390ea61d5e2fb85fb14591d4e01c87210ea617dc2fd831113c11d4e2fb80390a6e146437187478bf627e2390c5590e13276c3028a9c8dff115432346e38e520d243d687b10caa246a2acc5f70ab11b1e220860b0c8d1ae618889e28d630dfc3da45598bf627622a9c5b50eee191a29bc0390a0f107428386050c06282a283ca290c0e30ca24bc41d146a181c61f441d8bf217dc2fd8a088833011c0494381972e24745274357863625ea0ddc1bb195509861308bbc866317e42fb8c36861b236c30188d882ef17dc0bb42e18cfa2ea20c3c9b914b505ce18a894a80730c3401c8187058205cc2fb8603187e0b841888ae6861b061c0b982c1061a0b84585831119550c360c38173058200e42fc8c3705c20c4457142e186920d82155c3570d1607da0c3c03904e6061a153c4c709ba2fca139c5f704c3180c5c341bb8c0630fa0c3c039177a05de2fc8b8482e700e40b941758bee296a0b9c145153a180c53a416386f210020a2c5f90bee29ca01cc519000205d400bc0010072005c20e829705320afc0a28199080e06ec4944145828a0b843a381ea810324840fb4017946200040568a13000200e4203801d06fe008c15080ad21ba0f9c0b9801701020cec0cc819d02ee0ce2040c16302be02020bbc665097e17dc3904017800200e4203837f054202b486e8017067606640ce83390cca12fc4764017802e05120b9c001015a25a2040c173057e07ac040829882e70a5c040c0810a0d02b634d82c1052e1074350865d01470ce40cc81448073000428c8179125d005e34d8536801f17dc53e4001801e1b1c3bc8000801f0004047852702e5000600780010d8d003e01c826102ee01ec0008079030e003c20b84130a320ff420486990d42195468880170e11003e01c8177001e028c2fb85f5101d028e40885fd1019003e130817700f6000403c81870a32003c13080a30bee1fda051c07b00f21f9435887fe801f1a6435082c10cb607bc0cb892b03321562000c17707ce000401c80a3082e1154492862d001e26c4056400f8a3e1a6c03c90af069634ec6928d430aca1a8c26087e7001e2002056c07b00f2201c3f287db0ffe1ae431f40a38002026628f856680730c3437f400f90121f7406d86e280031a6c0bb807b00f2000420a8417001e3444350400f943600041978273080e007420b841508261a6c0bb8079047a00e414682bf0d42191403a8d291a3234fc3a98cc280030cc40568a1b21ba05dc31982a70132003c00080a300f601e4204841d08323e7c7d08fa51f3a0ef42278775232647143ab82f1071e125c24e8fa31f1e0aac07f8f891f2e155c40f87e285570264000807b00f2049c0a780671de90a9e05682a7143605dc03d807907ce0a84155835512d2141c4dc8812815b02b4198ca1b07ce24942a9427387ce27bc2a940ad943602b40108406815b202c20e82a714361d1c19882730d3605dc03d802500720a3415f838106fe106420e83e7015a25a201cc197065e0cc4139869b04fe00e2405ca1b0e8e0a9c19790dd0d3605dc03d807907ce2a3c203837f06e6065c215828f12ce141c4058807102a1f6c3ff881301b61b62153ca1b07ce08f41538552943705e437f49c18bb6170c4e049f78c960afc2f146b78a461ada4f9c5230cea1eb24f6c311063625924f5c31b12c527a62e485cf14dd27562868caa8e8f0074203432b8b92172c61141d18e8e0caa0bbc17703a21b1a4bcc31b12f1272618d8986927329843608a54925300740f54923863a216248ec3111581235e237802483a31de40e847b98bee2f0a3d0c5f718ad1dfe24080cf0e4d1de6047852702e20642360c4610a4e140c3c6877d0d8107460bb81d10d8d1b7e3d085808d8f09f401184068caf136426e8c068c6b136426e8c088be7194424042a7869a27ba0e8c1d102ee43741f389250c5a154c28f869b21621a8432e86550cb20ebc31a85f5142e27a413086c701b617dc32b8cb118fe1184240877f05620a9c3e385f30f3e32942da85a88caf130426384b5124518d64ea90b10cae260c4f590b101b6235c53f867908c217f436f84810ef20ac485490f30f8e18fc3cf815f0c6a086419d86a68dbf130426384b518d5195e64587b91976118432b84810ef243cc31f815f062208645e48349162d195e26084c7096a31c22a9c3af0aa627a44f685f50cae036c50b85f709b232c436f8c7e8aa7275451089c913e6247449c89370aa624a24f9c0db0bfa260c63e86d91959272665e8c8b0f7232ec36cc50308c2136436c45538cf213642e48552926b1edc2034925924a27bc1a689b0924b27bc1a6835713920eba36fc6df0a05235e2fe8c7c8fdf0d5418347b9926a036c62c47898c1e186460d476f8c1e186464c4741899a138c5ef45538d2a11842a9450388c2140a370c4610a061364878879e868311c4339433786820cda35ec04f0739155664f853119190a8634d8359151d07460bb823d03a20aac1aa82a08aa743c428142ab84e61dbc150c9691392)) (q (ReplayFast.packedGroup 6 0x20b6416831d063e253a416c845063620b2341c5310d05186e30d8f6513f63dfa4cac12113290d064398340944b045c1844a238d1e08241d04a218cde19841834a1fa2961b324dcc4e109ba21c243cc68f0b5d1ffe08d815a8f731ee43ff41a38586068a409c04d0201202e34888128eff40fc7bf821d20ad0c663bf83188e8f292c18d89708e5b06dc47640a585a61cb204dc879098e13745b64083814a026c04142198336068410c42838cc6202a116c9b90e8d026e896822d0506026a4a9cc6112a631ca50ec3730049042e05f810a943710dc2894a13858209f414a426d8be209b2507c67102d127e6184819d06091ee63dc84e313f1210610788ec8eff1dfc420831f1295187e24e861e941700142d849fb87823daa4fccad515ae136457041a388b2193a0b8c17106aa04640d149f38be20a22363c371139117a636385e893df29444f2c31b12ed27763948a4e86831a441a049db81ce00924e4c2d705b20092439c2dd10e526561da84ba90e70b7c012481f9e4612747b64801900221bc2738be09003138426c88728eef20043bb881f18a10d5e1ab8a548ef329844e48bd28d0b118c29a8684897b04743bc84bd08de0ed23c0c08f0f01261608e8302914303ac0b3489f90d62f4c18e8a60912f13f437984f28fff1ffc57847dd8fba2dec5cb84d717711f763ee84dd09b22dc2414c829113e14d444b489d914214b444e431994be261418c886892f72b444c2831310d1032606480cb0ce525e629384288eff0c743bf435786ae2ee23cdc4450f351e662a28123097d05ce0b987988f370e1c26b90708f331e6c52f41738f3205ca262c4c5132913264bd897909be13245fa49d58c724322444c4dd09d222224d8c5f7054f0a9c5f284d1188d21e65b584d1171913164d88899098a21e24dcc68d0b5526c626f84c917e52656623888f09a62f924bdcc4b1126134c5f4497990fa131444d49759ff23c5c1e48ff492d312ec0cf84b492cf1e7c170869492bf0dc41db492f925e2ab24adc5bb196d25662e785d10b9226524a9c3ef185d154e33c87bf0fa6154c34a493d922a436a49cc38d07162f6a11ec60513b9026604c823d1485026618880988a1b143452b492f8b9629c2495c68d0ce617ae2b985ea815b02b40124929872605b2492c04f0736194601181e889431e1c25045058ca21412490c9e5220e24f248ec1070605246e88389508f2b1e543de491583b6078c01248db912a236a476c69122092376237872c91b728b42fd8caa91b306843d546af8d5e438c09b48958c0a17dc51a48118c0a05dc4fd476f8ede2044651484d80960582150c2a10bea17ec2fb8a2a905314c429988948efb1df4404481f89ca2fa240ac31f10ad204e23786728f1b033c87f477d8f1a1df423f48118c1a326a407c67d0d9243aa406c38721d5202e23683a08b1f1f14151858e83fb182c0fe480988c21412400c8010eed201e26c84dd09c221ca0b9c1731475200626d84df18151ffe58284d715c11f96578830f13591f8e18d831112b51f763ee8b8e8d731ae45388a9909ae2a0a35cc7e312be1ae23f1ca6709ba29ea3eec4e316d51ee657584dd15ad1e864758b7a8f372b4418789848f330c6c18889588eff0c6c4144777914a1d0643e84d711251ca618d89748dc71ca448a87410dc51d5e39489150d8e224c46e8c4a8e531ddc3ab87288eef310c62884d117c11d5e26384dd17d91d1e1d985ac8e53302c2628c668dc7312c2658be88dc319e433f867b16291b6631685a88d8f139c26684e310e117a62f484d509d22fb22f4c87309a2225a1a6c34d06c515d602a91688a071114271855a85670acc2fd85f5147110761f78c3887cf14d43fc43a1876616ba19cc533099a074a159ccbb0c0228d2155c2ab0b92175460842ab9952173c61042a1854218042fe8a28854332a43028a3284d30c7443240398cea00e2056c68f0aea19ca01cc5250f59000601c80ad000108f618e884c815b27cc2014081888a156a01cc0010cea145c3d6400f8a2e119c0074017863a2182007c16f0e020dcc1d04001802e003c62980010c0a283a007c081002e1f7400787a1007202b400b82a104d21ca2056c23d01590a8618885f715d902062fb8080828b1e6c3cf4081802e2e42007c00f002f005c04082a10fba051452d82b30dc6005c04082a10556061a159c2ab13a9020601c8081028a100a150c01700721f740a2817701030d3404082698ffe101a0a2c2690541026618b8846802f005c01c87e70132100a00bc145007200041f387e5002e1ddc1598c930c0a2892159c6790a0614c426c86e105661e2c2da87d70f321a94363855a802f287c3028c7c800300e420182690002005c3d6865d02e20ce2134c527002d051601c81450fce09a404c841c84d3051401c8269080515661b986bc84d3115400080170fe6023c1b986bd0531051601c81450fc615643ab83e70bee1d1c13485fb144509a623086790a0614c436c82b305ca1f5c2f482688e8f17ec50e46c192a60c5452141778bee1d1a0a2c039028a0b04201801700021e720a2c7b9028a05dc3ed86c1002e00043ce82bf06ad1b0601c83e7002e0004047879d0d820afc4bc41458f7200e41f38145002e20045498a9908c2140c3c6877d12be1dfa400c03907ce005c047893914a51ffe01182768fcf115420147e5995a) (ReplayFast.packedGroup 6 0xc6c415408788f20a44043829f01ae0da426e84c10d3e19d42b2880088f30a442598087053e035c1b484df09ba035c23c847d098219d42a188750bfa184c400887b0bba2b8c7558455072d184e26e88768a8721d433c856d05ce0b9436f44df89be0a44043829f01ae0da426e887e89bf0a44043829f01ae0da44dc8543100d0da633a87410982229419a88ad0d3e15ac22a8603110d0cd645685fd11610a7e26f867709ba13844214291810e19d40a0888d0cea216488385fd1121098e0278ad68407094c1b34087810e12cc260869f0cea19dc57a8367013e094c3868afb1c4d07b60d08360810f1a4c25986750cee2bd40378afd072e2b5c1ce840900460da41b9861304063aec76582f10eb6021c1218e2705ce0eba043d1a9096619dc7248aff12322bc41738df901ba0344713808704c607b469f82911cc9080e3498af500de2bf456b8675073a184c1b482170bbe42fc12582530b0624641738e091c02385414f83350ec22854101831116f5246633b8a4a8c272bd40378afd15ae2ba4581811b0cea0e5c26080cf0d3e1b8c48c856b0842184a581c4c1019e055a574c4c10caa196c57484dd15e212ea49dc5fd12752bfe72484c10caa197432d8da909760c2417d8ae915f12bf625984c1019e2bf4755847d15e2055a57ecafd15ea19d433b90bf04962bfc1738a4f09ba297a57fc6550cba19d433b8e1108fa2bc4184838095fb2bd4259867715fa3aac85f8e1105ce292a57ec67508fa2daa482cbe101b6241257dc2e70d712bd626080cf02b92bc633a8677070204745748c4a8eab45043aa49ff8cee2a8406d892c9357085412a4007816a001a48cc67713fd1a4e8838693098226ac48c4a718cea19dc5f48a7101b6242a48cc6930982033c34f867715d22a34453891895d319d404d4ae5834215924ffca8d123319d462580db12311a4e33a86e30982033c57244d78cea30144ff8be2896712cc26b869295cb046c0ab4ae38d3e15aa26bc4d7098226ac88386750fb92b5e33a83ea93571a7c4d549578c062f6a26bc95709ae28e660a85cb8bfa309a26bc957129a1304067869f0cee135c2e58aa1195e325c06d892d0ad6184c22d841708421cec3008a2c8b972534067869f0cee172c5568ca101b624ec2b5861308b6105c210873b0c0a28e24a6c6751299255e33a8ad712ae173c2ea8c5495af1304067869f0cea19dc26e84d915ae301445f8c130ad6184c22d841708421cec5574ad78d3e172460489ab8a8a15924abc67517c617245f3494d98ae31742e58be889bf19dc42584df14e123d633a86771506224c069891682ab046c0aa4693819e19d433b8693151a312c06d891909821a7c33a86e3114f15940cd8ac0896712cc23e88f4896712cc453894d136a13744c6494d929a31bc2e98bf4929b13742e88bee914f19d44538c4a8967130447a84b312ae1374270894d135620aa4a6c8f50cee22ee4a680db1175255e25984c111ea19dc4ab80db118e035c41c89ab819e26aa259c4c111ea12cc2e885d3019e19dc53880d701b621f448589ab8d3e065489c815c8967130447a80cf0d3e19d433b84b309ba135c1f185d91542325c65780db125a184c2b5913908aa0e5c67444b3982a130447a80cf0d3e19d433b84d909c226ac56b84b310ea22fc0ca913902a92b5e260869f0aca30124d5c4c10caa196c4b448f58cea23d44d58c570bb62f8a4d5c6750ba2174c5f448f58cea26ac4d685cf1315229e33a8c450ba226a244ec6750cee2e3452880db11e920a6414889d114d12de33a84b685ff16cc31182ff0ce52b4e254813295a30d4432941a7834e06ce0cd81b287f7006c1fd4341868200922a6c35106c50166344854d03ed0156029805500b23c62565c4650d22047425d47c98cea1a643e444a18d021284354476b88be1a048fb8533098612821c8c36d05e61dac1c846e588ca1b92562c7710a3a13ac026816e958714940b64ac18d3e063a0bfc18502fe3e620fac0b903e92afe55f8daf030a344255fc18302fe345255dcabb1f152af67c68fcd03023f4a55dcfcb03023f3a55cc5d3195d051e0988143028e3c7a55bc51d22112ad611f80649567471c0324ab18052019a557c6010bfa280a554c2d106511f3e09e87cb0f9d2a9e03e807b1f351cbe3978108889b02e42264aa5837e0832245c48b02492a8e0f38161153b0b4c02581688ab710fc219855a953303140924a97823a056a54ac0f302cd2a4e53d887311d92a3e216844e94ff272401280e302d129ee2b983b10b5d210622f84c714921202396c2d30e5a2102513c0f721fd1a9633d86190d49284633886650971136e5088a2709b620fa052c677014929d61048302943f0b0c3f4c34f06bd10d6852825686df1a643f44211886e10c421f90908383070410840c1805603040bf80b102d6287c03342f1886a0dbc1784015810e187400a4a67878641d2530c0db09051d8e3b1869494a7024c14d4a45a38a019a3f3c7e70c7116962d2820e943743fc0f549798a56286a39dc08f12f100c605580308e2b145c38a473180461cea304c2af245d001e1ea802f00cd000e09780070792433c39880130006182251bc677092123660ef90da845f23641174a358c062c2a519c0cf02a528be16c816891e313c44784a2983be04da4fdc35306c5195e32b8be509c6313a382c7050f3d))) (q (q (ReplayFast.packedGroup 6 0x24ca05dc1270cea38246e98e211c3a384405d84f300922b5c2a88e150e5e0f246c3814f19ad04ee1b3865d049a23b409d81e70412193c7138e091c3a18f41f88bbe849b2b242fb8acc83a703541738099019e1a7c33a867703a60d9c5d38bc1172e05d406d8bb911fe065411d8b7b0716093402382f91d421c0c1ce802312661e041cb42f98d3e0654023867506ce2e5c5e08b7b071619dc222844b17162f3c393864f126609440118153033e0e744a2424d8cea2e5c5e08b7b071638441cb87270c0a27f211dc677047605ca0e9c0d505ce026433a81d318962e5c12682f7802a11e2126c67502ea31448838be918ba2534121c44b1dae093c70e41d381aa026406d824303a60bdc067824d02a6057412782410d3e196432a86750cee05d425884ad0b5e0be40ca8293008e24cc011839d05fa106c06b8c0a85fb0bf45e08c15220e170465742fd8b6e0bf45bd9107184d0bf61c582630c423d7a17cc9ff124e242c49885bb0835074e06a82e7010e388412180db01ba026406781d3027a0bde6378ba7220e17f463b41d39ba6085c09381d305ee053c02e8cd685ef054c6c3824705f638020e9c1d3161d090e06a80db05ce026404380cf0d3e090c17b817505f20c3c474810f16090be60ba869f118e26fc087c195039a374c7108e1d0aae388c89c810e839b19dc0e642f7936a0c3c57c424381aa0b9c04c8015174e08f61a78362802b0bd4067811d02a60a7c03a91391ba638746c380431a32384420880148477047489c815283cf195432e9105023a054c121829e83a717f458e82bf0c0a279a06ac67701aa297c33b8aa10bfa2ab435a823c82eb1a7c277856a827b195432e9105023a091c0a940d581aa0d9c33b8a5701aa0d9c33b81748277195432e9105023a092c0a9412d8232054a06ac0990d3e19dc06a8567027604b40e98a5714aa079c4a581730ba204f420d41e78d3e159c33b8a5514ae094c52585cf0835074e1b181d300de0af4067869f0caa19dc32d811b033212fc0c78ad7233610ac55f830c83a70d8c067869f0cee0d3c0cc818f22722afc17e413d8caa197432d91050de6167c2f1412d8d3e159c33b8a51150a0d8c096841b04a6254418a834f148104ee34f80d50ace0264067867502ba054c08d84f2825b19dc54383770ba2246a06bcd010a863b5a06ac099010e033c06a80d702ba043e256815281af197433b81a106c61ba452b81731476091c1298a4b05ee173c0a78ee081ab19dc3858a508133021c04c812d027a37c46c1819f0d3e19d43dd40bf8ace225a04cc0d7010e033c33a809906ce1a4c38680bf10b2036c40e8ac102be03542fe88670c9e16d4295867510b21a4c33b864b0c161e840e9838b113e15243be885c81ab19d434f856710be13f439f40bf81ae02641b386de8133026433b86b9108d026606b82e7062202fc06a813b05f2335c71380990b9e1724087910710f5026612386550cba19dc04c413b8caa197433b8095049e0904680813b0133026434981cf869e0c1209dc6550cba173c2e4810f220e27e4428410f8cee23aa06ac31b05ce033c34f86750cee20b406d8817032a08c40e68cd6817f035c18d80cf0d3e19d433b80bf01aa20b40f380db0526065440b40d5817e035c18d831101aa093c08740bf80b6035c18d831105ce374c09d80b11b66065c05f410f805637e409d81cf1b9a1b2c8a68335032e36a206ac0d70cea19dc08780d50b9e172443d91070f41043e02d80d706220b9c0678ac1047609040cb810e8477033c34f819502fa16d4015805b01ae0c6c188867704b60a4c49981b904c601ac3659135047601746eb423b847601746ed40d7819e1a7c33b87e3109622b417380d7032a1ee4030883f10561f9470e483f819e1a7c33b884b01ae065445687e519ad20ae3f1867710960b9c3dc882b07aa21f2415c677109619d4067869f01ae06544568605107e1c9c14983971c211f961498605107d1ee633b87e310960d9c3dc47e3825a04fc09e8d8319a61f8c1738dd30f7202541b347e3810e37c434f86750cee2a3425687bb8ace13f206bc8f501ae036c41347b98cea21a406b8b968ec3477404e426387b60f841e78ea104c63aca05fccd7017e361a3add0b30b011d061e48e148e1b19dc42d831d14a11b7e33b86930d7317dc424469390c219dc18e8a568c2716cc2ef43778cee2a1c2e48a8a821f335c70e8d87047e02d405fc377017e233c087454387923aea26fcb0d05862b2226dca690b7229aa259ca870b9e299223ec9e5174d0bde17b8e3305f6364a17cc7bb19ad0bde17c82f71b1511e633a867708f21f9454144798cea1f8c33a8677147e0c544a74335817e043a0a0c67702e5021e0a084c1019e021c0ae41cd8526079a043c141010e033c0e6833486d319d433b89a918960c6c53c43358982055c34f86750cee2bc438686e30d7204743dc830f062226b20e6c087096611f48888de31d5611f426080cf0d3e19dc89c829f0bce065419a856b2222191470881cd1a510cd633a86770d72036c50c892709ba24120e6c1850536073214fc677008207ac0dc81e72272027c14b42918c8a179a0a0c141010e1304067869f0cea19dc14888931096036c4138319053e229c452429f866a154445686750d6a181426d42918cea19dc148884509ba210a148c0870cea19dc41684dd010e) (ReplayFast.packedGroup 6 0xafc321810b051e0a4c17c83771caa38446748ead026608dc74e85f11386173c4e7410b8c86010c04486590caa0afc160827f021633a420d8ad7217231a408e804f009a16ac14c826f02a9042e17a8089057e0c3c6348133076634a474e810b053e0da2187c17107c60bd4021808900020afc1608495024609341a883350221042e0b883e30086022400082bf058209fc0ce8199049a0d4419a810b047236fa14fc17107c6190c02180890cb2195433a82bf04fe0a7c7568ee3072e42e463484550b56048c13784fc853f00a4054807900a60bd433a8439053e0eb41f68409245a0e5c22c8ea51d0215843048ea6853f19741578e811d1a31a425886ec82e3010c04480010cea0afc160827f1d563b5c6808141072e2b5c17c864300a61024209801b004e013c69f8eed1d960a64054843904fa0eb41aa82af1d2502260b883db00023b5c3218eed05820afc0a0805b0caa197433b831902320c3c1838089051e0a4c0d08e651c4e37e4773807d055208cc8fc408982e20f6c69f80a905820afc33b8319024e050417a83c31d7600bc02d86550cba0c3c183829f06d202241d9429f851a389c0cc823307d237320b8c0010cb2195432e82bf058205c476b8d010282190c14f913900ee010c2d482991d761d641df8ee1029e0c220b8c677057e0b040b983d70782000432c86550cba0afc0b88eb319da3adc03b8643053e44e40a785a906121d6414c417185ea0f5c00086750cee0afc160804319ea33e432184170836046404484f3076615840118021003a0da413e81711466040c663441b8cee0c6220bcd05051e0a4c66f8cd70afa0e0467885f11386176c6554381882e058a1bbc00105f20afc89c8293051e39547088ce91d423aac03e82370c860f8c7568ea5055212c425483511d4e10fc88e8de286d3008c00e87c2821700a40548675072e0dc456b84090766013c026809d092a1b6c08591c51aa608dc03243518cea368c6cf8d97072e2b5c22a804d09fa28cc6a3434985ea05ca19ad0cf0da2010c00083e306920cd414982f91c2200b411b80650162378a1a4d0cf0da202a40148ab4866b196432a8675057e09fc6948d351a7242e41cb8ad70c8616ac22a804f09fa09bc14c4089824e1254021830f0222022469f83db19850c3e66583db1b51022601a80430cea19dc15f82c104fe1bd48d48089070e0e2462b872914f90c3637a91a904fe1024044c089013a02ac669426f954a0bd40df8127146609bc24a84ef08b210241878ad7009a331c684830d1a8d0c3e6948ce91b2e0c3604e861d022109be33a867718d213cc1d98d650ac2008400e827d02e2040a021c0010cb2195415f827f053e44e403a8077007e0a6400e804304de3a846948d650c860ed41d9811b0b56365c55282f50c52378a137c27f057e000403b8075007e44e414f8299003a035c00d86550cba19dc16083d704de191c76885a5029e0b16184817284df01d400e803f00ee44e432c86550c860ed41d9811b0b562a9417a808b1a7235cc6d186291be1022e03a801d0766125403b8127004e00fc89c829f0d3e195432e84ef060e065422c81990812022c6a98d091a9e352c11a857d0302230a045c677157e09bc36d808b1a3208d417388b484df0b148b7810b1b0e00dc6bf40d7a272196432a8ed71a7e35e432183b50766046c2d58da9154a0bd43148df880030afc220800107a60ef41ea8ebb1a0201d401f801d1af209bc00a4001857e000489c80d705f23aac1f08ce885f3012456b40d78882035c1e383e119d90006220869f0cba19d433b82bf05f20e5c17b842705320dcc000839c85fb197433b8ad70003006c13e821900010be634f86771d5634a41f08ce9053e01d4708803f1bc608d40ca8d6505ce061445a42f78d3e19d41cb804f084e0ae61b9839c84bb11042158d291d32058c04e840d1d39093633b8243824e0c620bcc17911ed079e0f3903d047e3d120f3c233046a3d520e9c7cb0f9e1f320e6c3c9077a3d9a019d01720ce401481c80331f8906b622f84c7090102860508abc8307199433785a882eb082412e413d8b6a0f3c468413b83063e9a087c665121903767a485f11ead03560ef88a081a311cc0d340bb8bfa23f205bc1df052902662668086802b033c33a86770132035417381d3062202dc00a80bb05ee04f40688aef220e0e02068c675027a2bb42e481750cea04f456a824315d502ee33a8b8d06d2311488385fd1891005605b80d503a60c6c18882e70132021c06d8015017611f45cf85fd174a0afc30289f48177021c04c80d505ce074c188831b016e036c00a80bb220e08f457985fd15ed02ee1b1833b010e026406a82e703a60c4418d80b701b60054067869f12ba22f41a48351032a2b044b589b7039a057c4f886791c3a1d1415c87430f821f642a986950d4e18dc4d94015819e1a7c0ba80bb01a2005445b810f12c1034609e82bd01a2137c30089e081a317f430289208177033c05d813d159217f456782bf0c0a277a05dc677002a05ca05bc0d503a60c6c04c80cf0d3e19d41b380b70e5225dc06d823b032a22e205bc0cf0d3e0d9c06a81d3010e02641738311027622740ca8675171a036c06880dd173e0c6c0938b6d0b9e0e2c05d81e71d56378c73680b71d4a09442798ce90aa22acc0d641e78d3e065402386750cee0e5c1ce87270046)) (q (ReplayFast.packedGroup 6 0x437c0998ad309fe125429c8ea68093160c20d8d431a5a049c2cf8d1d043a2c043f081fe8077011408140318cea19dc53888bf0ba20222015c40b019a17c43b986cf05e5004615f82c1002202c40548dd323063452008c2bf0062004401580430c82178c01d82931c22387417c87408077014c33a827f0076384470e8e2b072e0f242048e150b3e0fac70082ad1a32009c459403b8d3e09fc14682f71d4210ac72a8ead07920aa474c825d0b3e058c36b8e371d3a1c8c0da826c805700440188675057e0b0413f802b1c3a3a848c1828d009e093469a83690fda1d92015c0110062000433a8677057e0b0413f803b009200ac6f18d29049a0d140be81850ed23592015c2bf051a0da434f86750cee0b0413f804f073e1024213802b1a2a090c3b2402b8cee0afc02781eb036e19d41468369073e102400082c104fe093403687690eca342401580670daa0a2c05e8d11080e13fc060406d8d3e09fc0be8191068a347405e8775238a089c03640bd8c660e9c0cd8d3a809319d433b8dd31c2234640a1834502fa06146a9804d020500ee008867505263844024839900220a4c70880491ba6050c00086750cee18cc70c803b00ce00ac6a98103011e0e5a01dc42d0cea1b54145844f08120e5a008c031057e0b0413f8633070a00bc05e80c5052638741ea814300ce471436a87750022033470c40118526050c03386cb002238741478e05000219d433b863305160e9c711810108061fcc04681030336354c6d9803b03420c9c706410189fe142c6d986750cee019c06086cb0da2354c0088271008a040c080817d089a05ac71080c3029a361a062c27f05820afc01880bd005e0e14000869f0cea19dc319842b018a34d468c83d5051a09341b480670daa0a2c1d38d3b019a34c41ff84ff0a1634440c880c10ed23422066c40b151d031600082bf058209fc31980c500860f541e185e30c82387476d8eb30b060a3472e82a902c6045476140c5805e031470e853b0db647140a18066818b00bc33a8677049a019c1a286cd02fa06148d487690a7635ba05ec02f0cee374c6f6918307aa345429d86db238a090c0334031857e0b0413f86450c86010c05e80311ba6378c6fe9183051a34541b48ddb019a37c40178675018a102422a809d09fa1b6c0938a44819b190c6fe8d150c8a37e46f18043018a11542bd84d6818b10046f4840f0be22f62018c0bd0c8a010c32186590caa0afc1608633018a160c2d585a9045e1a7c32e867700620ecc0998023003a08340f58e2b1c223864066828f04fa3464214821906aa103c7118e0d0d462f72018c27f092a045c8c181b70f5e185c17a8123004e012c12680670d961b348a691a9006204440978d96806334fc0188d78825f475436586cd229a46a40888d470062343208bc4951c4e38440668aa505ea048c6c3812f0222233c8ea40cd9c5619d414c8e0505520e0470c836d0be230445f2838d0511031632280430c860afc062874f041e389c7158023076a38542c28116818b02f432280430c860afc16080c523060a341b483b5019a3aac0a08eed1c92399475d82f506d610f41a3858b077503360668117983a26442e88c0e822b0db420789f2818b389c7158e010b0e08ac4c840bd8cea0e5c3228043000219d433b82bf04fe10242108237051a3464014809d0db647140aa80671aa6049c409400184c6007c15f86550cba045406282c10cee05cc184820f0b060bd418c8127018e00044898021003219d431980bd040a0a7c016823304de0e7416283d5022d0b166df83e91b2d0a7e33a8d871b66387470a8239085e0f2419986fd1c220a2c1fa90e6817b098c15f8115018a0b0433b817305ea0c640938001122602f401080190cea1914021839d04de361c71387511c2109be119897084c70afc08a80c5058219dc0b982f50632049c0638001122602d40588d831b5e37b46e982390c8a00b411990cf00861b4403541158cee0afc16083190002016c08a8152840b16942cf8646822f0f0c7594001857e006403a80008213195432e86770589033606685870b123afa066ce4d0b0a38ea000c2c1057e000467a864500860332070c30d198503363228d010cee244c66b8019004219d41ce8ce90afa2dca000c2c1057e006420d8141022e332c17a86771226335c09380bd004219d40668001073a178c320810919d2160c68286fb077a2854676859f19b60ab40d88204819b334c05c82c1057e050417a841b024e02f431980cd018a038466581090dfa0a2c1318cfd018a195432e867703420c1c0b940cd857e0b040668cd308821a7c2b38cfd0aae19dc1ab42638862008400c8675074e113c2048093073e34542088de2819b197432d819f033603320aac13f00cd022645d898a80870afc00080890086055476b8ea11d660f3c8888cf482ab0b0415f80890086050432c86550cba190c2d481551d563a641e583cf1d4a33a403b9139029e05c4184415580860b0415f81410cea0e5c888845502a908de33a829906d21af20b8c7590e9e0a620aac677063205c411b815510a508de6808ebb079a3b820b8c65d0cea196c279889703421ba20aac6550cba19d432d83e3079e3adc08c88970217068418340438cee0afc1608043021605ca021c17100860224000869f0cea33d47508263072e0be414c82fd084d042e0b880430112) (q (ReplayFast.packedGroup 6 0x9ae3468a7a84c701e4553425d88ca2b12126c43b0c3d090e239828284771a443cc41d583aa132211bc5cf138108d65f58c030a662fe2119c04b21f9087e09881aa843b147c2b540e18cc62402024c0e100920f341e283bf1ec50386070821d07b20f447b4421da0d20f7c7af40e181c241aa0d2c865034a23ea107c20f14b5086e34b84b684270b041a98360841f0ebc35a8708840b147c86a41ff8a4215920fdc3b72111079e28f8a3081c303848424111979625b452d406580ca32dc30c8cba80cb183c30a8cb280a732e4660860d197d004e054802900ca1b2c8a6914100f2014c21d88d5093a1f7c009811103f60bba05dc0bb11f1075e2a586c483ab0754268888883ab075426a84e117bd075643784c710e10716291816e837f237c18441b98bee28120dac2d10e0d06ce3968498828f43fc24c80ef02c105060a08146836320dc2fe8832800710bc00141a986a601620cac7d30e861e2c282832882f706cc0bd41899ec610347b0417d8f1e3fda0b8c17102fa26820c2c37b0765006e00d801f01f905f63a68171070e263a0b9c04d091905c6472874c82d710ac28c84070849058e34381f682ab032c46b414f89a20e942c69102815b0b4c05280ac808b011404941498d1a08248828985023a19c40d084b8828308a40f340bf817e17040a085cf0b8632920a0c5c1028232ba0a3c1e7044e086c7a341418b82256a09fc6870bc500d601a80ab03020aec0b54019803e00640f4413988ca11a4511412f82320b6c3f7412d872a158a08bca9d0931045616990db0dda079409080248227047427781090412082c24c811308de0ec425d41138216012c0208158821700940718a1a82130b4c47641018042007407d40ff81fe3f9c09a8f3e81ff050c0988f2081c301241ea8f6a804f051c01340df89da1baa06bc26720c1034e33786610609033609c88f2818b14045a740c1884a437428c842a817f16fc1f885b7184d02f61888a68816f133426c8b8c816b2a8c3d7409d88b6147c22e40998b42169c339408b83720a3413b408988ba42bc22d40878c86117203bc1c504f901b624e82ec80d70dd4399405f91c61d7a02ec247022501260248f65079241c2024c3bd07863dda021c7771002201c27484e3111500f686d90ff0077012c07e403790ae293418e8b8a80630afc05b402d895e129c3394027804e3cf409a8fe4804f05243e840158246004634884b880030054008800119a5005633b82bf058205cc00a80010cee0afc1608027005a01746a7806b1be100b601382c1057e19dc04c8318804f0b0415f86770632049c17a80150002195432e814f1b060c2418380272272374c6a781991b5e2afc11c83f7006d005615f8aaa800319dc15f82c106920afc16080150086106c0a982c1057e0044021841b024e0054665803119ea050401680010caa1974183803d009200ec0b840498416081201ec6550cba005416082bf02820c1c16082bf028200c401e8086807702e433a8677007606240be8ccf047245bc38781a90342155c67e4043857e0b0433b8173057e00b404380150062195432e830700ea006c1078205007b068434f86750cb602fa013c041011100560188087005a004415f82c104fe012408384c108360504093814d0602331c00a803d19ae460c0448cc3004e037a01ecce50caa19d433b82e7149e297c4a5845f0cfa08d468086411a0a087c3bc86a30f2a1e7a018c087005a004432c8655057e0b043228643006200f42d4874f02e2234c6808d0519da335c2c2823512fd00f633a84b100da13e2018c087005a027415f803122fa02d404440318c8a010c22080110d3e0afc13f805f0036007410680b5222201dc01e8151032a0a6406b808b0062359205ac01d076612540138011057e0b0420d8ccb02a6049c2778111008a038422c405f80be2b5c6808cd719d215f411a898e813b19140218643005a004432c86550cba196c15f85a9041e084c00d8307034212fc03a8d011a0a332c6768cfd0b0a12745f84087857e0b0420d8087057e0b040364087810e026615f8aab02ad021e15f82c10836021c0ad40898cee06dc0f5406b80d60d5a016c02d010f0b0415f841b00db19dc08c817280d719d4043809909862e5a02ec69f033e1592024c677029e0c62016c2bf05820422008c02d0d3e012400886550cba19dc15f82c102e609bc02186450ad6159c02e814d0215017616082bf009219dc0b9805b0259012633b82bf05820c62016c04900b6000433a8677057e0b0418c802d0076057411d84f2805b0afc160867702e60bd418c8127002208cc024802d00b605f4036808902a6062402e8daf1b0608e41f490cf016a1b446f6806b0c8a010a02ec233005a0172044c675010b0474279406d85820afc33b831902e6016c08c815a8093012400882bf058209ba024c01103920a6401680010d3e19d415f827f0086191432085e30b06012469a8edb015201b4720859f037e3acc1e18ea1072e1024213809d143a1b6c02691c51ade04fc044406d815200b433a8677043a06c40ff871b226a46a413586cb013a02140ea81d7160210240be80d30712049c1cb80ff1ac9012615f80430bc619040088677058202d41e4804900da090c016808984660192036c3c907be0f5433a827f0d961b343c991a9013a10242228443081a0e5c74e8ea51d32) (ReplayFast.packedGroup 6 0xad40408b8502ee0afc12b80d103b10a1e5be85cf178505de0bb8bbc81a7041c8838107045e08242da82870b9e2dc45b680d316f90a1e10485b5050d0526104868f02910a1e5da8b9f01a62f0a0a4c2d302320c22090c4630d1e113429a866f024104e609c88f10e2e03c42f58a2306e221e2083c0bf050e17242e7829f020e21ec20b831d05dd041e14385c90b9e0a7c21e8b7881a7117c29984cd0d1e048433780d306120cec083876a824319e434788790b560e8c305849f0f0e1fe203ec4ef0291006e01e801b024201f2227c0e90049113629a8463060a0c2419d810709410b7e16f8a24882f1a3c169820913f10a1e14385d5082d0a1e5df829f017e16d4226854d050e22ac18e8a9f06161262143c29f017e0824347806f050e19bc51285ea850f0a7c05f82090d1e16d4143444d82ea0af41504443869e10fe08c8302887b0d3c21dc11914e910ce16989f887530b4c87f83a921b5104e22a83cb0f0215643f943ff88d60fc21fec43315b5065619e86830a6205940ca439187220ffc60a439188260e441fe831508760c5488386b50c0a250221dd107131d0ff61fe8ad888731a6428a851088031474275856481b3118406c4333a20e03ac0b386b506660572168c2350a6214d45f642138cd214420ffc70b03fd0746168826703a102f61098697017a143c2004433862229aa0e8c3ef08c605940e885088863013c23543ab8b8a303a0b6c0f3075605b2205c465125509de54a816903ca0774338827714fd04d60be81350313062441d840b08223c02111c62b044510be7bf8135200d04e63368138884306640c7434d8a4a03b427885650336063a05ec0bd069a0e42112c01b0449103e2e885b913210ff62fb8adc840b255c60a41058c0621b205ec40f017a0ff428c8413020a02f420983fd0a321a5c1c885110842081410983ff0dc610bc0dc81b50bee083c56e831b15a2264a217c5f717e5084e2098391182217ec1098a02820b15243d58104885706640f744018c0610020dac67d08be0b440da85770af61e0a0dac67d08be1a543df877b036a15e48744413882e104c2fb8c20884314fc0f3441b8cee0b4c0c240bd880e02f41098390881f10845f1440783720e02000c697216a00041e591430f390e461658b72837318140dc42cb8bee2dda102cb390bee2cea05ec41b081e0ff405e8a39053e081420385c917fe0b2c1c882ee859711842a68adf06c60cec213890902ca2aa43a282cb0ade3082213c6970b61101e60983f7155d081659c85c9167902f605e85cb07fa103c05e82050bfa29bc1c8c3110a9a2b7a102c4070cee17f45ff854d15be081433f84610c6a1a543df877b01b306d42bc847e817b103c1fe8bfb1672305460985f501b202f42a68ad881b3118420486970cee15342d8820515b2241c602867f02ca13643b1869501b21efc3bd878b08fe202431f852f0721106e20d8be6884317dc5f2441b8bfa2f8a20bc5fd0827304c2fa8c10881f2dcc206c5fd16f1101e2fe8b3c87fb0ff45eb84018bee2f621ffc5f718450b2e168867f05950ff630185f918210fde15e836687eb1a5c288432797d224e460a406580ca0c9a082c689020a065c3d243f1872607121f6c0f513b506260c48efc87d30f0c823438f9e46050c7f44131826a04c47a0436b86d60e3a1e7c51f0a210f3607b86bb0ce207ca062c411018906be07b81ae8797023c14d43c781ee283c56143c5898e43a21d5c71d02ce0b641d58914877728ac3038c3487570d1c38e867104ee141a0b6c3ab0e3a19c40798167078a0eec0b643c58756148c28343bf877e0f1465385d318390f162e385bd18290efe4cb89c70b76272a0e6c1cd1ef2299c84343bb809e14f21d7c09f02a50eb682082271eb50eae0798167068e45f41d3c363073f06740a943998cde199433586710c4616ba1c6c5e70b5d0e161228612870330442fd8a02839b1cdc0e68f6c835f14940d7437f86b601621bbc3530bd90dd618d894686830c6c4e1432b86222b62155c2ab19560cac65d429f853e25642eb8c130bb6271214fc29f184e2ae44e9429f8bb2175c2e6899680ff10cc21f8439211d0106020914880db298406d829e80bf127402f806c80f701ec2ba407d8d2212ec3fd86690ce20d0203cc07d00f201fc7dc434190160d02126c07b04990da65648bc1062a25f2052c37f014905f63c7817d1f261044800435781861cba1a8c867063a29721a4c81f1f050d1e0ef8166868b14c42968bf6866b41f482e85f120dd0cce020853c8653067491d4065892a17a460584cf10f9014e0328052864f17a444d8bf509ca319a18cc6650cde16aa179c5dd0c910a0e305828282df0bcc3df40df88ca037c276826d01ca0dc40b740158a8a0052187c021003a040a186c5d10bb62dca180c97d0b9e25c217ecb6f0b9e2eb217cc16508c21e4455441d983b2078401242f781521b4a179c77b21ed0bbe4f4892e85db17f453b42db934217f44d242c588aa193a15dc5fd0bea2ef215bcb0d0bee2c5a0d2c1a5176d0aa62368105032e0eaa14fc2b705d10a665e08017802e295a144c6650cba0a22147c665051319ac338807682f705ec0e540e581ca03c4012406d887601b2141c6810f6907361e381cc81a30ff406842438cda090a13bc5231251020e8a3808284e302a4558426f85820a52136c4ed1595))))) (q (q (q (ReplayFast.packedGroup 6 0x1d721decf4b077a3d321d5c5f5075509367848f251e5e3dec7b78f85015e0932282c22707d30fa41ea83c920850fa61f4904a89ff3ed41ea8fb289d33bf478183bd1dfd12867ac8f810be23dca08fc11f0941037606e8f4e89cb059c01f848e839b02c40d5413d827a0732270c97507aa137e1e18ffe809b0134027816689b70bdc26d83d507c23efa26dcfc507b63ef226ccf751eb617c47c344d7a142418c2f8909289a70f2484d44cfa11a420c2f8905e825304a405383bd0165132e185807301f2059a096c487072604b2264c4c909ca132c44d44c9914a134c63344c7a2ea01c40b344c38f5e083486d87b302cd122e0cf848b0ad2001404440c9a1fe00f434780c8897317dc45644a18f1230a217cc92d16ba2c3c17c8c8085ff19dc2d982ff0f5e1e5a1d5c5f713890d7686d8169009643121a3c5a106110cfe2aa8cbe867b11f42f343178942059a13bc8031849098622a89d4836b19ec33e8ba0829f19f40a7415f8d16082431285dd067d036606c815f1599061e06c815f036a2b9c0af80d9062e2c2c0c380eb0c0a1c9c4f141b581b2057c51a4187830e057e1ae80d982ee0eac25c80d909860c5c1a38bbc81b30eac25c82610cfe0c5c0188bbd176e131c5968277172613640da869517461efc3de8743215203645d7851908da0fd45e6833d23de057c37386a881b31dec06c427781e609da263c3ab097228a42cb4347862a26041a3898884c30eac13044c387560c5c25c80d50b2d12e61d58186896713b423281c488f32dfc23f8b82868f11e41a3414f8ae2053a1a3c677068e077c15f90af01de294a096c12d02d10eae2fb83ab082e0da2257c4fd12d112b61d28590877f1fcc50e8780862f0c5c566831706bb17dc5644317862e17dc1ae412d8ce204b20bac175077d02d616080b4800702c400143cd88aa430a196c5250799034628c80d083d70cb414441138d1a044a085c10b03d512a63488a92805710b4015414f8b86053a01ec2d3007902d612780b4834f14640d342b7856e17f42fa8b0a894f1aac1b144a1809a123a092ca99145e049223ec34701f228a415e847c893f03dc3fe4473976e2e4c3928ba2882f11cc1478417133d120683d908b07863e0a23ec1df052a1db40ef807304a911e633588d888e70a84883817688e30f3c283409d8ad202742b2446f984a17dc60b446781e6283c478412d85ae034c09689c888c741841f99056862f0c5c432416386b208640b1444f9392113a230c31513da291a227ca7f003e24f212cc2a11452077c15e8258889b113c18b844c889f259418f8850889b0c5441b443d85420a3e33b81df057a28a446c828f052910ee1b18435833a056a219c1e30e9110ae06d81ac87fb43dc0d68c6284b3454c12c439983ca03bc37c417f8cba0e6209dcabb02fe04ec804405986b20162195c3fd03c6076c195441981721142203c32906c6068425f43fda1b6059c07a89c8865727241f68168844b08944f085f713c508962fd8605161506e616a81370d5e06648724177902205da01dd0db02d2006401d410785ae0892018c1b9017e041c0dc832b080e02042da81750062077c15f8434820f173c0dc8175220e041a195c4190372136c20c81b901020ff42dc832a883306e42e185cf01022c241888a9a818f031c38044018a8a1002205c675081504f609e86211ebe0f4c7b4436581060d921c0c9c901a605a20cac9d1137a25bc4628195137506e60dc80bd0b9e17541c08bbf07020a7c207c3f705410e0611781b9810206e41c8829f0b9e17541c083f7177d0e060dc82a086eb0a5c32e849108310d7618b8860837306e420786b501020d7421583aa86bb020456441b983720e040dc81770bb606e41ae843306e90d760dc85db01020dd41ae87528373173c0dc443386961d4a215c369082f19dc0ef8a2900620a3c86d440f8102173c1c843ab8622295a1aed10706b90e862f585aa86eb270c2fd894686c3036c5ca4355819203f21a0c37107410c7623882ee81cb11ac072430d9246293a182c5150609039607288f0860b15042b3430188ca13ac00a42fd82320d5418140b7816e2e742638b8e85df1a444ca42878d160d6c2a3424390c60c7452c42378d360f3a083cbbb0b862dca040c0810b8608dc0838b72810308dc0408107177508de2e785b90102041c5ba41d9863e25f20ebc023003a07a2083c34f020d072e1a085fb06e905ee23681d6820f041c1b082c3010205d611b840f046e0eac4c74081847a02020a4c2d309322a8c1824139869e1aca063c4670a2e05ec06381ca8243007439840d381f2113a040c081061a0c02040c1070b6a0824040812101a60b0c12b830b02e9034e04080d30243082434785b5023a2a4c037825b0096054a040c107143e0204069c41701a502060ec81070866287c04081490966048426084c702720bba0ecc1070866287c04081d90486135426884c1013604e442a4243820e287c17180d30243041c50f81d908660a1c04082090b6a048417e843b0b6a082428a82430a8210aa09cc2090d1e0b7c2da81388867082434785b50c4a0cfe2d585ad0ae60eca040c2090d1e020421980d285df298c2e78a7c83b32e7c2e78b6c81a71e842e7801681030a1c04085cf0595020619f810708760cec104868f05be034c2da8b73176a2e7c5c881210a6647dc5d687d70a2e) (ReplayFast.packedGroup 6 0x9e416b820d0c8a190453f80cf0cde19c4319867705c613cc28a90af24061f9c1c8839707060e8c005400786ce001c0448362800f480c02f82c1000e053410f402b80960fe2003c2eb00be0b0487280070096027487180b51512191432081270c66056c02a84f3026615441e6883d0a22019c28a802b044e06245ec8a01166a240c5ea826702ca3caa015c09900ae408480e90291f4e408c80d836d015200aa02ac05f0582001c025809d21c602d4544815b09e60f3402a84390ca21012033c9930bf6250202ac05f02b613cc1e6855106c6015413180cf0c8a19042da81270c6620f4288855f0a2a0d4c1a78067015e089c03d40af931a262c4cc8841132d019e0338057013303740c48bd880cf407c8048fe3204a40747d39023018a408202bc0b1039a1c3c8e2827100ce00bc7d94007848e480c02f86410c8a02d4160804b013a001c099883d0a22110c54483a3019e438c31982e3001500a682483d520a1002e03c8425024e056c27985510abe14540058057005201ee04c818900f63bdc7a18f3b00fe02bc228407b8132015c03c807b05f63c6c78e8f21086e106203dc07900f62384249807f0422060480c4029884a089c11c82fb02fa269c4cd84a31339002e212800b005203747988ef91e52062424d4029884a13fc01480a9039a1c3c38991c505160bdc0d58315030224dc48b890f123e0e1c1f7904480f7015c04c80b9032a3c4c7938f3b015e01ea05ccef71dea3bcc78180b900f508e611383f306420a0436882f71f6e0f547dd400b80163cc477c8f151e5202ac1ab400b89fe002c014d01d07aa408a005c0a900520734387871322de0a2c0d5823903023fac7f78ff300163fb20d5d01120261d2c863400780be0b04025809d016a2a243228641024e0b8c02484f306c605340cc81ab0aa2015416090e304c6001c27480990d7e06540d0830505560932003c1ab000e0bec27042ab8c7201fa0cac0ab2275026615282ad1eb9001e0d58227000e0fcc05480b11f51022e0ca896280bf022c02f830b09c9017e045805f05c6049c04c836706c6027c24c90db026e059c144805d033a00fc0a88075042e094c1558284854f45f41d6425982620e3a04cc2a718e6273462d408b8116096404c41ab87d20b4204cc05f0356131404c85e705560bd44578899111e20d422f867d062a1d8c3c6884e85eb0c8c21741ab813210ea09ac8a90c06220a095c835026a268a064c84f026a2b9a04ec6510739026604c84f30bce00c404e409980be260a044c19d075d017e33b81ab00be0c2c86d81670cd61994337803f06a9017e20b805e80ef0ee430d405f811601dc0d584f903aa00c404c805f000a032405e8f7f000a19dc83c83d50112425a02fc099035613e40ea800500be03261e7839680bf01dc0d584f900620754045907901323dfc002867700be0e44245861b200e0ecc010801d01fa3f841e7812b0bea23ba02fc11700bd026603b81ab03aa00c427c808b019202f417a831703aa13e404c42f5817a19dc04c804f072e0e741b88337083e4352064c0770356075401884f90116032424c8391062e0262164c021003a03f2064c077011606ac0ea84f90062017c08b804f072202667bf907907aa14ba02fc0770356026401e8021073a06ac01e8021011601dc0ea84f90062017c31383b7213e186c08f40998bea113202fc58303aa13e40188323085e401c002867705ea43fc169803d039e032406580991442422430d833b00be1c1423741ab83561d9c0b380ef082e01d210fc435068a0d7a003c50506420a04368821f12ea001c26f421f85021b44164870f0e72453410f8239100a001c80542b389b20cd41e184ce835706ac21d4247833a0d8a0d5c07709e600c4045809d80d21422045c4170bcd01de285808b02ce01dc24784f903aa0c8c01f84b9085e0a7c14782b280ef022c0b381ab02a201dc1b181a1013901de04590db02ce03bc0d5813700ea05440a581270a161b8c1b382170cca19ac338867705c6091c03b8205017e0a16803905705f6118a102c31913f618b20d5c08b09320e440b380ef024e436c16b850b05c60a1410b825f04b60c9415e87b105920a0410a80910e1e1b4426d8217024e19bc332855113f618b436c81330d8e08140d5839f1e863ccc2f88f38873f0f6c17b8faa835706ac0e680ab0bde3c242f88efa840b081426c42858932436c16b820d02820a12045c08b0616022c25c832303aa13e4285842f087a0a7a191c12505a60d72102c2f7039a3ec2045c08b03be0aca045d17d01160c8c21d829f0a1601a433b83cf03f20e5c10283b902790c8e8be84da8117022c1b342858bee271a045c50b053e01a40938a8906461ebc26d836308760e7c04582eb0096038c1e7839700d219dc17183cf03f2106c102813d0266168c14284d8883706142f585ae86470a7c03481270cee0b8c17a811705a61a3c191848d05021b442988363086a01a41698677022e1a3c246841b079e07e409e82048a631b8c27990791efe001c297c45d212d145e1d985b28a170d9c2f382bd0565136e279843a877b077c15041cf85a61a3c0e743ad9556059a064c67701910d16194815a847f13e40ea8004845308fc26c822901b90a1609e8133047e136c1428324847f08fc11383ad20b617c482742d1877a3d4211ac2d1046a0d146064509879e)) (q (ReplayFast.packedGroup 6 0x2c00381af00320754505400b8cee001c0d7801903aa00143508007035e00640ea800b0a42115c0148027006b018c01a83d307aa3dfa01acf7707b6425a013c00b004e179c1278366804f002c003852108ae00640d781d50052146c24c8125004e27ec0444029800e148422b851b017a08d42a7909500520e4404084990156041a014cc2717b61124605400b8016001c00c8029000e13e427d812d01ee14940c79107006a24940cc86b2806b1aec3358ab68053002c0038035005203dc196809903e500a60038019005100d60058007006314942938396801700c400580070032001c27c80f704262b0a014c1d5005100c6005800700320f1c0ff875700530014288400b800e0064292852109ea002a00cc0eb074d002e00385210a4e002c0d1800b0d6a00c400385250a420ccc3ab85270a361a7433b80770032075c23a83b30c3602f40148117015900a62a78757020e08d483b8f7d222605c411590548017441c01880070a4a148419987570a4e0b8c01a90ff0dee444c09280cd0bc60e4409a80670092002c09985990d5a14f439e804700521282033c64506cd00d6018800706661484293851b0a4a1a7433b80e701ea0d8c1b386b50c8a075c0f48475219604fc01a859d076d00d62a78049046a019c0ce80fe8063001c292852106661d5c293869d0cee126401a90db026e1ad4338866505ae0e441b3910704ea188c0628643006202ba03bc17500ee041a01ac499000e149429083330eae0b8c86d8167024a199433782d7072206340c5836306ce441c10681eb0c8219142f185b3001604cc0d08034818b116432340998cd211a4027850f0735017e80283d51ff9001e003816d0996017a044c54f011220a484a408981ae228c223888080bf001c02f851d0112031486d40898132001c02f8089016a141c3e48260818b19ac28840c38452032418a8313115d02d654483668157179c2ef8245039d017e02f90db0cd6001c28780890a0d00d601380290069017e02f91070131017e003816d09f60194002850f01122494062800702da13ec03280050a1e0224055812b01f205840eb81cf08b20ecc02f40359e5a3c7c7b98f051eca3df405a8f3d0a02030c01a40c5800e05b427d8065000a143c04481d7127e178c044800702da13ec03280050a1e116405580f902c207a40e786770a221214865859d00920e4204cc0890541019606e80648113001c0b6867708fa026486d80890cd6031438c90db05ae059c07c8499070202e42f2812b0722257c1c98457066d0316003809921b60b5c044849902da11f410685e70409026635a8007018a02640b6847d0cee17840ba8104818b1ad404c81e503ba001c0b6847d0bc20314095817512be047c19b816508ad047e05e80650c4e427c08f8276825705b40ba812a82cb0e4c1c0412b8e2a041c06e8076820f02f403282350a9e427204cc00701321ad433b816d08fa0cf414f810580d21c6204cc099000e07740f2838106e611ac0628715038a100a06bc4450896221204cc09906cd031600380b982da13ea04cc1dd000e05b423e867705820a3405c829f00d21c6404c80c521fe05a410686650cde0d040bf40c58cee122204cc00702da13ec14f80691512031406b820d024a02ac013809881bb17a4264409988ae13ec38a829f0722026419b40ab941e064a04cc0690cee0bac04c81850d0e153c41484d7015604aa06bc00702da19dc87f82d30242034a062c523085102e6160800702da0cf205acf651e0a10447bb40b19862310462e879b194102ae7c1822720b1026604c83b8814320942fe882080bf0cdc1c84057827a0e42003c05f220e001c263800700ae041c24c805f01420b0c12f85dd1355028602b813700be015c00380a103aa13e405540af82e2018e83c907107c23d92018c77f0ba600c45ae8cab145a22b413380631eb102ae0838a1304f6126410682e3064605040138285006220e2054d1ed0115028602b8499000e017c1b390db02ce190426186650cde123c00e85170bc5022613786b303d6436a02bc0070616015a033c10510e9015e02b800700be0c8c35a81d306ce0d8c37b8169151207ac0cc806709f2075405088271046206c40c803101ad019e02b805f06c606641b38a89000e0c8c0e986b50c8a019c27c81a10ad1019e27a87570142208c2fd881880af017c883800705d61ad401d400780be001c02ac76700a9001e02f8677000e436c33586b5220e087c27990af0a0d008e81990151f7e114c7b3400780be0e9c883805f0d6a087c1b18023000e0d4c31840078cee017c1b384f3000e1ad4426864708aa07e434c84031079008e02f80070d6a0d9c1b184f3109a053454490e305d6012c09386770112008c90190e504c602641a18057215e14442af851500ce1f9c1a7800300622b8459f8c2317ea242c5038bdb03a23002001c00312f2144c2169098813304cc1d985a3107a0dea02bc05f06ce1ad427980070096213433b808900ad008e2d681e900460eca044c64303f216b4099883c800701ec1139053209a41648138ff1093a000a03dcf551eb63d047838f2306920a9405582fb0e55015e04e813c800f017c00390bf00ab059c01f910700e9001e02f9107000d00a611c82fb0c76400a005c0291ea5001e1b3824702b6001c0b390db093219ac02f8511048e03bc1608091026e) (ReplayFast.packedGroup 6 0x5a407b84fd00c5002600486b50012000c003800b02da03ac01380d502a61c9c2f384b108ae0312005c00907ee000c33b90b5096e002a004c0030b62141a001c00d0006004c36180088027000c006866b21b600ac05a836500360062001c00d0cd6436c00181df00131ad400c40038006003433590db016a0d94003800908020e44006869921ba19ac86d81690096007c009809d0091007e34c90dd0cce197c34b8019049e18b403485a9017d003611e8367000600341608470801b0d9c0038003003e008c0ef829f0bce444c0f283cf0cee0a3454485110e3214541b1800d0332116c1c880c5006212c4277825900590036544911305d6000c003800d06c60e5c14f85e706ba116c1c880c50052437c0988353036218b4061402380460d9a016c1b101660282011c417058d007e00183cf081e059c33b804506c6066438c85e7053e0e5c05781712066008c0a18f66801b13bc3ff4003801a000c00f86b50057004c1a7865f0291007e0018019001a000c335816921b6012c361809106ca006e34c8667048220f412790dd00d221e405f400d800619ac86d8007001a004c05a801a802719ac0b490db0096077c04882c301061d4a006c0030032004c001866b02d2436c025869903be0244227839100120dcc86e800c8027000c33590db06ce2a240038013220e006e34c865f0cd2002486e801f06c900662f380648027000c335816921b61a6432f8669000e02d41c88009008e437427e8487001b117409440098012043404187af0019000e00184990026077436180070d220b4c08b90ff0cee035c0aa80190e5a0d740df401985a619dc46e86910216033400d4013800e000c08b90ff0932004c88382a080271a4401582d302c2042401d400386ce006400982c10586000c053801305820b0c00c8007035201dc1b781370bc602bc04585fb0151006600982c10586035c00383290032059c0b4808906c5006600982c30582000c003832901ae01dc33b91190032012c175803b03d200d40ad4019800e0ec434682c30cee436c338866f009a188c0b58645010e08b2009c3670006035c03b845d0026059c0b48a8905b201342128379122a179c1c88019017213f2009c07701ae000c22e80130e2200b4544804b07d61092016c02d0bca1c4409b90db015e19c40d389fb00f500b638882bd223203240f183eb01a1004e00180d700ee001c33b868d07621174009802d1512012c175848d018100b686d804d139203bc2f3805e8027000c003868d01ae19dc15e83912232004c86d817303b6078c127802d0031004e003807700060ec406b804d1392109421984fd21ba14642a582a880070d9c0019107000e004c0b486710cca007e16084068027035c001807706de007c88382c1000e06a428880130c8a021c20a841f06c60d2c13c81a1072205d424082b3067e022c18a82248027441c16080130096178c04e80568027001c86d86710cca101a001c01f013217940298003009e004a001c0d7000601e203dc3ab011501e600381690ce21994257811b02a5000e02980d7003e02642f2807701ea000c1ce80138722117409e400386ce001c34482eb0bca0a7c05589110c5e11740eb828d15120bac00380570572233405180790d12049c1c8833701ba0534255807f000601ec04580130792133a07ac0d700a60bac00f80990bca0a7c05580e300ee001c33b817301ea08cc23683670cee2a2422e8935084903d60b987b706ce2a24068c45d0849014e06b801f013201dc0038677026e059c86d86710cca070425780ef015a2724068852b07220a7c2f2814108ba03d406e837700a6184404586e103861dba07ac4a70c5d037684684d31f0d026600f80988157436c0b4804b01fa13f4021802121123dfc1ce88c1072102661de80c8803f001c34680d70156441c06e816921b6012c88980ff003e06f404c85af0c820d9a06ec0070d1a05fc337836706c6190417f40ab800e1a3406b80f501ba02ac0b4804b01fe06f40db838c815702ac07ac00701ae03d40ed81e301fe05a43378105021e1ebc1b34105800e06a4346862d070903fe346867705d6055449580e3095d03d6003868d02ce436c33882d9095e03bc05681a903da03d4316818281eb0924316809881bb02ac86d40d78faa01da066c2d30cee0d541ae8346805b19dc27e802d06fa29fa064c5df019102b605684be8193436c12d82d70429017e02f8390818b0e5c02b40b9800e12c40a940b38fe2089c09d40afa1b6050416b820c80ef01dc3ae4013a0a63de47e29005210e004c84c40ad829a12d2005c4fd0086002a055c5e702fd029e0eb83b480370b4c33b84fd003500ae33b84650055026634685eb0b6502260d083af09fa284203bc3670582141a026c04d0d8d019e34c90dd0d3a197c3348561225212fc0cb819080cb0a7c0344063893e010c002405f89fa0062005c5e7001501260598129014e0f041488068808f43744b44035837a00b2018c3370846006600c803507c60f5c1ee8f628053017c791400b88ae0e5c0054019806a00641ec83d11ef100667b383df20e9002e01a8390800f001c005876702cd001e005800701d603d4039400b8016001c014852106c6006427c80f7084100a605c84f28017001c014800b000e00c41cb83fb01ee0cb421881f28053009c0ff80651415009e075815c8017))) (q (q (ReplayFast.packedGroup 6 0x19ac85a807680f326140f588ec80ef1a4420b824504a20b7c03c4035803a047420b80450fba00dc04085df041214dc33582cd0cba022485a86a10a32103403b85fd0afe00d415887c7012100d601a82e709062e5203bc5fd00ee1efc048c79f17a101de39a877b006a0ba41b080ba808b00dc00e8045082e015a022c523096609b437281c707260e542cf887311cd00de01b87dd008a0074040807b0bba0244023c0770d2a1efc3bd860302f6011a03bc6790cf601da048c37f003900de022801d082e43e401b4045803a1a4420b8007048a094401b82df008a01e63b4804e808b0474276815a803b0fdc20b801d00ad00e620b8036803b007401c8527011e01e401c801d0122026c0228093057e104a049c039003a023c29385df0412024a022c091012a023c2048127042e09fc2798005216a34e40228cf8812b094c12883ca812704640158302800304bc000409181da1c9a01cc3f70072177403d408b8cd61974248404982320a241844039809200742ef82bf069a086c0488245040e0a5401c827c803b007403fc2bd0fd1007620b801d00af17dc02b401d882e022c04a85dd0412024c024851f0112020404d89670f7e1dec08c830301c200742fe807f006a29ba044c2090111024e0458095082e13cc04e830f0125027e34a85f70f7e2e8c3bd90e91725007e00f81e6812b022c04080950595027608c81568133020405e8095836a026c34a87bf0ef617dc5d18a6d1725012604086030091022e04585dd0119024e08c82090a6e056c0378872811b17dc4c4408b8bbe09cc043845509e20872043c1b501022b1c34a87c50546021c04881f10bee022c5bb4051811a03c41ca805081232b1c0da80810d2a1ef42fb878521522b1c0da8b77179a2edc5d18bc523ee14cc1d2833b123a1292045cba3178a15b4256408986b610fa043c6b704e502162fe835081071dec39a87a30b0217cc172847b0e0d01fe47e8ba508562e5201bc603006d01ee2fe8603171101e60c881990ca501de3018c3a8033006406c4075862201e415b401980ea000c00c4075800601dc03a8417003201e635a822480330c4400c40778bee27ac1074075856e0c4420b801880e717ec107405988aa27dc37f403595222a041c58034808f2da40238b7f071611e2003c00700b22e14003805900cd01ae10388ec80cf17e45de405d902a25ca02cc00704e501265bf8b8100b22da2023cb7f09ba2da2016c16f0f3d00a6266885a803317dc10740078052001c00c8499009201740334029800e00b418d86b5005100b600c84990d6a00b400c84990d6a011a003c3f7220e001a02cc38b00b101960378102808f181430189d68033000c00c8065008e012618d8048808f006403280470bfa1b02032c3f700c9019e54f85ff14e5019600380198d6a0064883802906360c5451e860314850086010831c80c7105c396405f88d20fc202ec60305d900b64ec860714e500a6016802880b31374407405784d2083a02ac97f06362962026c51d038e0132029c11d09de0562013c9dd13de009c3bc404f82ba02140a9404d8ee2097423284eb02020bbc07d404788c225941888954808b1d8417b403b8012105c4c38009063e21aa01ac4dd08fd00b63018605128500a64a386071341009e52483c4804b039c169867703ba0fb403580a50e75004e20b81b280130024169835b004d002e1188095052d002600480590006002401a803b00120b540b184170012004c16a80a301b201145528137051a05d420b82370d2e143c02385e30dc613cc005401b81c603bc012401380120b540b18009082e004c0228399009a03cc06c802907ea14a41cb85e3017a05d41dc801b20da013c04987e720dd00a6009804d008a002406c8399012603cc16a80a3005a0cbc01480f3072d013e4a983a5190e1074659404d8dee0022022c1b90013000c004803b884e061c19881ba801300240d480d90fb60112009c41700750026001804f0d2e013406c801306de01142fb8008809b03641e7804c809f000c34b850f0027004c026c33100890126024804c80132f0465a8008809b27142ff89a08093180c16d4009992e31bc640852d0011011e4e385f7139d011606c8bca807f00fc27384cd105d00fe4d784d5106100ee06c897a806b0d640bc403381f2102a018ca17130500b616a8219044500ae0cc81908037006c1934029817a006c05f85df1f7e00a480a8181206500a649d892c804f1a2c183819f03ed008e07c83ff01a5007e0d0843e803b06640d081ee801f003c063401b8036315c1c3838b186d006e1c4838b1855006624b801380060362004c2f918ad001e00386010bfe17f450440078776180c3028a0c800700240018007001a05b41b384ef013e07fc0b390db11921514508400d861601cc01f81668013000c004876709310026006800300120a9c00180130ece2282009c32b003a01cc001400d80aa000a005d05704424192004c00300120a3c153400980061d9c0018167007e01d41b38009026e0e4410b90db0006059c01f89c905ae1994338919b000e0b8c02e827500e609ac093816d02a2052c05f8a1109760a140d4819b0c5e11740268711084a068401980b107a20cd432b40098406000e11e8003000e00240ff8367001619ac86d85450f5e1e9c033883c8017000c51b8009800e000c004866b0e3e) (ReplayFast.packedGroup 6 0x120c1f280cf00b6013a007c027005e0014003802d00020a6400e8bbb11f22ed40408b7309c61ea43df87c70ef60ad40078b850a06295c29586e517220e1c530400f800a00b4013802f0102001c0008299003a2eec5da8b7309c61ea43de90a9023a1a441bf802917862e4401285190f4a14ac3528bbc80170a64277807d00160044010811d152e01940ab4001800e00b4000802f010200140138b9f003e003c1438bc2801f2e145b984d1002e0afc3cf87bf0f7a1dec8548785101a2e4433a851d09e20d343d6800f175a0f9c342860b05e62eea00fc02f000a00b40138b9f000e00045b984d10cfa005c040802300b22eec3058287074a2f0c3cf87c50546164c0f8801e800300140138001170a00140334001805e00140168027173e19f40408bb5099a1a543de87850f7e1dec00b8007057e09fc204803317861a2c1178001177623e45b986b7172210ac3f5820f0a5607f40a740338cfa133434a87c7056a1ef485486330672157429991f70c16156c15781450fee1fd40fa84410c9a17745dd86a504c900be0168005000e1ad45e0402d800a009c15d8bbe804f01fc00340118a3a037a003c8db000e00440bb402591f2295c06d802d175900564be831b14ad001e00281cb0e41001600a80050272001a011c209003d007615f82090bba12a40f08256800b00140184015800a17dc5e54007912a00160038003000a005430285f712920c6c3904015800a001c008c7e905860a82006c417028d002e16e806a800f2044002c00b000e126420b80050102003400883cf00e201a2008c007000600cc006c00700060204002800721fe12640ee8015001a002c067800908720092006c00b000e19dc002808108ce003403490af000e002c2338003004d002e0038003000e007424c81dd082e19dc0028081002200d429385b10f5a01a413e800a8023001c00e803b0932077487f804b05a600140408035004603f41ae82c9019600bc08a833b008613f4382852b002100be3ab84f70bee069481d4023881212640ee90ff00960b4c33b808108ee0e0401183930bee06946fd9033001a13ec7a084950d2200bc1bd86b1206a40dc1e182f10eaa0daa01ac01d0067001c013c417007d00760038003000e126487f80f303ba033c00480050102014c00ac0e300960b4c33b806302120554495804100d1001e11e80570072001c0028209011a0afc12b81e10952001c04682bf000a0204347820905be095c0f0815f002a0b1408c82fd0a6e0c0c8bc804906e9005656389670f7a42a42fb8ba3176e2f3414183a0800f001c00a84ef0a8a12f200ac01500aa27bc003800501021d1c1dc84d1074a422427889dd07160a1c0134015800e001400a82bf0c920a1c3184015836a001c0028081002a27bc3a384d10d2a1efc3bd807b00aa0e9400e89dd07160f1200ec4f100be07ea00ac07b0102005404d801d12ce1efc3bd840d006617f45368ba4806717f45ca401d850e001a00ac01d03c2005200ec005000e0a1c278805f076e03941038627081a007426885f70dba2f1200ec5f71745001e003801d006a00ae0478527005600cc3744035803a001c87c87dd01020dfc02340338cd6197485a400780720074348812f000a023415f800722a6095a003c01d000e00cc0e485f7041e2cb447d8b9316ee0b3c1c5806c806700743ee8007800e00a629181c6800f001c37284ed034226140208a9680031a2c000401d810e02dc0da80810132259c04f87bf0bee15fc2bc820f01062e4a00ac06f00a1001601e8003002a0014014803d003a178c01a849903ba079487f83010066039c01f8455077d00ce0aa82d306ba14dc2cf823a803b00f433b8029000a003400e8a27047e124200ec037005200f424c90ff006613e40ea801c806700dc014803d0d1e00d4002849903ba07941698015070227e42cd803f07261bbc14983cc80530014014803d0932044c0314029807a000c002803d087243fc07980cf00120204012c9b1005219e42fb86c9004900a602286c90cfa17dc63a4025809a2e4a002c03d000600943488061007a0b4c86d90ff002a00a401b804309fa0012014c2d3144e03a42f1800d0066025c2fb81a4804b00f40018061002a00f401484f70eae0b4c86d90ff006e1a3c002c01d001a0014012803f8c060172014c03d000600f416990db21fe012c0ee8381144e018433b8015005200dc09084fb001a0012014c03f063e00a442f4061807a0b4c86d81dd21fe012c00a80610d221ba4084820102aa06840564061807a43fc07980cf00120204001805380a619e41704053816e1a542fb87bf0ef611ca026d0f7035a2e6a022c3fd173100f600a80350d6a00e62fb8110806f00542f14035802a179a00ec2d30cee1a3c1ae803d0a6e032c2ca8041000a19ca00ac01d006a00dc2ee80150d6a0afc20b8081048615b433d80390a3e115402c860b008a0a6c2b580610982095434a81f10b1d011620b82430cf615b43d0808103920c0418684dd07161d6c34a40158bba105c277802100a60134022800721620052029c4ef01162a5c12588ec808b105c0f0824504a223b4029808b020500de03f85df006a007420b807d010900d601a8139006a007409185df069e29d201ac41700ae0074348812f006e00d415f824522a500de00e8037006a0afc022807700f20a5203bc8ed0cba)) (q (ReplayFast.packedGroup 3 0xc465800300321ad403989d8801300041b4400780021432002c0190003000416980050012002c3348169000e1bc4084820b0342006c1d886f28017001400082d30cee002446e800702120ea40064009800a00040098007800208f40034005800208f4004800b21fe033c0028bc101022f0c5cf88411721002e00082d3047a1c74003c417000a2f040ec886080030004002823d002a2f02000c005000200b40078007220e1484045829909de2b943744007805a003c0038001000a1ad4005400f801e00bc040802d0002001c002802705322ed45b990f9003a00ac2718b9117762e143d48445070e1efc3e2877b053a) (q (ReplayFast.packedGroup 1 0x60008004800f00045e54003800e1ad400140078002236a001c0310003000400140059782236c35a8030800700140018007082e0022001c0750032) (ReplayFast.packedGroup 0 0x30bee0002001c003000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33541 : (runProg 6 (evenMask 217) (s33541,get4 s33541 0) p33541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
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
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h79 h80 h94 h100 h114 h117 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s33541 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4587,Z7278,(R u1 Z4 1)⟩,⟨Z941,(R Z5247 u100 100),Z941,Z941⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z5685 u100 100) u124 124),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6350,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z247,Z4852,Z7820,Z247⟩,⟨Z1077,Z5379,Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5826 u114 114) u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6570,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z490,(R Z4990 u32 32),Z490,Z490⟩,⟨Z1384,Z5485,Z1384,Z1384⟩,⟨Z2310,Z6022,Z2310,Z2310⟩,⟨Z3443,Z6725,Z3443,Z3443⟩⟩,⟨⟨Z654,(R (R Z5123 u32 32) u117 117),Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5599 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u58 58),Z6172,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3713,Z6880,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4745 u114 114),(R Z7417 u80 80),(R u65 Z32 65)⟩,⟨(R u28 Z975 28),Z5291,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1963,(R (R Z5702 u100 100) u117 117),Z1963,Z1963⟩,⟨Z2842,Z6386,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z309 7),Z4882,Z7852,(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R (R Z5406 u114 114) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2212,(R Z5850 u124 124),Z2212,Z2212⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6610,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z535,Z5035,Z535,Z535⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5509 u32 32) u100 100),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u126 Z2390 126),Z6056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,Z6761,Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5142 u114 114),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5620 u32 32),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2655,Z6216,Z2655,Z2655⟩,⟨Z3775,Z6927,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4786 u32 32),Z7576,(R u65 Z64 65)⟩,⟨Z997,Z5318,Z997,Z997⟩,⟨Z2030,(R Z5750 u124 124),Z2030,Z2030⟩,⟨Z2911,Z6430,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z392 1),Z4914,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,(R Z5433 u32 32),Z1223,Z1223⟩,⟨Z2242,(R Z5872 u124 124),Z2242,Z2242⟩,⟨Z3324,Z6652,Z3324,Z3324⟩⟩,⟨⟨(R u28 Z562 28),(R Z5061 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5537,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u79 Z2431 79),Z6096,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3589,(R Z6791 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R Z5178 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R (R (R Z5641 u32 32) u114 114) u124 124),Z1821,Z1821⟩,⟨Z2672,Z6264,Z2672,Z2672⟩,⟨Z3860,Z7022,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4832 u32 32) u114 114),Z7683,Z160⟩,⟨Z1023,(R Z5351 u32 32),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5794 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6480,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z467,Z4955,Z467,Z467⟩,⟨(R u121 Z1279 121),(R (R Z5452 u100 100) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,Z5984,Z2258,Z2258⟩,⟨Z3382,Z6694,Z3382,Z3382⟩⟩,⟨⟨Z605,Z5095,Z605,Z605⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5578,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2485,Z6134,Z2485,Z2485⟩,⟨Z3649,Z6857,Z3649,Z3649⟩⟩,⟨⟨Z902,(R Z5216 u114 114),Z902,Z902⟩,⟨Z1837,(R Z5665 u100 100),Z1837,Z1837⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z6316 u80 80),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4221,Z7168,Z4221,Z4221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4647,(R Z7294 u80 80),(R u1 Z10 1)⟩,⟨Z952,(R Z5262 u114 114),Z952,Z952⟩,⟨Z1924,(R Z5690 u100 100),Z1924,Z1924⟩,⟨(R u54 Z2795 54),Z6358,(R u54 Z2795 54),(R u54 Z2795 54)⟩⟩,⟨⟨Z270,Z4859,Z7828,Z270⟩,⟨Z1088,(R Z5386 u117 117),Z1088,Z1088⟩,⟨Z2180,Z5831,Z2180,Z2180⟩,⟨(R u121 Z3056 121),Z6582,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4999 u100 100),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1391 u92 92),(R Z5494 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6030,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3451,Z6730,Z3451,Z3451⟩⟩,⟨⟨Z683,(R Z5127 u100 100),Z683,Z683⟩,⟨Z1724,(R Z5605 u32 32),Z1724,Z1724⟩,⟨Z2623,Z6180,Z2623,Z2623⟩,⟨Z3733,Z6885,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4755 u32 32),(R Z7422 u80 80),(R u1 Z36 1)⟩,⟨(R u28 Z979 28),(R (R Z5299 u114 114) u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1975 u118 118),(R Z5706 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2873 u87 87) u117 117),Z6396,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4890 u114 114) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R Z5413 u117 117) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2220,(R (R Z5857 u114 114) u117 117),Z2220,Z2220⟩,⟨(R (R Z3234 u61 61) u64 64),Z6620,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z547,(R (R Z5043 u114 114) u117 117),Z547,Z547⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5514 u32 32),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2396,Z6070,Z2396,Z2396⟩,⟨Z3522,Z6766,Z3522,Z3522⟩⟩,⟨⟨(R Z780 u15 15),Z5148,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1788,(R Z5624 u32 32),Z1788,Z1788⟩,⟨Z2660,Z6226,Z2660,Z2660⟩,⟨Z3817,(R Z6934 u80 80),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4795 u117 117),Z7608,(R u65 Z68 65)⟩,⟨Z1003,(R Z5336 u117 117),Z1003,Z1003⟩,⟨Z2044,Z5758,Z2044,Z2044⟩,⟨(R (R Z2926 u118 118) u128 128),Z6442,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4921,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z5437 u32 32) u114 114),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2246,Z5960,Z2246,Z2246⟩,⟨Z3337,Z6664,Z3337,Z3337⟩⟩,⟨⟨(R u28 Z566 28),(R Z5069 u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1580,Z5552,Z1580,Z1580⟩,⟨Z2439,Z6104,Z2439,Z2439⟩,⟨Z3596,Z6806,Z3596,Z3596⟩⟩,⟨⟨Z864,Z5184,Z864,Z864⟩,⟨Z1825,(R (R Z5647 u32 32) u117 117),Z1825,Z1825⟩,⟨Z2677,Z6280,Z2677,Z2677⟩,⟨Z3866,(R Z7038 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4836 u32 32) u124 124),Z7798,Z164⟩,⟨Z1038,(R (R Z5357 u100 100) u114 114),Z1038,Z1038⟩,⟨(R u121 Z2117 121),Z5801,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),Z6492,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z476,(R Z4964 u124 124),Z476,Z476⟩,⟨(R (R Z1313 u30 30) u58 58),Z5463,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2262,Z5998,Z2262,Z2262⟩,⟨Z3388,Z6704,Z3388,Z3388⟩⟩,⟨⟨(R Z620 u15 15),(R Z5102 u32 32),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1659,(R (R Z5587 u32 32) u100 100),Z1659,Z1659⟩,⟨(R (R Z2505 u80 80) u128 128),Z6142,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3663,Z6864,Z3663,Z3663⟩⟩,⟨⟨(R Z913 u114 114),Z5221,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1873,(R (R Z5670 u100 100) u124 124),Z1873,Z1873⟩,⟨(R u54 Z2720 54),(R Z6326 u80 80),(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨(R Z4319 u32 32),(R Z7200 u80 80),(R Z4319 u32 32),(R Z4319 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4711 u117 117),Z7326,(R u1 Z15 1)⟩,⟨(R Z967 u67 67),(R Z5275 u124 124),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1937,(R (R (R Z5694 u100 100) u114 114) u117 117),Z1937,Z1937⟩,⟨Z2828,Z6370,Z2828,Z2828⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4865,Z7836,(R (R Z294 u69 69) u72 72)⟩,⟨Z1108,Z5394,Z1108,Z1108⟩,⟨Z2187,Z5836,Z2187,Z2187⟩,⟨(R u121 Z3060 121),Z6592,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z518 u15 15),Z5011,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u28 Z1398 28),(R Z5499 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2344,Z6038,Z2344,Z2344⟩,⟨Z3472,Z6744,Z3472,Z3472⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5133 u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1735,(R (R Z5611 u32 32) u114 114),Z1735,Z1735⟩,⟨Z2637,Z6192,Z2637,Z2637⟩,⟨Z3741,Z6909,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4761,(R Z7465 u80 80),(R u1 Z40 1)⟩,⟨Z983,(R Z5303 u117 117),Z983,Z983⟩,⟨(R u7 Z1986 7),(R Z5736 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6408,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4901 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5419 u100 100),Z1182,Z1182⟩,⟨Z2224,(R Z5861 u114 114),Z2224,Z2224⟩,⟨(R Z3260 u128 128),Z6632,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u28 Z552 28),(R Z5049 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1490,(R (R Z5519 u32 32) u124 124),Z1490,Z1490⟩,⟨Z2404,Z6078,Z2404,Z2404⟩,⟨Z3547,(R Z6780 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),(R Z5161 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z5629 u32 32),Z1805,Z1805⟩,⟨Z2664,(R Z6236 u80 80),Z2664,Z2664⟩,⟨Z3830,(R Z6944 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z87,Z4810,Z7623,Z87⟩,⟨Z1012,(R Z5343 u32 32),Z1012,Z1012⟩,⟨Z2054,(R Z5772 u124 124),Z2054,Z2054⟩,⟨(R u57 Z2947 57),Z6452,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z450,Z4929,Z450,Z450⟩,⟨(R u57 Z1248 57),(R (R Z5441 u32 32) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,Z5968,Z2250,Z2250⟩,⟨Z3355,Z6674,Z3355,Z3355⟩⟩,⟨⟨Z587,Z5079,Z587,Z587⟩,⟨Z1586,Z5563,Z1586,Z1586⟩,⟨Z2454,(R Z6112 u80 80),Z2454,Z2454⟩,⟨Z3613,Z6813,Z3613,Z3613⟩⟩,⟨⟨Z879,(R Z5189 u117 117),Z879,Z879⟩,⟨Z1829,(R Z5651 u32 32),Z1829,Z1829⟩,⟨Z2681,Z6292,Z2681,Z2681⟩,⟨Z3881,(R Z7077 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R Z4840 u100 100),Z7808,(R (R Z188 u67 67) u72 72)⟩,⟨Z1049,(R (R Z5361 u100 100) u124 124),Z1049,Z1049⟩,⟨(R u121 Z2125 121),(R Z5811 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z6508,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z481,Z4972,Z481,Z481⟩,⟨(R Z1339 u94 94),(R Z5471 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2281,Z6006,Z2281,Z2281⟩,⟨Z3415,Z6713,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z628 79),(R (R Z5115 u32 32) u100 100),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1689 65),(R (R Z5591 u32 32) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6152,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,Z6869,Z3689,Z3689⟩⟩,⟨⟨Z917,(R Z5231 u117 117),Z917,Z917⟩,⟨Z1885,(R Z5675 u100 100),Z1885,Z1885⟩,⟨Z2735,(R Z6334 u80 80),Z2735,Z2735⟩,⟨Z4393,Z7225,Z4393,Z4393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4734,Z7396,(R u65 Z21 65)⟩,⟨Z971,Z5284,Z971,Z971⟩,⟨Z1955,(R (R Z5698 u100 100) u117 117),Z1955,Z1955⟩,⟨Z2836,Z6378,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z302 7),(R Z4872 u117 117),Z7846,(R u7 Z302 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5401 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2196,Z5844,Z2196,Z2196⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6602,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u79 Z525 79),(R Z5027 u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u28 Z1408 28),(R (R Z5504 u117 117) u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u126 Z2382 126),Z6046,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,Z6757,Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5137 u100 100),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1760 u100 100),(R Z5616 u32 32),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2645,Z6204,Z2645,Z2645⟩,⟨Z3759,Z6919,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4766 u124 124),(R Z7481 u80 80),(R u1 Z44 1)⟩,⟨(R u28 Z987 28),(R Z5310 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1993 7),(R Z5745 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2885,Z6420,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z343 7),(R Z4908 u32 32),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1206 u32 32),(R Z5427 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2238,(R Z5868 u124 124),Z2238,Z2238⟩,⟨Z3319,Z6644,Z3319,Z3319⟩⟩,⟨⟨(R u28 Z556 28),(R Z5053 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1498 u94 94),(R (R Z5526 u100 100) u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2423 u15 15),Z6086,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3581,(R Z6787 u80 80),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z843 65),Z5165,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5636 u32 32) u124 124),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2668,Z6248,Z2668,Z2668⟩,⟨Z3840,Z6976,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4828 u32 32),Z7630,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,(R Z5347 u32 32),Z1019,Z1019⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5783 u117 117),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2951 121),Z6468,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z458,Z4941,Z458,Z458⟩,⟨(R u121 Z1271 121),(R (R Z5448 u100 100) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,Z5976,Z2254,Z2254⟩,⟨Z3373,Z6684,Z3373,Z3373⟩⟩,⟨⟨(R Z596 u92 92),(R Z5089 u32 32),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u79 Z1595 79),Z5571,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2472,Z6120,Z2472,Z2472⟩,⟨Z3642,Z6825,Z3642,Z3642⟩⟩,⟨⟨Z891,(R Z5202 u114 114),Z891,Z891⟩,⟨Z1833,(R (R Z5659 u100 100) u117 117),Z1833,Z1833⟩,⟨Z2685,(R Z6300 u80 80),Z2685,Z2685⟩,⟨Z3886,Z7148,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4845 u100 100) u117 117),Z7813,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5373,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2140,(R Z5819 u117 117),Z2140,Z2140⟩,⟨(R u57 Z3019 57),Z6518,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z486,(R (R Z4985 u32 32) u114 114),Z486,Z486⟩,⟨(R u28 Z1347 28),(R Z5479 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6014,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3427,Z6718,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z641 79),(R Z5119 u32 32),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1698 65),(R (R Z5595 u32 32) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2566 54),Z6162,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3707,Z6876,Z3707,Z3707⟩⟩,⟨⟨Z928,(R (R Z5241 u32 32) u114 114),Z928,Z928⟩,⟨Z1895,(R Z5680 u100 100),Z1895,Z1895⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6342 u80 80),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R (R Z4453 u32 32) u117 117),Z7267,(R (R Z4453 u32 32) u117 117),(R (R Z4453 u32 32) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4595,Z7283,(R u1 Z5 1)⟩,⟨Z942,(R (R Z5252 u100 100) u114 114),Z942,Z942⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5686 u100 100),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6352,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z267,(R Z4855 u117 117),Z7821,Z267⟩,⟨Z1079,(R Z5380 u124 124),Z1079,Z1079⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5828 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6572,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z491,(R Z4991 u100 100),Z491,Z491⟩,⟨(R Z1388 u92 92),Z5487,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6024,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z6726,Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z5124 u32 32),Z657,Z657⟩,⟨Z1706,(R Z5600 u32 32),Z1706,Z1706⟩,⟨Z2613,(R Z6174 u80 80),Z2613,Z2613⟩,⟨Z3715,Z6881,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4747 u117 117),(R Z7418 u80 80),(R u65 Z33 65)⟩,⟨Z976,(R Z5292 u114 114),Z976,Z976⟩,⟨(R Z1971 u118 118),(R (R (R Z5703 u100 100) u117 117) u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2848,Z6390,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z310 7),Z4886,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R Z5408 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2213,Z5851,Z2213,Z2213⟩,⟨Z3231,Z6612,Z3231,Z3231⟩⟩,⟨⟨(R u79 Z538 79),(R Z5036 u114 114),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z5510 u32 32),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u126 Z2391 126),Z6060,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z6762,Z3517,Z3517⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z5144 u117 117),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1765,(R (R Z5621 u32 32) u117 117),Z1765,Z1765⟩,⟨Z2656,Z6218,Z2656,Z2656⟩,⟨Z3776,Z6928,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4787 u100 100),Z7605,(R u65 Z65 65)⟩,⟨Z999,(R Z5321 u114 114),Z999,Z999⟩,⟨Z2031,Z5754,Z2031,Z2031⟩,⟨Z2914,Z6432,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z398 1),(R Z4915 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1226,(R Z5434 u32 32),Z1226,Z1226⟩,⟨Z2243,Z5954,Z2243,Z2243⟩,⟨Z3325,Z6654,Z3325,Z3325⟩⟩,⟨⟨(R u28 Z563 28),Z5062,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5538 u117 117),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2433,Z6098,Z2433,Z2433⟩,⟨Z3591,(R Z6792 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5179 u114 114) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R (R Z5642 u32 32) u114 114),Z1822,Z1822⟩,⟨Z2674,Z6268,Z2674,Z2674⟩,⟨Z3861,Z7026,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z161,(R Z4833 u32 32),Z7685,Z161⟩,⟨Z1025,(R Z5353 u100 100),Z1025,Z1025⟩,⟨(R u57 Z2095 57),Z5795,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z6484,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z469,Z4958,Z469,Z469⟩,⟨Z1288,(R Z5458 u114 114),Z1288,Z1288⟩,⟨Z2259,Z5988,Z2259,Z2259⟩,⟨Z3384,Z6698,Z3384,Z3384⟩⟩,⟨⟨Z606,(R Z5098 u117 117),Z606,Z606⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5580,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2491,Z6136,Z2491,Z2491⟩,⟨Z3651,Z6858,Z3651,Z3651⟩⟩,⟨⟨Z904,(R Z5218 u117 117),Z904,Z904⟩,⟨Z1838,(R (R Z5666 u100 100) u114 114),Z1838,Z1838⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z6318 u80 80),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,⟨Z4287,(R Z7189 u80 80),Z4287,Z4287⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4659 u117 117),(R Z7302 u80 80),(R u1 Z11 1)⟩,⟨Z958,(R Z5264 u117 117),Z958,Z958⟩,⟨Z1925,(R (R Z5691 u100 100) u124 124),Z1925,Z1925⟩,⟨Z2825,Z6360,Z2825,Z2825⟩⟩,⟨⟨Z272,Z4861,Z7830,Z272⟩,⟨(R u54 Z1089 54),Z5387,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2183,(R Z5832 u117 117),Z2183,Z2183⟩,⟨(R u121 Z3057 121),Z6584,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z5000 u100 100) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1392 u92 92),(R (R Z5495 u114 114) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2336,Z6032,Z2336,Z2336⟩,⟨Z3469,Z6731,Z3469,Z3469⟩⟩,⟨⟨Z685,(R Z5128 u100 100),Z685,Z685⟩,⟨Z1726,(R (R Z5606 u32 32) u124 124),Z1726,Z1726⟩,⟨Z2632,Z6182,Z2632,Z2632⟩,⟨Z3735,Z6888,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4756 u100 100),(R Z7461 u80 80),(R u1 Z37 1)⟩,⟨Z980,(R Z5300 u114 114),Z980,Z980⟩,⟨(R Z1976 u118 118),(R Z5715 u124 124),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6398,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4891 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5414 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2221,(R (R (R Z5858 u114 114) u117 117) u124 124),Z2221,Z2221⟩,⟨Z3257,Z6622,Z3257,Z3257⟩⟩,⟨⟨Z548,(R Z5044 u114 114),Z548,Z548⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5516 u32 32),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z6072,Z2401,Z2401⟩,⟨Z3524,Z6767,Z3524,Z3524⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5151 u114 114),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1789,(R Z5625 u32 32),Z1789,Z1789⟩,⟨Z2661,Z6228,Z2661,Z2661⟩,⟨Z3820,(R Z6938 u80 80),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4797 u124 124),Z7613,(R u65 Z69 65)⟩,⟨Z1006,(R (R Z5340 u32 32) u100 100),Z1006,Z1006⟩,⟨Z2047,(R Z5759 u124 124),Z2047,Z2047⟩,⟨(R (R Z2928 u118 118) u128 128),Z6444,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4924 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1233 u72 72) u87 87),(R Z5438 u32 32),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2247,Z5962,Z2247,Z2247⟩,⟨Z3351,Z6666,Z3351,Z3351⟩⟩,⟨⟨Z574,(R Z5075 u32 32),Z574,Z574⟩,⟨(R u79 Z1582 79),Z5559,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u79 Z2440 79),Z6106,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3609,Z6810,Z3609,Z3609⟩⟩,⟨⟨Z868,(R Z5185 u124 124),Z868,Z868⟩,⟨Z1826,(R (R (R Z5648 u32 32) u117 117) u124 124),Z1826,Z1826⟩,⟨Z2678,Z6284,Z2678,Z2678⟩,⟨Z3868,Z7055,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z165,(R Z4837 u32 32),Z7799,Z165⟩,⟨Z1044,(R Z5358 u100 100),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R (R Z5803 u114 114) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),Z6500,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z478,(R Z4967 u100 100),Z478,Z478⟩,⟨Z1322,Z5466,Z1322,Z1322⟩,⟨Z2269,Z6000,Z2269,Z2269⟩,⟨Z3390,Z6708,Z3390,Z3390⟩⟩,⟨⟨(R Z621 u15 15),Z5106,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1663 1),(R (R Z5588 u32 32) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6144,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3665,Z6865,Z3665,Z3665⟩⟩,⟨⟨(R Z914 u114 114),(R Z5222 u32 32),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1876,(R Z5672 u100 100),Z1876,Z1876⟩,⟨(R u54 Z2722 54),(R Z6328 u80 80),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z4367,Z7215,Z4367,Z4367⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4715 u117 117) u124 124),Z7327,(R u1 Z16 1)⟩,⟨(R (R Z968 u67 67) u87 87),Z5277,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1951,(R (R Z5695 u100 100) u114 114),Z1951,Z1951⟩,⟨Z2829,Z6372,Z2829,Z2829⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4866 u124 124),Z7840,(R (R Z295 u69 69) u72 72)⟩,⟨Z1114,(R Z5395 u124 124),Z1114,Z1114⟩,⟨Z2188,(R (R Z5839 u114 114) u117 117),Z2188,Z2188⟩,⟨(R u28 Z3091 28),Z6594,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z519 u15 15),(R Z5015 u114 114),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u28 Z1402 28),Z5500,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2346,Z6040,Z2346,Z2346⟩,⟨Z3475,(R Z6749 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5134 u100 100) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,(R (R Z5613 u32 32) u117 117),Z1743,Z1743⟩,⟨Z2638,Z6198,Z2638,Z2638⟩,⟨Z3750,Z6911,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4762 u114 114),(R Z7466 u80 80),(R u1 Z41 1)⟩,⟨(R u28 Z984 28),(R Z5307 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1987 7),(R (R Z5739 u114 114) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,Z6414,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),Z4904,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1195,Z5420,Z1195,Z1195⟩,⟨Z2233,(R (R Z5864 u117 117) u124 124),Z2233,Z2233⟩,⟨(R Z3261 u128 128),Z6634,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z553,Z5050,Z553,Z553⟩,⟨(R Z1495 u94 94),(R Z5520 u32 32),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2407,Z6080,Z2407,Z2407⟩,⟨Z3550,(R Z6781 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),Z5162,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5631 u32 32),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2665,Z6238,Z2665,Z2665⟩,⟨Z3833,Z6963,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4817,Z7625,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1015,(R Z5344 u32 32),Z1015,Z1015⟩,⟨Z2055,(R (R Z5775 u114 114) u117 117),Z2055,Z2055⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6460,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z452,(R Z4931 u114 114),Z452,Z452⟩,⟨(R u121 Z1265 121),(R Z5442 u32 32),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2251,(R Z5970 u80 80),Z2251,Z2251⟩,⟨Z3357,Z6676,Z3357,Z3357⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z5082 u114 114),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u79 Z1589 79),Z5565,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2459,Z6114,Z2459,Z2459⟩,⟨Z3620,Z6814,Z3620,Z3620⟩⟩,⟨⟨Z882,(R Z5190 u124 124),Z882,Z882⟩,⟨Z1830,(R (R Z5652 u32 32) u124 124),Z1830,Z1830⟩,⟨Z2682,(R Z6294 u80 80),Z2682,Z2682⟩,⟨Z3882,(R Z7078 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z4842 u100 100),Z7809,(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1054,(R Z5367 u114 114),Z1054,Z1054⟩,⟨(R u121 Z2126 121),(R (R Z5812 u117 117) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),Z6512,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z482,(R Z4975 u117 117),Z482,Z482⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5475 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6008,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3422,Z6714,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z629 79),(R Z5116 u32 32),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1692 65),(R (R (R Z5592 u32 32) u100 100) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6154,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,Z6870,Z3690,Z3690⟩⟩,⟨⟨Z919,(R (R Z5235 u32 32) u100 100),Z919,Z919⟩,⟨Z1888,(R (R Z5676 u100 100) u117 117),Z1888,Z1888⟩,⟨(R Z2745 u61 61),(R Z6336 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4405 u117 117),Z7226,(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4737,(R Z7411 u80 80),(R u65 Z22 65)⟩,⟨(R u28 Z972 28),Z5285,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1957,(R Z5699 u100 100),Z1957,Z1957⟩,⟨Z2837,Z6380,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z303 7),(R Z4874 u124 124),Z7848,(R u7 Z303 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5403 u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2198,Z5846,Z2198,Z2198⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6604,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u79 Z526 79),Z5031,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u28 Z1409 28),(R Z5505 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2384 126),Z6048,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,Z6758,Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5138,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5617 u32 32),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2646,Z6208,Z2646,Z2646⟩,⟨Z3760,Z6920,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4775,(R Z7484 u80 80),(R u1 Z45 1)⟩,⟨(R u28 Z988 28),(R Z5314 u32 32),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1995 7),Z5746,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,Z6422,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z344 7),(R Z4909 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u32 32),Z5428,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2239,(R (R Z5869 u117 117) u124 124),Z2239,Z2239⟩,⟨Z3320,Z6646,Z3320,Z3320⟩⟩,⟨⟨Z557,(R Z5054 u124 124),Z557,Z557⟩,⟨Z1553,(R (R Z5528 u100 100) u117 117),Z1553,Z1553⟩,⟨(R Z2425 u15 15),Z6090,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3583,(R Z6788 u80 80),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z845 65),(R Z5168 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5638 u32 32) u114 114),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2669,Z6252,Z2669,Z2669⟩,⟨Z3854,Z6977,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4829 u32 32),Z7632,Z141⟩,⟨(R Z1020 u92 92),(R (R Z5348 u32 32) u117 117),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z5784 u117 117) u124 124),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2952 121),Z6472,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,(R Z4946 u114 114),Z459,Z459⟩,⟨(R u121 Z1274 121),(R Z5449 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2255,Z5978,Z2255,Z2255⟩,⟨Z3375,Z6686,Z3375,Z3375⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5092,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u79 Z1598 79),(R (R Z5573 u114 114) u117 117),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6124,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3644,Z6827,Z3644,Z3644⟩⟩,⟨⟨Z892,(R Z5204 u117 117),Z892,Z892⟩,⟨Z1834,(R (R Z5661 u100 100) u124 124),Z1834,Z1834⟩,⟨Z2686,(R Z6302 u80 80),Z2686,Z2686⟩,⟨(R Z4107 u117 117),Z7163,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4846 u100 100),Z7815,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5375,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2145,Z5822,Z2145,Z2145⟩,⟨(R u57 Z3020 57),Z6524,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z487,(R (R Z4987 u32 32) u117 117),Z487,Z487⟩,⟨(R u28 Z1349 28),Z5481,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6016,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3428,Z6719,Z3428,Z3428⟩⟩,⟨⟨(R Z650 u69 69),(R Z5120 u32 32),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1700 65),(R (R (R Z5596 u32 32) u100 100) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2572 54),Z6166,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3708,Z6877,Z3708,Z3708⟩⟩,⟨⟨Z935,(R (R Z5243 u32 32) u117 117),Z935,Z935⟩,⟨Z1897,(R (R Z5681 u100 100) u114 114),Z1897,Z1897⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6344 u80 80),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R Z4457 u32 32),Z7268,(R Z4457 u32 32),(R Z4457 u32 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4633 u117 117),Z7285,(R u1 Z6 1)⟩,⟨Z943,(R (R Z5254 u100 100) u117 117),Z943,Z943⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5687 u100 100) u114 114),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6354,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z268,Z4856,Z7823,Z268⟩,⟨Z1082,Z5383,Z1082,Z1082⟩,⟨Z2169,Z5829,Z2169,Z2169⟩,⟨(R u57 Z3032 57),Z6576,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z492,(R Z4995 u100 100),Z492,Z492⟩,⟨(R Z1389 u92 92),(R Z5492 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6026,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,Z6727,Z3446,Z3446⟩⟩,⟨⟨Z663,(R (R Z5125 u32 32) u124 124),Z663,Z663⟩,⟨Z1712,(R (R Z5602 u32 32) u114 114),Z1712,Z1712⟩,⟨Z2619,(R Z6176 u80 80),Z2619,Z2619⟩,⟨Z3716,Z6882,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4748,(R Z7420 u80 80),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z977,(R Z5294 u117 117),Z977,Z977⟩,⟨(R Z1973 u118 118),(R (R Z5704 u100 100) u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2856,Z6392,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z316 7),(R Z4887 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5411,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2214,(R Z5854 u114 114),Z2214,Z2214⟩,⟨(R (R Z3232 u61 61) u64 64),Z6614,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z543 u67 67),(R Z5038 u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5512 u32 32),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u126 Z2393 126),Z6066,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z6763,Z3519,Z3519⟩⟩,⟨⟨Z771,Z5145,Z771,Z771⟩,⟨Z1773,(R Z5622 u32 32),Z1773,Z1773⟩,⟨Z2658,Z6220,Z2658,Z2658⟩,⟨Z3789,Z6929,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4789,Z7606,(R u65 Z66 65)⟩,⟨Z1000,(R Z5323 u117 117),Z1000,Z1000⟩,⟨Z2041,(R Z5755 u114 114),Z2041,Z2041⟩,⟨Z2923,Z6434,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z415 65),(R Z4917 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1229 u72 72) u87 87),(R Z5435 u32 32),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2244,Z5956,Z2244,Z2244⟩,⟨Z3326,Z6656,Z3326,Z3326⟩⟩,⟨⟨Z564,Z5066,Z564,Z564⟩,⟨(R (R Z1578 u15 15) u32 32),Z5541,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u79 Z2434 79),Z6100,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3593,Z6793,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R Z5180 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,(R (R Z5643 u32 32) u117 117),Z1823,Z1823⟩,⟨Z2675,Z6272,Z2675,Z2675⟩,⟨Z3862,Z7029,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4834 u32 32) u117 117),Z7728,Z162⟩,⟨Z1027,(R Z5354 u100 100),Z1027,Z1027⟩,⟨(R u121 Z2112 121),(R Z5798 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z6486,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z470,Z4961,Z470,Z470⟩,⟨(R u28 Z1291 28),Z5459,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2260,Z5994,Z2260,Z2260⟩,⟨Z3385,Z6700,Z3385,Z3385⟩⟩,⟨⟨Z609,Z5099,Z609,Z609⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5581 u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6138,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3656,Z6859,Z3656,Z3656⟩⟩,⟨⟨Z907,Z5219,Z907,Z907⟩,⟨Z1844,(R (R Z5668 u100 100) u117 117),Z1844,Z1844⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z6320 u80 80),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,⟨(R Z4299 u117 117),(R Z7198 u80 80),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4679 u114 114) u117 117),(R Z7303 u80 80),(R u1 Z13 1)⟩,⟨(R (R Z964 u67 67) u87 87),Z5265,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1928,(R Z5692 u100 100),Z1928,Z1928⟩,⟨Z2826,Z6366,Z2826,Z2826⟩⟩,⟨⟨Z292,(R Z4862 u114 114),Z7832,Z292⟩,⟨Z1103,(R Z5388 u124 124),Z1103,Z1103⟩,⟨Z2185,(R (R Z5833 u117 117) u124 124),Z2185,Z2185⟩,⟨(R u121 Z3058 121),Z6586,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z516 u15 15),(R Z5008 u117 117),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1393,(R Z5496 u114 114),Z1393,Z1393⟩,⟨Z2339,Z6034,Z2339,Z2339⟩,⟨Z3470,Z6732,Z3470,Z3470⟩⟩,⟨⟨Z696,(R Z5129 u100 100),Z696,Z696⟩,⟨Z1729,(R Z5608 u32 32),Z1729,Z1729⟩,⟨Z2634,Z6184,Z2634,Z2634⟩,⟨Z3737,Z6897,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4758,(R Z7463 u80 80),(R u1 Z38 1)⟩,⟨(R u28 Z981 28),(R (R Z5301 u114 114) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1981 7),Z5717,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z6400,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4892 u114 114) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5415 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2222,(R (R Z5859 u114 114) u117 117),Z2222,Z2222⟩,⟨(R Z3258 u128 128),Z6626,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z5045 u114 114) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1484,(R (R Z5517 u32 32) u117 117),Z1484,Z1484⟩,⟨Z2402,Z6074,Z2402,Z2402⟩,⟨Z3545,Z6775,Z3545,Z3545⟩⟩,⟨⟨(R Z784 u32 32),(R Z5155 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1790,(R (R Z5626 u32 32) u114 114),Z1790,Z1790⟩,⟨Z2662,Z6232,Z2662,Z2662⟩,⟨Z3823,(R Z6940 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4807 u114 114),Z7616,(R u65 Z70 65)⟩,⟨Z1008,(R Z5341 u32 32),Z1008,Z1008⟩,⟨Z2052,(R Z5768 u114 114),Z2052,Z2052⟩,⟨(R Z2929 u128 128),Z6446,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z436,(R Z4925 u100 100),Z436,Z436⟩,⟨Z1235,(R (R Z5439 u32 32) u117 117),Z1235,Z1235⟩,⟨Z2248,Z5964,Z2248,Z2248⟩,⟨Z3352,Z6668,Z3352,Z3352⟩⟩,⟨⟨Z576,(R Z5076 u100 100),Z576,Z576⟩,⟨Z1583,Z5561,Z1583,Z1583⟩,⟨(R u79 Z2446 79),Z6108,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3610,Z6811,Z3610,Z3610⟩⟩,⟨⟨Z875,(R Z5187 u117 117),Z875,Z875⟩,⟨Z1827,(R (R Z5649 u32 32) u117 117),Z1827,Z1827⟩,⟨Z2679,Z6286,Z2679,Z2679⟩,⟨Z3875,Z7064,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z166,(R Z4838 u100 100),Z7801,Z166⟩,⟨Z1046,(R (R Z5359 u100 100) u117 117),Z1046,Z1046⟩,⟨(R u121 Z2121 121),(R Z5804 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),Z6502,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z479,Z4968,Z479,Z479⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5467 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2272,Z6002,Z2272,Z2272⟩,⟨Z3412,Z6710,Z3412,Z3412⟩⟩,⟨⟨(R Z623 u15 15),Z5108,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1666 1),(R (R Z5589 u32 32) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6148,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3666,Z6867,Z3666,Z3666⟩⟩,⟨⟨(R Z915 u114 114),(R Z5223 u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1877,(R Z5673 u100 100),Z1877,Z1877⟩,⟨(R u54 Z2723 54),(R Z6330 u80 80),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨(R Z4369 u32 32),Z7221,(R Z4369 u32 32),(R Z4369 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4719 u117 117),Z7375,(R u1 Z17 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5278,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1952,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1952,Z1952⟩,⟨Z2830,Z6374,Z2830,Z2830⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4868,Z7843,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5397 u114 114),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2189,(R Z5840 u114 114),Z2189,Z2189⟩,⟨(R (R Z3092 u58 58) u64 64),Z6596,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z520 79),(R Z5017 u117 117),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u28 Z1403 28),Z5502,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2377 126),(R Z6042 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3488,Z6751,Z3488,Z3488⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5135 u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1756,(R Z5614 u32 32),Z1756,Z1756⟩,⟨Z2643,Z6200,Z2643,Z2643⟩,⟨Z3754,Z6912,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4764 u117 117),(R Z7472 u80 80),(R u1 Z42 1)⟩,⟨(R u28 Z985 28),(R (R Z5308 u117 117) u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1990 7),(R Z5740 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u54 Z2879 54),Z6416,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u7 Z341 7),Z4905,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u32 32),Z5423,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2236,(R Z5865 u117 117),Z2236,Z2236⟩,⟨Z3317,Z6636,Z3317,Z3317⟩⟩,⟨⟨(R u28 Z554 28),(R Z5051 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1496 u94 94),(R Z5521 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2413,Z6082,Z2413,Z2413⟩,⟨Z3564,(R Z6785 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),(R Z5163 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z5632 u32 32) u114 114),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2666,Z6240,Z2666,Z2666⟩,⟨Z3835,Z6966,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4826 u32 32) u100 100),Z7627,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5345 u32 32),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2070,(R Z5776 u114 114),Z2070,Z2070⟩,⟨(R u121 Z2949 121),Z6462,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z453,(R Z4933 u117 117),Z453,Z453⟩,⟨(R u121 Z1268 121),(R Z5444 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2252,(R Z5972 u80 80),Z2252,Z2252⟩,⟨Z3359,Z6680,Z3359,Z3359⟩⟩,⟨⟨(R Z594 u80 80),Z5085,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u79 Z1591 79),(R Z5566 u114 114),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2461,Z6116,Z2461,Z2461⟩,⟨Z3632,Z6816,Z3632,Z3632⟩⟩,⟨⟨Z885,Z5191,Z885,Z885⟩,⟨Z1831,(R Z5655 u100 100),Z1831,Z1831⟩,⟨Z2683,(R Z6296 u80 80),Z2683,Z2683⟩,⟨Z3883,(R Z7079 u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z4843 u100 100) u114 114),Z7810,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5369 u117 117),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2131,(R Z5813 u117 117),Z2131,Z2131⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6514,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z483,(R Z4982 u32 32),Z483,Z483⟩,⟨Z1341,(R Z5477 u117 117),Z1341,Z1341⟩,⟨(R Z2290 u100 100),Z6010,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3424,Z6715,Z3424,Z3424⟩⟩,⟨⟨Z635,(R Z5117 u32 32),Z635,Z635⟩,⟨(R u65 Z1694 65),(R (R Z5593 u32 32) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6158,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,Z6872,Z3691,Z3691⟩⟩,⟨⟨Z922,(R Z5238 u32 32),Z922,Z922⟩,⟨Z1893,(R (R Z5678 u100 100) u124 124),Z1893,Z1893⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z6338 u80 80),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨(R (R Z4445 u32 32) u114 114),Z7265,(R (R Z4445 u32 32) u114 114),(R (R Z4445 u32 32) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4738 u32 32),(R Z7415 u80 80),(R u65 Z23 65)⟩,⟨Z973,(R Z5286 u114 114),Z973,Z973⟩,⟨Z1959,(R (R Z5700 u100 100) u124 124),Z1959,Z1959⟩,⟨Z2839,Z6382,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z305 7),Z4875,Z7849,(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5404 u114 114) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R Z5847 u117 117),Z2207,Z2207⟩,⟨(R u126 Z3198 126),Z6606,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z529,(R Z5032 u117 117),Z529,Z529⟩,⟨(R u28 Z1410 28),(R Z5506 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2386 126),Z6050,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,Z6759,Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5139,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5618 u32 32),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2647,Z6212,Z2647,Z2647⟩,⟨Z3762,Z6924,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4780 u117 117),Z7499,(R u65 Z62 65)⟩,⟨Z989,Z5316,Z989,Z989⟩,⟨(R u7 Z1996 7),(R Z5747 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2897,Z6424,Z2897,Z2897⟩⟩,⟨⟨Z387,Z4912,Z387,Z387⟩,⟨Z1219,Z5430,Z1219,Z1219⟩,⟨Z2240,(R Z5870 u117 117),Z2240,Z2240⟩,⟨Z3321,Z6648,Z3321,Z3321⟩⟩,⟨⟨(R u28 Z558 28),Z5058,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1566,(R Z5529 u100 100),Z1566,Z1566⟩,⟨(R Z2427 u15 15),Z6092,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3585,(R Z6789 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z847 65),(R Z5174 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R (R (R Z5639 u32 32) u114 114) u117 117),Z1819,Z1819⟩,⟨Z2670,Z6260,Z2670,Z2670⟩,⟨Z3858,Z7011,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z152,(R Z4830 u32 32),Z7665,Z152⟩,⟨(R Z1021 u92 92),(R Z5349 u32 32),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5786 u124 124),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2953 121),Z6474,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z460,Z4952,Z460,Z460⟩,⟨(R u121 Z1276 121),(R (R Z5450 u100 100) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z5980,Z2256,Z2256⟩,⟨Z3376,Z6688,Z3376,Z3376⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5093,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R Z1601 u87 87),(R (R Z5575 u114 114) u124 124),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6126,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3645,Z6828,Z3645,Z3645⟩⟩,⟨⟨Z895,(R Z5206 u124 124),Z895,Z895⟩,⟨Z1835,(R Z5662 u100 100),Z1835,Z1835⟩,⟨Z2699,(R Z6304 u80 80),Z2699,Z2699⟩,⟨Z4119,Z7164,Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4847 u100 100) u124 124),Z7817,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5376 u114 114),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2151,(R (R Z5824 u114 114) u117 117),Z2151,Z2151⟩,⟨(R u57 Z3021 57),Z6528,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z488,(R Z4988 u32 32),Z488,Z488⟩,⟨Z1358,Z5483,Z1358,Z1358⟩,⟨(R (R Z2294 u100 100) u124 124),Z6018,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3430,Z6723,Z3430,Z3430⟩⟩,⟨⟨Z652,(R (R Z5121 u32 32) u114 114),Z652,Z652⟩,⟨(R u65 Z1701 65),(R (R Z5597 u32 32) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6168,Z2576,Z2576⟩,⟨Z3710,Z6878,Z3710,Z3710⟩⟩,⟨⟨Z938,(R (R Z5245 u32 32) u124 124),Z938,Z938⟩,⟨Z1902,(R (R Z5683 u100 100) u117 117),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6346 u80 80),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨(R Z4467 u32 32),Z7270,(R Z4467 u32 32),(R Z4467 u32 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4635 u117 117),Z7288,(R u1 Z7 1)⟩,⟨Z945,(R (R Z5256 u100 100) u124 124),Z945,Z945⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5689 u100 100) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6356,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z269,(R Z4857 u124 124),Z7825,Z269⟩,⟨(R u54 Z1083 54),(R Z5384 u114 114),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2177,(R Z5830 u124 124),Z2177,Z2177⟩,⟨(R u121 Z3055 121),Z6580,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z493,(R (R Z4996 u100 100) u114 114),Z493,Z493⟩,⟨(R Z1390 u92 92),Z5493,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6028,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,Z6729,Z3447,Z3447⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5126 u32 32),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,(R (R Z5604 u32 32) u117 117),Z1723,Z1723⟩,⟨Z2620,Z6178,Z2620,Z2620⟩,⟨Z3722,Z6883,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R Z4749 u124 124),(R Z7421 u80 80),Z35⟩,⟨(R u28 Z978 28),(R Z5296 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1974 u118 118),(R (R Z5705 u100 100) u124 124),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2872 u103 103) u117 117),Z6394,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4888,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1143 7),(R Z5412 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2217,(R (R Z5855 u114 114) u124 124),Z2217,Z2217⟩,⟨(R (R Z3233 u61 61) u64 64),Z6618,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z546,(R Z5040 u124 124),Z546,Z546⟩,⟨Z1461,(R Z5513 u32 32),Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6068,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,(R Z6764 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5146 u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1787,(R (R Z5623 u32 32) u124 124),Z1787,Z1787⟩,⟨Z2659,Z6224,Z2659,Z2659⟩,⟨Z3806,(R Z6933 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4793 u114 114),Z7607,(R u65 Z67 65)⟩,⟨Z1002,Z5324,Z1002,Z1002⟩,⟨Z2042,(R Z5757 u117 117),Z2042,Z2042⟩,⟨(R (R Z2925 u118 118) u128 128),Z6440,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4919 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5436 u32 32),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2245,Z5958,Z2245,Z2245⟩,⟨Z3328,Z6660,Z3328,Z3328⟩⟩,⟨⟨(R u28 Z565 28),(R Z5067 u114 114),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1579 u15 15),Z5551,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u79 Z2437 79),Z6102,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3595,Z6804,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5181 u114 114) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,(R Z5644 u32 32),Z1824,Z1824⟩,⟨Z2676,Z6276,Z2676,Z2676⟩,⟨Z3863,Z7030,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z163,(R Z4835 u32 32),Z7789,Z163⟩,⟨Z1032,(R Z5356 u100 100),Z1032,Z1032⟩,⟨(R u121 Z2115 121),(R Z5800 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2958 121),Z6488,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z472,(R Z4962 u117 117),Z472,Z472⟩,⟨(R u28 Z1302 28),(R Z5460 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2261,Z5996,Z2261,Z2261⟩,⟨Z3386,Z6702,Z3386,Z3386⟩⟩,⟨⟨Z618,Z5101,Z618,Z618⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5583 u117 117),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6140,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3661,Z6861,Z3661,Z3661⟩⟩,⟨⟨(R Z912 u114 114),(R Z5220 u124 124),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1871,(R Z5669 u100 100),Z1871,Z1871⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z6324 u80 80),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,⟨Z4311,(R Z7199 u80 80),Z4311,Z4311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4683 u114 114),Z7324,(R u1 Z14 1)⟩,⟨(R (R Z966 u67 67) u87 87),(R Z5273 u117 117),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1931,(R (R Z5693 u100 100) u114 114),Z1931,Z1931⟩,⟨Z2827,Z6368,Z2827,Z2827⟩⟩,⟨⟨Z293,(R Z4864 u117 117),Z7834,Z293⟩,⟨Z1105,(R Z5393 u117 117),Z1105,Z1105⟩,⟨Z2186,(R Z5834 u117 117),Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z6588,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z517,(R Z5010 u124 124),Z517,Z517⟩,⟨(R u28 Z1396 28),(R (R Z5497 u114 114) u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2342,Z6036,Z2342,Z2342⟩,⟨Z3471,(R Z6733 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5132 u100 100) u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1734,(R Z5610 u32 32),Z1734,Z1734⟩,⟨Z2635,Z6188,Z2635,Z2635⟩,⟨Z3739,Z6901,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4759,(R Z7464 u80 80),(R u1 Z39 1)⟩,⟨Z982,(R Z5302 u114 114),Z982,Z982⟩,⟨(R u7 Z1984 7),(R Z5723 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2876 u87 87) u103 103),Z6404,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4899 u117 117) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5418 u32 32),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2223,(R (R Z5860 u114 114) u124 124),Z2223,Z2223⟩,⟨(R Z3259 u128 128),Z6628,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z551,(R Z5047 u117 117),Z551,Z551⟩,⟨Z1487,(R Z5518 u32 32),Z1487,Z1487⟩,⟨Z2403,Z6076,Z2403,Z2403⟩,⟨Z3546,Z6778,Z3546,Z3546⟩⟩,⟨⟨Z811,Z5158,Z811,Z811⟩,⟨Z1791,(R (R Z5628 u32 32) u117 117),Z1791,Z1791⟩,⟨Z2663,(R Z6234 u80 80),Z2663,Z2663⟩,⟨Z3824,(R Z6942 u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4809 u117 117),Z7621,(R u65 Z71 65)⟩,⟨Z1009,(R Z5342 u32 32),Z1009,Z1009⟩,⟨Z2053,(R Z5770 u117 117),Z2053,Z2053⟩,⟨(R (R Z2930 u118 118) u128 128),Z6448,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z440,Z4928,Z440,Z440⟩,⟨(R u57 Z1242 57),(R Z5440 u32 32),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,Z5966,Z2249,Z2249⟩,⟨Z3353,Z6672,Z3353,Z3353⟩⟩,⟨⟨Z581,Z5078,Z581,Z581⟩,⟨(R u79 Z1585 79),(R Z5562 u117 117),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2448 u103 103),(R Z6110 u80 80),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3611,Z6812,Z3611,Z3611⟩⟩,⟨⟨Z877,(R (R Z5188 u117 117) u124 124),Z877,Z877⟩,⟨Z1828,(R (R Z5650 u32 32) u124 124),Z1828,Z1828⟩,⟨Z2680,Z6288,Z2680,Z2680⟩,⟨Z3880,(R Z7069 u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z181,(R Z4839 u100 100),Z7806,Z181⟩,⟨Z1047,(R Z5360 u100 100),Z1047,Z1047⟩,⟨(R u121 Z2123 121),(R (R Z5805 u114 114) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z6504,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z480,Z4971,Z480,Z480⟩,⟨(R (R Z1337 u92 92) u94 94),Z5470,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2275,Z6004,Z2275,Z2275⟩,⟨Z3413,Z6712,Z3413,Z3413⟩⟩,⟨⟨(R Z625 u15 15),(R Z5111 u117 117),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1672 1),(R (R Z5590 u32 32) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6150,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3668,Z6868,Z3668,Z3668⟩⟩,⟨⟨(R Z916 u114 114),Z5227,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1879,(R (R Z5674 u100 100) u114 114),Z1879,Z1879⟩,⟨(R u54 Z2729 54),(R Z6332 u80 80),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R Z4371 u32 32),Z7222,(R Z4371 u32 32),(R Z4371 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4733,Z7390,(R u1 Z18 1)⟩,⟨Z970,(R Z5281 u117 117),Z970,Z970⟩,⟨Z1954,(R (R Z5697 u100 100) u114 114),Z1954,Z1954⟩,⟨Z2833,Z6376,Z2833,Z2833⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4869,Z7844,(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5399 u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2194,(R (R Z5841 u114 114) u124 124),Z2194,Z2194⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6600,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z522,(R Z5019 u124 124),Z522,Z522⟩,⟨(R u28 Z1404 28),(R Z5503 u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2380 126),(R Z6044 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z6756,Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5136 u100 100) u124 124),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5615 u32 32) u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2644,Z6202,Z2644,Z2644⟩,⟨Z3756,(R Z6917 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4765,(R Z7477 u80 80),(R u1 Z43 1)⟩,⟨Z986,(R Z5309 u117 117),Z986,Z986⟩,⟨(R u7 Z1992 7),(R (R Z5741 u114 114) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2884,Z6418,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z342 7),Z4906,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,Z5426,Z1205,Z1205⟩,⟨Z2237,(R Z5866 u124 124),Z2237,Z2237⟩,⟨Z3318,Z6638,Z3318,Z3318⟩⟩,⟨⟨Z555,(R (R Z5052 u117 117) u124 124),Z555,Z555⟩,⟨(R Z1497 u94 94),(R Z5524 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2415,Z6084,Z2415,Z2415⟩,⟨Z3570,(R Z6786 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),Z5164,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5634 u32 32) u117 117),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2667,Z6244,Z2667,Z2667⟩,⟨Z3837,Z6974,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4827 u32 32),Z7628,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1018 u92 92),(R (R Z5346 u32 32) u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5777 u114 114) u124 124),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2950 121),Z6464,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z456,Z4937,Z456,Z456⟩,⟨(R u121 Z1270 121),(R Z5447 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,Z5974,Z2253,Z2253⟩,⟨Z3372,Z6682,Z3372,Z3372⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5086 u124 124),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1592,(R Z5568 u117 117),Z1592,Z1592⟩,⟨Z2463,Z6118,Z2463,Z2463⟩,⟨Z3635,Z6817,Z3635,Z3635⟩⟩,⟨⟨Z887,Z5197,Z887,Z887⟩,⟨Z1832,(R (R Z5657 u100 100) u114 114),Z1832,Z1832⟩,⟨Z2684,(R Z6298 u80 80),Z2684,Z2684⟩,⟨Z3885,Z7092,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),(R Z4844 u100 100),Z7812,(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5370,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2136,(R Z5814 u124 124),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6516,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z485,(R Z4983 u32 32),Z485,Z485⟩,⟨(R u28 Z1346 28),Z5478,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2291 u124 124),Z6012,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3425,(R Z6716 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z638 79),(R Z5118 u32 32),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1695 65),(R (R (R Z5594 u32 32) u100 100) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2561 54),Z6160,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3696,Z6874,Z3696,Z3696⟩⟩,⟨⟨Z926,(R Z5239 u32 32),Z926,Z926⟩,⟨Z1894,(R Z5679 u100 100),Z1894,Z1894⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6340 u80 80),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R (R Z4447 u32 32) u114 114),Z7266,(R (R Z4447 u32 32) u114 114),(R (R Z4447 u32 32) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4744,(R Z7416 u80 80),(R u65 Z31 65)⟩,⟨Z974,(R Z5288 u117 117),Z974,Z974⟩,⟨Z1961,(R Z5701 u100 100),Z1961,Z1961⟩,⟨Z2840,Z6384,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z306 7),Z4876,Z7851,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5405 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,(R (R Z5848 u117 117) u124 124),Z2210,Z2210⟩,⟨(R u126 Z3205 126),Z6608,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u79 Z531 79),(R Z5034 u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u28 Z1414 28),Z5507,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u126 Z2388 126),Z6052,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,Z6760,Z3503,Z3503⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5140,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z1763 u114 114),(R (R Z5619 u32 32) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2649,Z6214,Z2649,Z2649⟩,⟨Z3763,Z6925,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4782 u124 124),Z7562,(R u65 Z63 65)⟩,⟨(R u28 Z990 28),Z5317,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1997 7),(R (R Z5748 u117 117) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2910,Z6428,Z2910,Z2910⟩⟩,⟨⟨(R u1 Z389 1),Z4913,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,(R Z5432 u32 32),Z1221,Z1221⟩,⟨Z2241,(R (R Z5871 u117 117) u124 124),Z2241,Z2241⟩,⟨Z3322,Z6650,Z3322,Z3322⟩⟩,⟨⟨(R u28 Z560 28),(R Z5060 u32 32),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1568,(R (R Z5530 u100 100) u124 124),Z1568,Z1568⟩,⟨Z2430,Z6094,Z2430,Z2430⟩,⟨Z3586,(R Z6790 u80 80),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z849 65),(R Z5176 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R (R Z5640 u32 32) u114 114),Z1820,Z1820⟩,⟨Z2671,Z6262,Z2671,Z2671⟩,⟨Z3859,Z7014,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z157,(R Z4831 u32 32),Z7671,Z157⟩,⟨(R Z1022 u92 92),(R (R Z5350 u32 32) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2086 57),(R Z5792 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6476,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z461,(R Z4953 u32 32),Z461,Z461⟩,⟨(R u121 Z1277 121),(R Z5451 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2257,Z5982,Z2257,Z2257⟩,⟨Z3378,Z6690,Z3378,Z3378⟩⟩,⟨⟨Z599,Z5094,Z599,Z599⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5577 u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2481,Z6128,Z2481,Z2481⟩,⟨Z3647,Z6856,Z3647,Z3647⟩⟩,⟨⟨Z901,(R Z5209 u32 32),Z901,Z901⟩,⟨Z1836,(R Z5663 u100 100),Z1836,Z1836⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z6308 u80 80),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,⟨(R Z4201 u32 32),Z7167,(R Z4201 u32 32),(R Z4201 u32 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4848 u100 100),Z7818,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5378 u117 117),Z1076,Z1076⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5825 u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6532,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z489,(R (R Z4989 u32 32) u124 124),Z489,Z489⟩,⟨Z1378,(R Z5484 u117 117),Z1378,Z1378⟩,⟨Z2295,Z6020,Z2295,Z2295⟩,⟨Z3441,Z6724,Z3441,Z3441⟩⟩,⟨⟨Z653,(R Z5122 u32 32),Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z5598 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2579 54),Z6170,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3712,Z6879,Z3712,Z3712⟩⟩,⟨⟨Z940,(R Z5246 u32 32),Z940,Z940⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5684 u100 100),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6348 u80 80),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨(R Z4575 u117 117),Z7273,(R Z4575 u117 117),(R Z4575 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33541 ok33541)
