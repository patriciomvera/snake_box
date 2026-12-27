import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s10257 : Store4 := (node (node (node (node (node (lf 1204357) (lf 2023635) (lf 1117010363385823304) (lf 1204357)) (node (lf 12148170915) (lf 3416479) (lf 12148170915) (lf 12148170915)) (node (lf 135254427492562) (lf 98960878862388) (lf 135254427492562) (lf 135254427492562)) (node (lf 61029808136231) (lf 123151745499194) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1220629) (lf 7986798679) (lf 8634112170965712289876) (lf 1220629)) (node (lf 13624729795) (lf 1008892084880932892) (lf 13624729795) (lf 13624729795)) (node (lf 5973385289) (lf 1008905279020531764) (lf 5973385289) (lf 5973385289)) (node (lf 66527500738601) (lf 1026932871938015296) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 4362346525) (lf 210015244697694) (lf 1117019159881777254) (lf 4362346525)) (node (lf 14362927298) (lf 7822230227550390878248) (lf 14362927298) (lf 14362927298)) (node (lf 745549) (lf 954862085505450036) (lf 745549) (lf 745549)) (node (lf 1630363545429098538) (lf 1117010363385823296) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 58827831877675) (lf 3457383) (lf 7969930297422576746566) (lf 58827831877675)) (node (lf 132506252353741) (lf 1080956277062369320) (lf 132506252353741) (lf 132506252353741)) (node (lf 15504023779) (lf 8634085131775761973300) (lf 15504023779) (lf 15504023779)) (node (lf 69826572574823) (lf 1080990361923141696) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 10000343173) (lf 1859763) (lf 8486457149184428113996) (lf 10000343173)) (node (lf 1387137825643986964) (lf 3441023) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603593) (lf 98962086821940) (lf 48934106603593) (lf 48934106603593)) (node (lf 9076870068535266394278) (lf 6040387648) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46732801187861) (lf 16577781975) (lf 1053958869493825620) (lf 46732801187861)) (node (lf 55530505183301) (lf 954848888547246108) (lf 55530505183301) (lf 55530505183301)) (node (lf 8120967257) (lf 98964502806580) (lf 8120967257) (lf 8120967257)) (node (lf 132506789404901) (lf 1008922871206674496) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476983971) (lf 3457353) (lf 138004682096662) (lf 11476983971)) (node (lf 44535120453701) (lf 8412526037910170271784) (lf 44535120453701) (lf 44535120453701)) (node (lf 794653) (lf 8855401024664405458996) (lf 794653) (lf 794653)) (node (lf 15906726117) (lf 126450683035712) (lf 15906726117) (lf 15906726117))) (node (node (lf 129754184655018) (lf 3457387) (lf 8560262142076933308496) (lf 129754184655018)) (node (lf 14430150867) (lf 1026913080728829992) (lf 14430150867) (lf 14430150867)) (node (lf 15772475619) (lf 9150611980239078457396) (lf 15772475619) (lf 15772475619)) (node (lf 16040935654) (lf 1117021358502264896) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 1122436) (lf 2007269) (lf 9150666036628746534988) (lf 1122436)) (node (lf 532533) (lf 810733700873879580) (lf 532533) (lf 532533)) (node (lf 6510288983) (lf 1053941275965259828) (lf 6510288983) (lf 6510288983)) (node (lf 62129454243941) (lf 128649974579264) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136348821) (lf 1693419988264484952) (lf 9150621006130030886998) (lf 117110136348821)) (node (lf 125908377182403) (lf 8486457122796149047324) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904298930391) (lf 7896161325630509187124) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835915945) (lf 1080980466318344256) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11342766243) (lf 3375461) (lf 1103509466550960216) (lf 11342766243)) (node (lf 114912724033677) (lf 810740300359565352) (lf 114912724033677) (lf 114912724033677)) (node (lf 53332690034775) (lf 1026919677798596660) (lf 53332690034775) (lf 53332690034775)) (node (lf 16175177933) (lf 1026943867054456896) (lf 16175177933) (lf 16175177933))) (node (node (lf 62125695672361) (lf 3457393) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544182333624451366932) (lf 810742496966901804) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1603338648727339076) (lf 9150639001836842729524) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 1085498367919587536) (lf 954875276826345544) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 112711552966797) (lf 8121147495) (lf 1008922871206723668) (lf 112711552966797)) (node (lf 532521) (lf 9150395794262824747036) (lf 532521) (lf 532521)) (node (lf 53332287332425) (lf 918833285130944564) (lf 53332287332425) (lf 53332287332425)) (node (lf 62129454243913) (lf 954875276826345536) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 270359) (lf 2056427) (lf 1080992560946430042) (lf 270359)) (node (lf 125908377182341) (lf 6641602578033813061672) (lf 125908377182341) (lf 125908377182341)) (node (lf 136354476007638) (lf 8486457135990288580660) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905372803241) (lf 1008923970718318656) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 127555161366694) (lf 3506533) (lf 1044953867785797664) (lf 127555161366694)) (node (lf 53331750395977) (lf 92365017055272) (lf 53331750395977) (lf 53331750395977)) (node (lf 15101264080) (lf 1116991671688183860) (lf 15101264080) (lf 15101264080)) (node (lf 15906480301) (lf 123153758814272) (lf 15906480301) (lf 15906480301))) (node (node (lf 16107577516) (lf 3408249) (lf 16107577516) (lf 16107577516)) (node (lf 1098997070629994644) (lf 963864884029161516) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1099008067021611234) (lf 4832362554) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 1666396739890462770) (lf 1008922871206674504) (lf 1666396739890462770) (lf 1666396739890462770))))) (node (node (node (node (lf 1597603) (lf 2056419) (lf 1117015860944044104) (lf 1597603)) (node (lf 12148170899) (lf 3359103) (lf 12148170899) (lf 12148170899)) (node (lf 135254360342726) (lf 918833285130879028) (lf 135254360342726) (lf 135254360342726)) (node (lf 108203214782563847118798918) (lf 112155286896704) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3557007381) (lf 16712130791) (lf 8855473099850629562452) (lf 3557007381)) (node (lf 14161600707) (lf 1026906483658850332) (lf 14161600707) (lf 14161600707)) (node (lf 8120901717) (lf 1035926877187407924) (lf 8120901717) (lf 8120901717)) (node (lf 66528037642313) (lf 1117004865827602496) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6509830173) (lf 3482023) (lf 1130534357481406472) (lf 6509830173)) (node (lf 15436669122) (lf 7896017203845363302440) (lf 15436669122) (lf 15436669122)) (node (lf 745501) (lf 963869282344288308) (lf 745501) (lf 745501)) (node (lf 9224444023324234498250) (lf 117656200593472) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 129204227498147) (lf 3359083) (lf 972886377472131142) (lf 129204227498147)) (node (lf 131956429430988) (lf 1116985074618204200) (lf 131956429430988) (lf 131956429430988)) (node (lf 15772459235) (lf 8855446060660679245876) (lf 15772459235) (lf 15772459235)) (node (lf 69826438324327) (lf 1117019159478976576) (lf 69826438324327) (lf 69826438324327)))) (node (node (node (lf 13221568645) (lf 1728691) (lf 1053954470105006156) (lf 13221568645)) (node (lf 16376045746) (lf 3473791) (lf 16376045746) (lf 16376045746)) (node (lf 66526426882133) (lf 1008905279020466228) (lf 66526426882133) (lf 66526426882133)) (node (lf 9076843046387410583718) (lf 123151745351744) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108525670547) (lf 2023655) (lf 1080980467258097748) (lf 117108525670547)) (node (lf 55531042054213) (lf 918820091930968092) (lf 55531042054213) (lf 55531042054213)) (node (lf 8120901705) (lf 918833286070501428) (lf 8120901705) (lf 8120901705)) (node (lf 136904835916005) (lf 1026937269984591936) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1017911383730471075) (lf 3490133) (lf 138004682096672) (lf 1017911383730471075)) (node (lf 99135754527527676485877828) (lf 8486313014205142695976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 696397) (lf 9150548929844295155764) (lf 696397) (lf 696397)) (node (lf 15906726093) (lf 131948912263232) (lf 15906726093) (lf 15906726093))) (node (node (lf 129753983303820) (lf 3375473) (lf 129753983303820) (lf 129753983303820)) (node (lf 14295916739) (lf 9150611973642008690728) (lf 14295916739) (lf 14295916739)) (node (lf 15772442819) (lf 8855473082258443518004) (lf 15772442819) (lf 15772442819)) (node (lf 1657386792662138960) (lf 1117024657037197376) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 11275411588) (lf 2007253) (lf 963886874530332756) (lf 11275411588)) (node (lf 8120705077) (lf 8264952078723155656732) (lf 8120705077) (lf 8120705077)) (node (lf 66526426882121) (lf 1080962874132135988) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500755045) (lf 131948912115776) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136283269) (lf 136905708437736) (lf 1053965465221333082) (lf 117110136283269)) (node (lf 125908377247941) (lf 9150539909450900865052) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904298930389) (lf 954862083089530932) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905372803301) (lf 1117009263874179136) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 15503532199) (lf 3391845) (lf 1130531064315183192) (lf 15503532199)) (node (lf 1062963875027697860) (lf 92363809095720) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69825498701915) (lf 1035926877187555380) (lf 69825498701915) (lf 69825498701915)) (node (lf 16175177901) (lf 1035951066443415616) (lf 16175177901) (lf 16175177901))) (node (node (lf 62126769446957) (lf 3482023) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070630109380) (lf 9150395803058917769260) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1603338648727339044) (lf 9150666023434607001652) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 1085498367919390896) (lf 1117004865827602504) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 112160656171140) (lf 8121147479) (lf 1035944469373599828) (lf 112160656171140)) (node (lf 991297) (lf 954848888547180572) (lf 991297) (lf 991297)) (node (lf 66526963769429) (lf 954862082686779444) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500755017) (lf 963882476215304256) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 188425) (lf 16779215084) (lf 128651317035098) (lf 188425)) (node (lf 954875284410613892) (lf 774711499179786280) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136354476007636) (lf 8634031088580233429044) (lf 136354476007636) (lf 136354476007636)) (node (lf 1117024664621465828) (lf 1035945568885194816) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 127554691580040) (lf 3359079) (lf 972868785286086694) (lf 127554691580040)) (node (lf 62127843418185) (lf 1008898681950699560) (lf 62127843418185) (lf 62127843418185)) (node (lf 6913040483) (lf 98964502954036) (lf 6913040483) (lf 6913040483)) (node (lf 1957999) (lf 1035953265466703936) (lf 1957999) (lf 1957999))) (node (node (lf 1466419) (lf 3424633) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 94564040310828) (lf 1761367) (lf 1761367)) (node (lf 1099008066820260036) (lf 117653516058682) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 2007267) (lf 1117009263874179144) (lf 2007267) (lf 2007267))))) (node (node (node (node (lf 106663500726404) (lf 2056371) (lf 1117018059967332424) (lf 106663500726404)) (node (lf 1466531) (lf 3383707) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 954862082686713908) (lf 1777753) (lf 1777753)) (node (lf 108203214782563847118798886) (lf 116553870278720) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5704491029) (lf 16712130775) (lf 1035944470984310868) (lf 5704491029)) (node (lf 15235342531) (lf 1116978477548437532) (lf 15235342531) (lf 15235342531)) (node (lf 66526963769417) (lf 1080962874132201524) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528037642281) (lf 963886874261880896) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 53330676293661) (lf 3391797) (lf 1130512367516958732) (lf 53330676293661)) (node (lf 126458200121538) (lf 810740297943646248) (lf 126458200121538) (lf 126458200121538)) (node (lf 794709) (lf 8265105214304626065460) (lf 794709) (lf 794709)) (node (lf 9224435015574619766954) (lf 123151745499200) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 11544125602) (lf 3391851) (lf 8560262136579375169606) (lf 11544125602)) (node (lf 5839167571) (lf 92367432974376) (lf 5839167571) (lf 5839167571)) (node (lf 15369789635) (lf 9150593965840568942644) (lf 15369789635) (lf 15369789635)) (node (lf 131957436268774) (lf 126452293746752) (lf 131957436268774) (lf 131957436268774)))) (node (node (node (lf 13221601413) (lf 9224480056518695862450) (lf 8634085144969901506636) (lf 13221601413)) (node (lf 134152566751380) (lf 810733699129049116) (lf 134152566751380) (lf 134152566751380)) (node (lf 5973401685) (lf 1026919677798383668) (lf 5973401685) (lf 5973401685)) (node (lf 9076870067985174806694) (lf 125351037042752) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136283283) (lf 2023639) (lf 1117010363385856086) (lf 117110136283283)) (node (lf 117111747289283) (lf 954848888949997596) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709622509781) (lf 8412634130898297126964) (lf 123709622509781) (lf 123709622509781)) (node (lf 128108608659625) (lf 1035944469373550656) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 55528894341157) (lf 3424599) (lf 1103509465208782916) (lf 55528894341157)) (node (lf 1663051) (lf 8855247895680004816936) (lf 1663051) (lf 1663051)) (node (lf 696349) (lf 963869284760207412) (lf 696349) (lf 696349)) (node (lf 15906726061) (lf 136347495645248) (lf 15906726061) (lf 15906726061))) (node (node (lf 129754184654988) (lf 3408241) (lf 129754184654988) (lf 129754184654988)) (node (lf 14430134419) (lf 810742495222071340) (lf 14430134419) (lf 14430134419)) (node (lf 15772442787) (lf 9150620987438333214772) (lf 15772442787) (lf 15772442787)) (node (lf 1657386792662138928) (lf 131949851967552) (lf 1657386792662138928) (lf 1657386792662138928)))) (node (node (node (lf 42334217805837) (lf 2007221) (lf 8265105231896812109908) (lf 42334217805837)) (node (lf 434217) (lf 8412526031313100505116) (lf 434217) (lf 434217)) (node (lf 5973401673) (lf 1116991671687970868) (lf 5973401673) (lf 5973401673)) (node (lf 57731273498697) (lf 136347495497792) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 954862087519248530) (lf 136905708437720) (lf 1080987063388209242) (lf 954862087519248530)) (node (lf 117111747289221) (lf 1008892084881145884) (lf 117111747289221) (lf 117111747289221)) (node (lf 123159866687700) (lf 8265096207105371308084) (lf 123159866687700) (lf 123159866687700)) (node (lf 132506789388457) (lf 116556688949312) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 126455112851618) (lf 3424613) (lf 972858889278324756) (lf 126455112851618)) (node (lf 1062962225558880396) (lf 954855485616947240) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69825498701911) (lf 1053941275965472820) (lf 69825498701911) (lf 69825498701911)) (node (lf 15906676941) (lf 1080987063388209216) (lf 15906676941) (lf 15906676941))) (node (node (lf 132503030833321) (lf 3391859) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098997070630109332) (lf 94562832351276) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1603338648727093284) (lf 1080962875072053300) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 1085497268139327664) (lf 963886874261880904) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 112161729912964) (lf 8523800679) (lf 1117009263874228308) (lf 112161729912964)) (node (lf 991273) (lf 963856087936139292) (lf 991273) (lf 991273)) (node (lf 6510288981) (lf 963869282075738164) (lf 6510288981) (lf 6510288981)) (node (lf 62129454227529) (lf 112156226453568) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 270345) (lf 1720444884563640414) (lf 131949851967578) (lf 270345)) (node (lf 1630279) (lf 810740296198815784) (lf 1630279) (lf 1630279)) (node (lf 794715) (lf 8855392017465150701620) (lf 794715) (lf 794715)) (node (lf 1117020816129425576) (lf 1053959967663112256) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 127555161366664) (lf 3408231) (lf 8560226106682844512324) (lf 127555161366664)) (node (lf 62128917192781) (lf 1026913080728617000) (lf 62128917192781) (lf 62128917192781)) (node (lf 7181475939) (lf 8412724202890844700724) (lf 7181475939) (lf 7181475939)) (node (lf 62129856929895) (lf 1117018059967332416) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3959857203) (lf 3449251) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 1116987273641459756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1099008067021611204) (lf 112156226453562) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2056439) (lf 117653784674376) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 9463472261) (lf 1859795) (lf 1117024657037197384) (lf 9463472261)) (node (lf 1466515) (lf 3408255) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 963869282075672628) (lf 53332287348821) (lf 53332287348821)) (node (lf 108203214755541699262988326) (lf 117653516124224) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5704687637) (lf 2040055) (lf 8855491114249139077204) (lf 5704687637)) (node (lf 1613893) (lf 918820090991411228) (lf 1613893) (lf 1613893)) (node (lf 6510288969) (lf 1116991671688036404) (lf 6510288969) (lf 6510288969)) (node (lf 66527500509225) (lf 116554273030208) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6510092321) (lf 3473717) (lf 16844587030) (lf 6510092321)) (node (lf 15436792007) (lf 8264952085320225423400) (lf 15436792007) (lf 15436792007)) (node (lf 794701) (lf 8486466143189543338036) (lf 794701) (lf 794701)) (node (lf 16175177963) (lf 125351037190208) (lf 16175177963) (lf 16175177963))) (node (node (lf 15704875170) (lf 3441003) (lf 8781623065464292442182) (lf 15704875170)) (node (lf 6107619411) (lf 8412670153098246389800) (lf 6107619411) (lf 6107619411)) (node (lf 15369789603) (lf 1008905281033994292) (lf 15369789603) (lf 15369789603)) (node (lf 16108085482) (lf 1080992560946430016) (lf 16108085482) (lf 16108085482)))) (node (node (node (lf 13221666949) (lf 2040053) (lf 9150593979034708475980) (lf 13221666949)) (node (lf 16510238886) (lf 7527082315773431414812) (lf 16510238886) (lf 16510238886)) (node (lf 66526963769431) (lf 1035926877187342388) (lf 66526963769431) (lf 66526963769431)) (node (lf 1908841) (lf 126450682888256) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670533) (lf 2039929) (lf 9150593984532266614870) (lf 117108525670533)) (node (lf 125907840311491) (lf 8265096193911231774748) (lf 125907840311491) (lf 125907840311491)) (node (lf 136903762043093) (lf 9150503893848021368884) (lf 136903762043093) (lf 136903762043093)) (node (lf 132506789404841) (lf 1053958868151468096) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1368103) (lf 3514795) (lf 1130531062973005892) (lf 1368103)) (node (lf 129206375243971) (lf 9150395800859894513704) (lf 129206375243971) (lf 129206375243971)) (node (lf 630813) (lf 1008905279020679220) (lf 630813) (lf 630813)) (node (lf 16175177957) (lf 8456454208) (lf 16175177957) (lf 16175177957))) (node (node (lf 1450033) (lf 3441009) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 810742495758942252) (lf 1744981) (lf 1744981)) (node (lf 1876069) (lf 1035926878798266420) (lf 1876069) (lf 1876069)) (node (lf 1657386792259289136) (lf 136347898544192) (lf 1657386792259289136) (lf 1657386792259289136)))) (node (node (node (lf 112711552835717) (lf 8523817079) (lf 9150548947436481200212) (lf 112711552835717)) (node (lf 991285) (lf 8486313007608072929308) (lf 991285) (lf 991285)) (node (lf 8120901719) (lf 98964502741044) (lf 8120901719) (lf 8120901719)) (node (lf 66528037642343) (lf 8456306752) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 954862087519248516) (lf 1121531563521933528) (lf 1080990361923141722) (lf 954862087519248516)) (node (lf 125907840311429) (lf 1116978477548650524) (lf 125907840311429) (lf 125907840311429)) (node (lf 136354006221012) (lf 8412670159695316156468) (lf 136354006221012) (lf 136354006221012)) (node (lf 136904835899561) (lf 117653784674368) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96768366002312) (lf 3457381) (lf 972858889681436692) (lf 96768366002312)) (node (lf 1712209) (lf 963862685005905960) (lf 1712209) (lf 1712209)) (node (lf 69825364451415) (lf 1080962874132348980) (lf 69825364451415) (lf 69825364451415)) (node (lf 15906676909) (lf 1117015860944044096) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879678120) (lf 3375481) (lf 11879678120) (lf 11879678120)) (node (lf 1098995421161226388) (lf 954857684640202796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9003074085041039229124) (lf 1116991672091082804) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 811059) (lf 116554273030216) (lf 811059) (lf 811059)))) (node (node (node (lf 112161730035853) (lf 8523800663) (lf 9150593983432754987092) (lf 112161730035853)) (node (lf 13356277955) (lf 85767947288604) (lf 13356277955) (lf 13356277955)) (node (lf 66526426865737) (lf 98962086887476) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500738633) (lf 1008918473160097856) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1286284) (lf 210015244697710) (lf 9150666047623862812768) (lf 1286284)) (node (lf 56630687899719) (lf 810740296735686696) (lf 56630687899719) (lf 56630687899719)) (node (lf 745557) (lf 9150539922645040398388) (lf 745557) (lf 745557)) (node (lf 1630363545429098570) (lf 1080981565829988416) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1400875) (lf 3424615) (lf 8560262135479863541828) (lf 1400875)) (node (lf 62128917192777) (lf 1035920280117575720) (lf 62128917192777) (lf 62128917192777)) (node (lf 7181492323) (lf 8486511179185817124916) (lf 7181492323) (lf 7181492323)) (node (lf 69826572574827) (lf 1053968763756265536) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1482931) (lf 3473785) (lf 1482931) (lf 1482931)) (node (lf 1108004270019068102) (lf 1116987273641672748) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 57731273252903) (lf 1008918473160097850) (lf 57731273252903) (lf 57731273252903)) (node (lf 2023651) (lf 1008923970718318664) (lf 2023651) (lf 2023651))))))
set_option maxRecDepth 524288 in
private def p10257 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x83203bc3b3028a0f5a009c129088d0036009807700190206116848e803b022c0bc400d8026073c108801d001a07ca02ac217042a11b201dc0850075007611a823a801b003400e403b810e0012018c12302520fe2009c2ff001a0fbc00981cf04220154058823b007600c41718097059e0fda018c031010101560068019039e084405d800300a9020e08e80d3083d015602a81fd04750206041808d010200121fbc4af06210bfe0e782fe87df045c0f442fb85f605e2076c22d01da021c106437787de0fdc1bb43ef87de025c18b43f7812612e2065c0db01950b4604882d085c7124c167809505c50bfe10882fe87eb0c240ab8306822f08440e682fe82270a1c12984828217042c09f812b022e0fd2085c113023e042c1fe41138826044c1fb410d821a04fc20b811507f5043620e810d0859086e23682310126086a1f4c3e906e110c610e843089270b3c18a437789560dda04fc09f018906fe0ae81be889304fc1ab443d83be10f42364355827e0d52102c1dd040909b6129826c882b024419f43ff828a0eaa1acc4bb06b109ae224826a878f024419b435b81220d6a0e0c15d03810e5604883c68667051409e833281a7049c1fd407180e207b2066c0cd014e034a19ac335027e0d3a039c07303d90d0e13f8261030905f60e781a88243073c0be411d823a0484201432789320c9c04883948213051409f83c4820f04240838129092a105a084c3ff068604221ffc49308290d0e085811f07fd04262018109085d054e0af81dd038105460a9835b02a20d320a9c15502a60d0a120c0db0481069e0948117068906960d381a3034a0afa0d3c2cd034e0c9225ec1a30645111e08b812b07fd10ce1088446831308ac0298161035a06220c5c1e1032e07aa060c0c10315103605f84868817102c219814108190d861b083548817051c09e840a897702441e641f783ee02221cec09b073911c604d830e88370d4409e835c873f0e7c1498143069d0e7e09e814905210e761ce839f02820f121cec13d028e0e7220cc47104610a8614f813d0541059e0b38178845308a4106440981360c32010c0a7004203da157c41b02821022156c2ad027a050c15742ad8832052415643a9874e04f41d442b5829a04fc0a282b48973026c18b44b783c6087411e44b5827e0d6a259c15f03c60812258c1b503e906e611381b883e303840f844af895e0c5a0dcc1b9046512be0f1830e895b05c4238846c8437086c1e141a982c206a40bc41bd83e601d40de43e981220fa2142c0b5050912ae04883ee893f127c1b244a984b609aa253c24b04b112960cb84888947068c11844a183c2065c23f449f827a0d6224ec1b702f909b613681ea884f08740f0823c8843109c0f084208847077c0f184228937077c0f1836a891f03b4106410381da040a212c1dd0849081605f818282ff11b4118821b069902de05b817a823701bc036411982fe0812022c19d090900a6014804508a9041e08c811b020e1002243c21d091d0b3e04d82ce8447084c24341b18362088a155c13f029a052c15544418442086c10f84408933026c04b8300840b085c102823c892f027c060416b839605ac06781c2892b04340888493822e107a248c20701ed090612081ea891f07840c1444383c2110a246c16102f105d6026817481fb039407e448b844e08ca167c09901220b3a244c2190461121e074822d04191216055848382ba05c2240c0a9033e05c201cc23903ca00e2236c217046103fe11680fe8107020c016808c8897075c11d424f849e09ba112c0db03d5088e1118232826304c4112444988d608fa12bc1db047d022e104808a848f095c12340f5825a03d2223c1cf0475110e10e823e887b07b4120c24304fd085623682408367056c0b94037842a094201ac2270365000601b8001006910e60ef823e886f081c0bb41c7838e08ea112c22508ed0bfe11c823a820708b408142fb840608ea07ac0e901e90bc6059817a850b00bc07b427b82ce059400241b3836608ca133c27b04cd006e006801a8507076406a40a582da0a0a051c0a50146083213ec0e901e509ce03f808a838b072c0e24269841e08ea00ec0d10039097e004801084ab09f412f424d84fa0932127c27d04a9092e127824a84c709cc134426184e60982124c2730491095e139825684b70a141314215850a096a097c225025d05e6108817881eb084c07a41c5847207120bbc21102ed05f6108817c82f708440bd40f9842603e2079c21301e503de10980f6838708e40e1408d842a0232119c20f046508de107823681430284060403b8076110a141c16b00090a060e5823a84eb0bc417f809305f500f61418239087a10e40f18436807700f401d844683f30a0413a81f886c304f41b0427b84fa09ea003c007002110ee0f08038850707840ee843a809308e402480668027001c0094039889600e4224426585020992138c283047d090e121827088ff085c11f820588da08c20fec20503fa023a11ac23903d104be109812f046911f6109823a88f708640cd8230848b0a0412240fd844202fc07e4479844e11de107823488eb08f4141c1eb05060a14135408b842a022a239c21502f9030e04f80c288e309e4129c28104a511be0ec823a88db09dc235c2850505043e235810f02260e2a235c387024a0ee2207c0db01be103a065c0bf0195) (ReplayFast.packedGroup 6 0x4a410c823104fe0924091809b0171048e0948219046209e4132822f045a02340a082750816051c0918061086901fe1398121014e08bc0cd800d003a08e403f837701361264095846d04fe092405cc09701710486139822f005a052c11640b9860e02e4180410f851a053c11640f784e6032e09584988163043c04981a680ff091403f80b081730c4c18180cb061d00be103802f01ed02c605c80b10241066e13980bb812e02ea0cbc1ad0569064e2368489057d0636197802f047505ce0b4818c814b02fc0b94003814a000c0024111813604420c1c1eb01af035c0664179839605e2020c041054905ce0ad8183006e05ca0b2c1650846108208ac2ad0885000e001811482cb10ac212842882c3059420e814305650446088816081bb103c06e4043803a11fa020c04300820f5a0c4c239050105e611c847c822b033c0e240fb847205a40fd40dd880e0fcc06e8402802703ec0098114824f077c1384115824e0454217416783aa11f20b2c14d027e0ada06cc0d90821048613d803b044502ee090814f0175058614d8143074d03361298265090603340df411f823e099a088c14d0221057e06f827f04860aa2090c28f02820a42088c13f053d00be017802b04f5040604b82ec808f0104023401b836a006a076c22102bd011e02382928177050c19540af87fe0f42051c0b30241006e0e9801a803b025c051801d032609cc05780bb032e12f205dc36b03360c92057c18902c207240f340a384e6007404b81a4810302bc040402d812e00b200ec193003a063c0e78179040611f2046c0e9025a040200ec193003a08bc006817d011a08440c781c703d1023608882ab03360aba03fc2110472058c076402d81360c1200ec193039e0074051818f02ce01fc2398179011a059401680ba814712640cf81a8803b064c0c781cf003a064c0e7818f033e0854117800d03420bc40098001054e028c0cd849885e302cc21b82f0842b08bc0d08193001a064c1bf8214834308bc0c981cf031e04ec05981770406073c23e419f82fa064e0c981a106e208bc19d819b0641064e0cf81930342026c1c7437187b6066c1c641e983d207c215fc09706dd0a9e102845683430a9c13981a0840b025c0a841a1813a067c0d08097057d0276117809d040900ce00480f6805b00cc01641f183a207c2153c37100a608ac1534371845e0c9c0cf8296854f01fc04741ff847207fa016c02d00090446153811083eb07440fa427d825a09f20b6c1df02d90b4e1b88301012a0b4a1b8c09101320afa190c09b08090046008805a8017016c00580108183081c060411182220fc2164c09106410a9e0a6814b054d01f6026807c8483024418d41818712024418f406b83b20064035416d848606040f640fb81f605b2079c0ad01e5068e25181a30481081617580970591057e0af820486c3025c123435582b612b21a7c4a702e10cfe00c83ee84d3075c13442a983ba07aa0c8c15b032205c20a8c15105520d3a083c213020e1142041c1cd01050c3616782ff8136025c18942cf87d602441b942a986ce055c1a24267894a099c0a94111829e052c15440fb81f6004c088840282db004c2008127085d018e0ca815b059d012e031816d00950b86178820703f907fe01d800502da088a012c0970611006e03a812103fe006c036402385fe0094011833e853302441b2428d85c20a6404d828c85c3025c04882a485bb0c3416e42cd859a0b8404a8312859b026404882cc83eb03840fa433b81360f6a186c09901220b2216ec30d012a0b7214ec26d052f025c204426d87ba02441b44229843a0a5a104c19104d907fe0e784b083f7084c114406583f60192086c2390539003e074800e810f021c047410b82160432032c1ff0412080c032431183b60622123c3610622091c04d8370848f091c09983550675091e188809b08f20dc203ec173048e01f214bc15f03c60612136c15b084e0ab4243408983be09b4241407d80fa0222122c1c9010507de0268253048a07dc0b940a3852e0094011833880c301840a9406581460312001c00300c9030607480eb0181071e11c81c6816b02d407b43ef83b201b21c0c21108950dfe07482f0865f075c0bd42b183ae0582041c16302f500c6041812b006108b6116809701220e8a116c30301360cba080c22d02010a5e1588027052d08a6074822886fb08bc06942a18832120a127c2a10292050c1e241c3833a093a0c6c18d0142070a068c145067d006e068801a85ff0acc0138298830301bc0c042fb83ae1232178c0b301e502060408004840b0664102400f81ea04b400780f285c706440f0821d08e90b3e0548170857b04cc23c429d839a09a2131c04700860a720b0c16104c5093e06d80a903d6093c0b842b580a60162156c26105150a0e235844284c706b40bc41c1836e122a0c0c263038104660c081188383070402f80688477075c248817a846b00641414215856a0ab205bc1d9016d08360eb849c83fb075417840bb801e02ea0f9c053011d06a60cd8129812e11c2040c03b010100360068211039e06d417d40c18456014c060404b80a2012a08ec21702390036006803e80cf019c03540d385c60b3c069412382460e040a0837e824704f40a3837c823b110421840d3812e027415e400d801a073c108823b040605ea006c1cf03520032045c22b0076)) (q (ReplayFast.packedGroup 6 0x1640c880ab063d02b60a58091015a06241cd40ad804e0414072813f015a02ac0c0402181de008405ac091004e0e5c1e180ab01630394056c051032102a60ad84490122009c1c983bf015603941a780f0814f04fc05040a587c202441b5407b8006089c0dc8273005611dc11981b10266063c047809300f602941d8805507490296048833d00aa0cc2008c0110122053a03dc3b501220d02015c003036206e4139802b00f5010e1ba809107d900ae0158181027a0b241c5402b814a00ac02183c507aa0ee405f81570411010e0ca8091068a01541b1402b814a04f40158091076e010c1e5402b82a200ac1ab40a5814a04f41b3809107b102961ad83ce80f701ec09e80a1879202441a94093875a024419c408f84820e12043c087063102361918091071d021e048838280f70f4c048835e80d30dbc04883e4800b08840ca8485006e12ca001c00504e6000c029c09300b9000e001808d00d100ce0ca80a4800f077c11f819d0225000e0028273011601a41bb800300ea00cc1f481e3000e0d640ab8141096e08b414380e103a20c9c0ca80cc800f0014139807506ee022c00382ce806709cc00282130066071c167403384e60ddc002800786b2055c10480bf064d000e0298003035e00ca001c00504e6000c1f4815d0456014c0458377043e0b3c0ef835902ae039c11e828703f201ec04740038456049c029821304e6023c043820b06b2050c0a0828d045a0a140038003015a033c11a4093827e0d62045c34b01220f0203ac07507c501de09e835880eb02441b6406d85320f5a034c00504e6127c002809107ae04f41e6406385e6024417e405d882a0eca02dc077012203441b2405985060942028c05104b1015e135807280ab04540794051849603c2027c0a1092e0352021c0df02aa0b8a01dc0dd087e0364203402b81be0b8a010c4b5068100161398004801f08bc146814d00a1001604d822f000a0a340a18024800b0014005c02d0136013a002c0cb045e00ec0108377042e09f405380f50056003c09680050136040400e800b03fe03ac021822c8043026c010802d009f04fc0124021845e048404d8005020200740b48279004208bc1bb83f500a90086129822f01a6007402680210366080410581f30251010e0a080248043094c0fb802102e900ee04b809b027a0092008c1090751002e118827904a60a840ba82468013126c123400584e60012003c23901150016002801d045e034c00380090076014c24c8011001e00b400580ab089a113c23780bc8077010c004c22f01a6001404b804f00a6004402d8009028a00b406080b50075004602980108077013c11780d3000a126404b801d00a600ec17f80df045a038c054800b08b9013e11784990252025c092847b04f2094c031822d03b209fc12180d3003a024c00c804f02fe0bfa027c0df023607ba003c22f01a6001400e800700a61264095804f005a04dc055800b08bd013e002822f01a6001c02980338182002c02d80330021001e00380438252056c24c812b008608bc0698005003a01d40fa822d015212b41bb4043893204ac094815b045e007417f84a504f209fc1298261048606440648376800f08bc0698005003a025c058800700a600ec17f8139093203dc22980df08d211bc071403b845e034c03a8058800f001400e8017045e025c09480b1091209e4129815b09321204116813904fe090c06980eb018a119405f800705fe01d419f826308b1001e0ad80df02e207bc053806f00ba097c07c400584e60df4002803b035e01d40e98273003a08bc0b7812902b6086402180e10246076c0368159000e041402b8231009e0d0a021c273045e01d40e9822d00d201b400380570296012423e802c807705bc11781bb000a010c13982ff017a07641bb803b007e044201dc217003a04b400780eb007603ec06b8360817b09cc117822d02960146046802c800b09cc002801782e6025a002c39d03b2010c139801d045e0c9c04b8125028e06bc03a812906ee064c0ad821904fe09840368017000e015c02780510452061c0c28361017a076c0b581030009051e139822f073a07641938097024a007417f837708da05e413f816d06c102260a3822c8087022401f804282e70514016408984e608bc1168273045e0c9c054812b003a02240d7812906aa0dda044c273045e0c9c054812b003a05bc0dd82ff0456014c06d8377042e02240d1836103b607340b9417f80ea0cfa05dc31902960c6a021c273003a08bc193812b008606bc02982ff017607641bb816904f209fc13b824308d6060c0bf83608307077c0c1417f842e08ac12b8172808709cc1178327025605bc0dd81d3033605fc09181db00860dda0bfc2730125046610284630232116a0b4c21b02fd024e1278093073d025e04d8096824f0214028808e807f006401f40d783be10e409380d7050d053e1998334824703840de81f0812f025c185412182560c9a083c14f0519022e0b4808a8193062c064848681e7056c20640eb81d603ca07bc20f020d02e60f0822480ff09cc03f80b905620df205cc07f04e608bc069807982fa01e40cb407f84e608bc0cd812101720034116812905fe063410c807f01ee126205cc19b04e608bc11681290432003405c824509320bfc07bc12b034607741b040b9845e066c0908273001a007403f80f7014e) (ReplayFast.packedGroup 5 0xa24145824d048603f4038807305ad00ae015803280af0054026c00305b901161738095066d00560228079001201140e08015009a08b4029c05302960172029c12d04fa03a406180fe809b014c00fc12d06fd005602281c100a6011400482bd00ae05f40da81cf01460134045832700c601d411680bf001a0a3400f8015088a10ca02bc04500f2002415e808b064e0ddc167806300ea11040f0819900ae002415e804500c200bc1d1814106b10186146814306b10116030800300ca04fc022406980ca05341518091052901961e383aa80c3000c00482bd04d9010603082ea805300c409d805d051a008c000802900821152030c09506d10026030809700c200240364061827a0184012c09b004901860048076805f02cc01781d502f50136032809f02ed01161ca835080230044026404380860112004c059001204f401040598382012a02ac04d015e05141e3404b8006012a028c32d01220e82025c04d027a0e5420d4027804e012a026c35d01220f42008c149052a052404882a2800709cc001801101a5012e15c8091057500461398003002204fc01040118022089c23b804b0266010a025c0030022089c23b813304e6008409f804480870254021401184e6004400180088043012c0104011827a0044025c09501320c22008c0030021008601082d8808b0114160403380660b7a022c09105a9010e04c830480570264015403980720b0a01ec099060d00e604882d6806f00dc04a8099062d00de16882e480670244165402b812a0c3a013c099012a0bb2008c011027a008604882c4802304f416c40098012026404a830a80130b1c04882da800b0214025400380060044002400784aa03b2002c0210006089c0158477026606e40d882270466063c23b8105041e09cc002800702ca04fc01e80a0800f06e401c4005800e002401b804300a200141d28387029601141cd825108de096c17c806106f500160ae803302960014043830108de009c17a807d06f100ce10e81df02ba0c1404781c301e600cc1cc825d04aa013413780ad05ed0146049808d07760c3c0558027090a03940284043875e0f7c1de8391048e02ac01380b0806f02a403d80a5072600141f34009876a010c03480b5062d001e0488247006e0024053800706620c741a380590909001e10f800700aa02ec237805705dd001e04983230156001a053c0a900f602940028324806f0d0402180a700d20d34242803701d902b60ec818281530d2404883be8043000c0108011826209cc0978010814f0e5c048832880f70ec4048833c8043000c11381b9041e09cc03d8477046606c4082818f014e02a401080ad027e))) (q (q (ReplayFast.packedGroup 4 0x6e400a8011001a006a008c0070372002e001829c800f005400882b10382001c03f8377064e004c186822d011604740f080db033211d40ab8358800f00440e0801505620c9c009830d0332001c063833f06ee01bc0f0800b021604dc08b81e508ce02fc045843d06c1002e059818c800f00440e08327000e002c0b0400783820c3400a82b1002602cc1708083020a0ddc22184a10512022c00383e8802704a403a40118022000c14e82bd00ca004c0a580508027000c14e8227024e00540ec8013021a006403340138006004414e82bd00d1004600a804b002201fc02c82b10076038c09c8013064e022c03a80bf018e1182008c059002a012c0eb82b100220064035804f0272004c170837700b60e0409480490231004600b80110382043a00bc0150022008409c801305c2005c000c00100da008c0148455008e0c52010c227036e083411b80b3026900460018010802b008400a822f00060a5c0068015045e00941168377003a032c236827f04860bfc24c8003052e08bc069801d017208941888128804b0054005801500060a5c0178021802a08bc14681430049005600a8009004204c4069402180ae005400480d3006e009c113847704660af401a8105031e06ac02182cd05a600ac019803902ae008201cc039012a00f2019c1e1084e) (ReplayFast.packedGroup 3 0x4400582b100fe0bfc094801f000a01ac016832706c2017c08f40118002001c098830d002a00040038131002208b400582b100a5004600380010262005400582b1001e004c1bb81e1000a0cfc035832707d201bc02f819903da12a40a9400f8002001c0078011000e0004098822d0262041a008c00b000e0004098801f051a053402e400b800e0004098800a8003000400a8007002201fc158801d000a025c17f849902520d84092815f08f5001600282110472058c04180b7010100060088001038202240364001802a004402c8017006204ec01f8000802f07f410181668023000c14e8007025e000c02a4007800e)) (q (ReplayFast.packedGroup 2 0x2c00080150006001c24582fb0009001e005800101a6002400081ab00060af4003813f0089002e00080d3002a002c0008035021a09a40f2802b059a10ec01b400b80020132003c351012a0ba2002c09d00810006001800103720014006829c800b005400081b90006006c14e4001800e00540008131001e) (ReplayFast.packedGroup 0 0x4e6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10257 : (runProg 5 (evenMask 217) (s10257,get4 s10257 0) p10257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h82 h91 h94 h95 h100 h109 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u80 := (R u95 (R u79 (R u71 Z739 71) 79) 95)
  have u77 := (R u95 (R u79 (R u71 Z745 71) 79) 95)
  have u75 := (R u95 (R u79 (R u71 Z748 71) 79) 95)
  have u111 := (R u95 (R u79 (R u71 Z751 71) 79) 95)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u91 (R u79 Z1585 79) 91) 95)
  have u93 := (R u95 (R u91 (R u79 Z1591 79) 91) 95)
  have u127 := (R u95 (R u91 (R u79 Z1598 79) 91) 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s10257 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2956 121),(R Z5678 u100 100),(R u65 Z21 65)⟩,⟨(R u121 Z1270 121),Z3875,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2238 u75 75) u111 111),(R (R Z5340 u96 96) u100 100),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z2632,(R (R Z5559 u93 93) u109 109),Z2632,Z2632⟩⟩,⟨⟨Z440,(R u57 Z3032 57),Z5779,Z440⟩,⟨(R u65 Z1698 65),(R Z4984 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u12 Z2257 12),(R Z5356 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2681,(R Z5602 u96 96),Z2681,Z2681⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z5868 u127 127),(R u12 Z770 12)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5078,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5381 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5623 u96 96),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z1032,Z3789,Z7823,Z1032⟩,⟨Z2070,(R Z5124 u96 96),Z2070,Z2070⟩,⟨(R u121 Z2535 121),Z5399,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z2830,(R Z5644 u96 96),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z2962 121),Z5712,(R u65 Z63 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z3883,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2244,(R (R Z5344 u96 96) u109 109),Z2244,Z2244⟩,⟨Z2661,(R (R (R Z5590 u96 96) u100 100) u109 109),Z2661,Z2661⟩⟩,⟨⟨Z459,(R u121 Z3058 121),(R Z5785 u127 127),Z459⟩,⟨Z1724,(R Z4992 u100 100),Z1724,Z1724⟩,⟨(R u12 Z2261 12),(R (R Z5362 u100 100) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2693,(R Z5610 u96 96),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z849 65),Z3656,(R Z6232 u75 75),(R u65 Z849 65)⟩,⟨Z1819,Z5082,Z1819,Z1819⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5387,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R u126 Z2803 126),(R (R Z5627 u96 96) u109 109),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z3806,Z7844,(R (R Z1124 u82 82) u94 94)⟩,⟨(R u121 Z2112 121),(R Z5166 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2544 121),Z5406,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z5648 u96 96),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R u126 (R u121 Z2996 121) 126),Z5750,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z4944 u109 109),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2249 12),(R Z5348 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2667,(R (R Z5594 u96 96) u100 100),Z2667,Z2667⟩⟩,⟨⟨Z485,(R (R Z3092 u58 58) u64 64),Z5809,Z485⟩,⟨Z1746,Z5016,Z1746,Z1746⟩,⟨Z2274,Z5373,Z2274,Z2274⟩,⟨Z2701,(R Z5614 u96 96),Z2701,Z2701⟩⟩,⟨⟨(R u91 Z945 91),Z3775,Z6694,(R u91 Z945 91)⟩,⟨Z1963,(R Z5087 u127 127),Z1963,Z1963⟩,⟨Z2402,(R Z5391 u109 109),Z2402,Z2402⟩,⟨(R u126 Z2812 126),(R Z5632 u96 96),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z1195,Z3829,Z1195,Z1195⟩,⟨(R Z2160 u58 58),(R Z5200 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5413,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨(R Z2925 u128 128),(R Z5653 u100 100),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩⟩,⟨⟨⟨Z293,(R u57 Z3020 57),(R Z5761 u109 109),Z293⟩,⟨(R u28 (R u12 Z1411 12) 28),Z4950,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2253,(R Z5352 u100 100),Z2253,Z2253⟩,⟨Z2672,(R Z5598 u96 96),Z2672,Z2672⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R u126 (R u121 Z3155 121) 126),(R Z5832 u109 109),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1758,Z5057,Z1758,Z1758⟩,⟨(R (R Z2293 u76 76) u100 100),Z5377,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z2710,(R Z5618 u96 96),Z2710,Z2710⟩⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z3782,(R Z7484 u80 80),(R (R Z1018 u82 82) u92 92)⟩,⟨Z2041,(R (R Z5119 u96 96) u109 109),Z2041,Z2041⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z5395 u109 109),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨(R u126 Z2818 126),(R (R Z5637 u96 96) u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z3859,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R Z2188 u110 110),(R Z5238 u96 96),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z2608 u82 82),(R (R (R Z5509 u93 93) u96 96) u100 100),(R Z2608 u82 82),(R Z2608 u82 82)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5665 u100 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2958 121),(R Z5691 u100 100),(R u65 Z33 65)⟩,⟨(R u121 Z1271 121),Z3880,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z5341 u96 96),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z2634,(R (R Z5587 u96 96) u100 100),Z2634,Z2634⟩⟩,⟨⟨(R u12 Z452 12),(R u121 Z3046 121),Z5780,(R u12 Z452 12)⟩,⟨(R u65 Z1700 65),(R Z4985 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u12 Z2258 12),(R Z5358 u100 100),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2683,(R Z5606 u96 96),Z2683,Z2683⟩⟩,⟨⟨(R u12 Z771 12),Z3335,Z6028,(R u12 Z771 12)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5079,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5382 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z2766,(R (R Z5624 u96 96) u127 127),Z2766,Z2766⟩⟩,⟨⟨Z1056,Z3801,(R Z7827 u111 111),Z1056⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5125 u96 96),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2538 121),Z5400,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z2836,(R Z5645 u96 96),Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z2963 121),(R Z5728 u109 109),(R u65 Z65 65)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z3884,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2245,(R Z5345 u96 96),Z2245,Z2245⟩,⟨Z2663,(R (R Z5591 u96 96) u100 100),Z2663,Z2663⟩⟩,⟨⟨Z473,(R u121 (R u91 Z3059 91) 121),(R Z5787 u127 127),Z473⟩,⟨Z1726,(R Z5004 u109 109),Z1726,Z1726⟩,⟨(R u12 Z2262 12),(R Z5365 u109 109),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2694,(R Z5611 u96 96),Z2694,Z2694⟩⟩,⟨⟨(R Z859 u82 82),Z3713,(R Z6348 u80 80),(R Z859 u82 82)⟩,⟨Z1839,Z5083,Z1839,Z1839⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5388,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R u126 Z2806 126),(R (R Z5629 u96 96) u109 109),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z3826,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u121 Z2117 121),Z5181,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2550 121),Z5409,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5650 u96 96),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R u126 (R u121 Z2997 121) 126),(R Z5753 u109 109),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u28 Z1407 28),Z4945,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2250,(R Z5349 u96 96),Z2250,Z2250⟩,⟨Z2668,(R (R Z5595 u96 96) u100 100),Z2668,Z2668⟩⟩,⟨⟨Z486,(R (R Z3119 u92 92) u128 128),(R Z5819 u109 109),Z486⟩,⟨Z1755,Z5019,Z1755,Z1755⟩,⟨Z2280,(R Z5374 u109 109),Z2280,Z2280⟩,⟨Z2703,(R Z5615 u96 96),Z2703,Z2703⟩⟩,⟨⟨(R u91 Z952 91),Z3776,Z6696,(R u91 Z952 91)⟩,⟨(R Z1971 u110 110),(R (R Z5115 u96 96) u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2404,(R Z5392 u109 109),Z2404,Z2404⟩,⟨(R u126 Z2813 126),(R Z5633 u96 96),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z1197,Z3830,Z1197,Z1197⟩,⟨(R Z2183 u110 110),Z5206,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5415,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨(R Z2928 u128 128),(R Z5661 u100 100),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R u57 Z3021 57),(R Z5763 u109 109),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z4981 u96 96),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2254,(R Z5353 u100 100),Z2254,Z2254⟩,⟨Z2674,(R Z5599 u96 96),Z2674,Z2674⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z5834 u109 109) u127 127),(R u28 (R u12 Z554 12) 28)⟩,⟨(R Z1760 u100 100),(R Z5060 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5378,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R Z2713 u100 100),(R Z5620 u96 96),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R (R Z1020 u82 82) u92 92),Z3784,(R Z7627 u111 111),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2042,(R Z5120 u96 96),Z2042,Z2042⟩,⟨(R u57 Z2509 57),(R (R Z5396 u109 109) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z2825,(R Z5638 u96 96),Z2825,Z2825⟩⟩,⟨⟨Z1235,Z3860,Z1235,Z1235⟩,⟨Z2189,(R (R Z5239 u96 96) u109 109),Z2189,Z2189⟩,⟨(R Z2611 u82 82),(R (R Z5512 u93 93) u96 96),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨(R u121 Z2951 121),(R Z5670 u100 100),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u121 Z2960 121),(R Z5696 u100 100),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z3881,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2242,(R Z5342 u96 96),Z2242,Z2242⟩,⟨Z2635,(R (R Z5588 u96 96) u100 100),Z2635,Z2635⟩⟩,⟨⟨(R u12 Z453 12),(R u121 Z3047 121),(R Z5782 u127 127),(R u12 Z453 12)⟩,⟨(R u65 Z1701 65),(R Z4989 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2259,(R Z5360 u100 100),Z2259,Z2259⟩,⟨Z2684,(R Z5608 u96 96),Z2684,Z2684⟩⟩,⟨⟨Z774,Z3564,Z6076,Z774⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5080 u109 109),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5383,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z2770,(R (R Z5625 u96 96) u109 109),Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z3803,Z7828,(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u57 Z2086 57),(R (R Z5126 u96 96) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2541 121),Z5401,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R Z2873 u87 87) u127 127),(R (R Z5646 u96 96) u127 127),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z2964 121),Z5734,(R u65 Z68 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z4939 u96 96),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u12 Z2246 12),(R Z5346 u96 96),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2665,(R (R Z5592 u96 96) u100 100),Z2665,Z2665⟩⟩,⟨⟨Z476,(R u121 (R u91 Z3060 91) 121),(R Z5794 u109 109),Z476⟩,⟨Z1743,(R Z5013 u109 109),Z1743,Z1743⟩,⟨Z2269,Z5367,Z2269,Z2269⟩,⟨Z2696,(R Z5612 u96 96),Z2696,Z2696⟩⟩,⟨⟨Z882,Z3719,Z6622,Z882⟩,⟨Z1871,Z5085,Z1871,Z1871⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5389 u127 127),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R u126 Z2807 126),(R (R Z5630 u96 96) u109 109),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z3827,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u121 Z2125 121),(R Z5195 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2551 121),Z5410,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z5651 u96 96) u127 127),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨Z267,(R u126 (R u121 Z2998 121) 126),Z5754,Z267⟩,⟨(R u28 (R u12 Z1408 12) 28),Z4946,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u12 Z2251 12),(R Z5350 u96 96),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2669,(R (R Z5596 u96 96) u100 100),Z2669,Z2669⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z3120 u92 92) u128 128),(R Z5820 u109 109),(R Z489 u76 76)⟩,⟨Z1756,(R Z5029 u109 109),Z1756,Z1756⟩,⟨(R (R Z2290 u76 76) u100 100),Z5375,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z2705,(R (R Z5616 u96 96) u127 127),Z2705,Z2705⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z3778,(R Z7078 u80 80),(R (R Z966 u67 67) u87 87)⟩,⟨(R Z1975 u110 110),(R Z5117 u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2407,(R Z5393 u109 109),Z2407,Z2407⟩,⟨(R u126 Z2815 126),(R Z5635 u96 96),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z1221,Z3835,Z1221,Z1221⟩,⟨(R Z2185 u110 110),(R (R Z5235 u96 96) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5416 u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨(R Z2930 u128 128),(R Z5663 u100 100),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R u57 Z3029 57),(R Z5766 u109 109),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z4982 u96 96),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u12 Z2255 12),(R Z5354 u100 100),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2678,(R (R Z5600 u96 96) u109 109),Z2678,Z2678⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R (R Z3232 u61 61) u64 64),(R (R Z5836 u109 109) u127 127),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1765,(R Z5075 u96 96),Z1765,Z1765⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5379,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R Z2716 u100 100),(R Z5621 u96 96),(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R (R Z1022 u82 82) u92 92),Z3786,Z7810,(R (R Z1022 u82 82) u92 92)⟩,⟨Z2044,(R Z5121 u96 96),Z2044,Z2044⟩,⟨(R u57 Z2512 57),Z5397,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z2826,(R Z5641 u96 96),Z2826,Z2826⟩⟩,⟨⟨(R u57 Z1242 57),Z3861,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R Z5245 u96 96),Z2210,Z2210⟩,⟨(R Z2612 u82 82),(R (R Z5534 u93 93) u109 109),(R Z2612 u82 82),(R Z2612 u82 82)⟩,⟨(R u121 Z2954 121),(R (R Z5672 u100 100) u109 109),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u121 Z2961 121),(R Z5705 u100 100),(R u65 Z62 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3882,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2243,(R Z5343 u96 96),Z2243,Z2243⟩,⟨Z2637,(R (R Z5589 u96 96) u100 100),Z2637,Z2637⟩⟩,⟨⟨(R u12 Z456 12),(R u121 (R u91 Z3048 91) 121),Z5783,(R u12 Z456 12)⟩,⟨Z1712,(R Z4991 u100 100),Z1712,Z1712⟩,⟨(R u12 Z2260 12),(R Z5361 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2686,(R (R Z5609 u96 96) u109 109),Z2686,Z2686⟩⟩,⟨⟨(R u12 Z777 12),Z3568,(R (R Z6176 u75 75) u80 80),(R u12 Z777 12)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5081,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5385,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R u126 Z2800 126),(R (R Z5626 u96 96) u109 109),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),Z3805,Z7829,(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R u57 Z2095 57),Z5151,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2542 121),(R Z5402 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z5647 u96 96),(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 (R u121 Z2992 121) 126),Z5736,(R u65 Z70 65)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u92 92),Z4941,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R (R u91 (R Z1391 u75 75) 91) u92 92)⟩,⟨Z2248,(R Z5347 u96 96),Z2248,Z2248⟩,⟨Z2666,(R (R Z5593 u96 96) u100 100),Z2666,Z2666⟩⟩,⟨⟨Z484,Z3071,Z5800,Z484⟩,⟨Z1744,Z5014,Z1744,Z1744⟩,⟨Z2271,Z5371,Z2271,Z2271⟩,⟨Z2699,(R Z5613 u96 96),Z2699,Z2699⟩⟩,⟨⟨Z917,Z3763,Z6624,Z917⟩,⟨Z1903,Z5086,Z1903,Z1903⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5390 u109 109),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R u126 Z2809 126),(R (R (R Z5631 u96 96) u109 109) u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z1182,Z3828,Z1182,Z1182⟩,⟨Z2136,(R Z5196 u100 100),Z2136,Z2136⟩,⟨Z2560,(R Z5411 u127 127),Z2560,Z2560⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z5652 u96 96) u127 127),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨Z292,(R u57 Z3019 57),Z5759,Z292⟩,⟨(R u28 (R u12 Z1410 12) 28),Z4947,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u12 Z2252 12),(R (R Z5351 u96 96) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2671,(R (R (R Z5597 u96 96) u100 100) u127 127),Z2671,Z2671⟩⟩,⟨⟨(R Z492 u76 76),(R Z3121 u92 92),(R Z5829 u109 109),(R Z492 u76 76)⟩,⟨Z1757,(R Z5034 u109 109),Z1757,Z1757⟩,⟨(R (R Z2292 u76 76) u100 100),Z5376,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z2707,(R (R Z5617 u96 96) u109 109),Z2707,Z2707⟩⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z3780,(R Z7167 u111 111),(R (R Z1017 u82 82) u92 92)⟩,⟨Z2030,(R Z5118 u96 96),Z2030,Z2030⟩,⟨Z2413,(R Z5394 u109 109),Z2413,Z2413⟩,⟨(R u126 Z2816 126),(R Z5636 u96 96),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z3858,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R Z2187 u110 110),(R Z5237 u96 96),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2607,(R Z5417 u127 127),Z2607,Z2607⟩,⟨(R u57 Z2946 57),(R (R Z5664 u100 100) u109 109),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R u57 Z3030 57),Z5772,(R (R Z297 u69 69) u72 72)⟩,⟨(R u65 Z1689 65),(R (R Z4983 u96 96) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2256,(R (R Z5355 u100 100) u109 109),Z2256,Z2256⟩,⟨Z2680,(R Z5601 u96 96),Z2680,Z2680⟩⟩,⟨⟨(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),(R (R (R Z3233 u31 31) u61 61) u64 64),Z5850,(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110)⟩,⟨Z1773,(R Z5076 u100 100),Z1773,Z1773⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5380,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5622 u96 96),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z1023,Z3787,Z7813,Z1023⟩,⟨Z2047,(R Z5122 u96 96),Z2047,Z2047⟩,⟨(R u57 Z2518 57),Z5398,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z2827,(R Z5643 u96 96),Z2827,Z2827⟩⟩,⟨⟨(R u121 (R u91 Z1265 91) 121),Z3862,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2236 u111 111),(R Z5290 u109 109),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2623,(R Z5535 u93 93),Z2623,Z2623⟩,⟨(R u121 Z2955 121),(R Z5673 u100 100),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10257 ok10257)
